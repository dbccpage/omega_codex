import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.PrincipalSeriesHecke
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statement
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
section mat
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem sq_zero_of_tr {M : Matrix (Fin 2) (Fin 2) R} (h1 : M.trace = 0) (h2 : (M * M).trace = 0) : M * M = 0 := by
  have t1 : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using h1
  have t2 : (M 0 0 * M 0 0 + M 0 1 * M 1 0) + (M 1 0 * M 0 1 + M 1 1 * M 1 1) = 0 := by
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h2
  have hd : 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
    linear_combination (M 0 0 + M 1 1) * t1 - t2
  have d : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 :=
    (mul_eq_zero.1 hd).resolve_left two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * t1 - d
  · linear_combination M 0 1 * t1
  · linear_combination M 1 0 * t1
  · linear_combination M 1 1 * t1 - d

theorem fin_triv (H : Subgroup (GL (Fin 2) R)) (hf : (H : Set (GL (Fin 2) R)).Finite) (Φ : GL (Fin 2) R)
    (nm : ∀ h ∈ H, Φ * h * Φ⁻¹ ∈ H ∧ Φ⁻¹ * h * Φ ∈ H)
    (t1 : ∀ h ∈ H, (Φ * h).val.trace = Φ.val.trace) (t2 : ∀ h ∈ H, (Φ * Φ * h).val.trace = (Φ * Φ).val.trace) :
    ∀ h ∈ H, h = 1 := by
  classical
  have : Finite H := hf
  have := Fintype.ofFinite H
  set E : Matrix (Fin 2) (Fin 2) R := ∑ h : H, (h : GL (Fin 2) R).val with hE
  set n : R := (Fintype.card H : R) with hn
  have n0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have left : ∀ h : H, (h : GL (Fin 2) R).val * E = E := fun h => by
    rw [hE, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => by simp
  have EE : E * E = n • E := by
    conv_lhs => rw [hE, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ => left x]
    simp [hn, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  let cj : H ≃ H :=
    { toFun := fun h => ⟨Φ * h * Φ⁻¹, (nm h h.2).1⟩
      invFun := fun h => ⟨Φ⁻¹ * h * Φ, (nm h h.2).2⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }
  have comm : Φ.val * E = E * Φ.val := by
    have : Φ.val * E * (Φ⁻¹).val = E := by
      rw [hE, Finset.mul_sum, Finset.sum_mul]
      exact Fintype.sum_equiv cj _ _ fun x => by simp [cj, mul_assoc]
    calc Φ.val * E = Φ.val * E * ((Φ⁻¹).val * Φ.val) := by
          rw [← Units.val_mul]; simp
      _ = E * Φ.val := by rw [← mul_assoc, this]
  have tE1 : (Φ.val * E).trace = n * Φ.val.trace := by
    have : ∀ x : H, (Φ.val * (x : GL (Fin 2) R).val).trace = Φ.val.trace := fun x => by
      simpa using t1 x x.2
    rw [hE, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [this]
    simp [hn, Finset.card_univ]
  have tE2 : ((Φ * Φ).val * E).trace = n * (Φ * Φ).val.trace := by
    have : ∀ x : H, ((Φ * Φ).val * (x : GL (Fin 2) R).val).trace = (Φ * Φ).val.trace := fun x => by
      simpa using t2 x x.2
    rw [hE, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [this]
    simp [hn, Finset.card_univ]
  set D : Matrix (Fin 2) (Fin 2) R := n • 1 - E with hD
  have DD : D * D = n • D := by
    rw [hD, sub_mul, mul_sub, mul_sub, EE, smul_sub]
    simp [smul_smul]
  have cD : Φ.val * D = D * Φ.val := by
    rw [hD, mul_sub, sub_mul, comm]; simp
  have M2 : (Φ.val * D) * (Φ.val * D) = n • ((Φ * Φ).val * D) := by
    rw [Units.val_mul, mul_assoc, ← mul_assoc D, ← cD, mul_assoc Φ.val D, DD]
    simp [mul_assoc]
  have z : (Φ.val * D) * (Φ.val * D) = 0 := sq_zero_of_tr (by
      rw [hD, mul_sub, Matrix.trace_sub, tE1]; simp) (by
      rw [M2, hD, Matrix.trace_smul, mul_sub, Matrix.trace_sub, tE2]; simp)
  have D0 : D = 0 := by
    rw [M2] at z
    have z' : (Φ * Φ).val * D = 0 := (smul_eq_zero.1 z).resolve_left n0
    calc D = ((Φ * Φ)⁻¹ * (Φ * Φ)).val * D := by simp
      _ = 0 := by rw [Units.val_mul, mul_assoc, z', mul_zero]
  have En : E = n • 1 := (sub_eq_zero.1 D0).symm
  intro h hh
  have := left ⟨h, hh⟩
  rw [En] at this
  simp only [Matrix.mul_smul, mul_one] at this
  exact Units.ext (smul_right_injective _ n0 this)
end mat
def lu (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * lu a q (n + 1) - q * lu a q n

theorem lucas_eq_pow_add_pow {R : Type*} [CommRing R] {A B : R} {a q : ℤ} (h1 : A + B = a) (h2 : A * B = q) (n : ℕ) :
    A ^ n + B ^ n = lu a q n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lu]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    simp only [lu, Int.cast_sub, Int.cast_mul, ← i1, ← i2, ← h1, ← h2]
    ring

theorem lucas_eq_trace_pow {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) {a q : ℤ} (h1 : M.trace = a) (h2 : M.det = q)
    (n : ℕ) : (M ^ n).trace = lu a q n := by
  have ch : M * M = (a : R) • M - (q : R) • 1 := by
    rw [← h1, ← h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [lu, Matrix.trace_one]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    have : M ^ (n + 2) = (a : R) • M ^ (n + 1) - (q : R) • M ^ n := by
      rw [pow_add, pow_two, ch, mul_sub, pow_succ]
      simp
    rw [this, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, i2, i1]
    simp [lu]

def rt (c : ℂ) : Multiset ℂ := (X ^ 2 - C c * X + 1 : ℂ[X]).roots

theorem roots_eq_of_add_mul {α β c : ℂ} (h1 : α + β = c) (h2 : α * β = 1) : rt c = {α, β} := by
  have : (X ^ 2 - C c * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    rw [← h1, ← C_1, ← h2]
    simp only [C_add, C_mul]
    ring
  rw [rt, this]
  have := roots_multiset_prod_X_sub_C ({α, β} : Multiset ℂ)
  simpa using this

theorem exists_add_mul_roots_eq (c : ℂ) : ∃ α β, α + β = c ∧ α * β = 1 ∧ rt c = {α, β} := by
  have hd : (X ^ 2 - C c * X + 1 : ℂ[X]).degree ≠ 0 := by
    have h2 : (X ^ 2 - C c * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    intro h
    have := natDegree_eq_zero_iff_degree_le_zero.2 h.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hd
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hα
  have a0 : α ≠ 0 := fun e => by simp [e] at hα
  refine ⟨α, α⁻¹, ?_, mul_inv_cancel₀ a0, roots_eq_of_add_mul ?_ (mul_inv_cancel₀ a0)⟩ <;>
  · field_simp
    linear_combination hα
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl)
open AutomorphicTensorProduct (und fd)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k K : Fld} [NumberField k] [NumberField K] {l : ℕ} [Fact l.Prime]

theorem goodAt_compare_good (B : EllipticTateModule.T.MinimalModelComparison) (W : WeierstrassCurve k) (hΔ : W.Δ ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal) (v : Pl k)
    (hv : P.under (𝓞 k) = v.asIdeal) : EllipticTateModule.IsEllipticCurveOver k (W.map (algebraMap k Qb)) ∧ EllipticTateModule.normOfPlaceUnder k P = q v ∧
    (Good W v → EllipticTateModule.GoodAt k (W.map (algebraMap k Qb)) P (a W v)) ∧
    ∀ b, EllipticTateModule.GoodAt k (W.map (algebraMap k Qb)) P b → Good W v :=
  B k (algebraMap k Qb) k W v P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP (fun x z e => by
    have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
    rw [this, ← hv]; rfl)

theorem map_incl (h : k ≤ K) (W : WeierstrassCurve k) :
    (W.map (incl h)).map (algebraMap K Qb) = W.map (algebraMap k Qb) := by
  rw [WeierstrassCurve.map_map]; rfl

theorem ex_l (P : Ideal Zb) (hP : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
  by_cases h : ((2 : ℕ) : Zb) ∈ P
  · refine ⟨3, Nat.prime_three, fun h3 => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := P.sub_mem h3 h
    simpa using (by norm_num : ((3 : ℕ) : Zb) - ((2 : ℕ) : Zb) = 1) ▸ this
  · exact ⟨2, Nat.prime_two, h⟩

theorem hom_pow {ρ : Rep 2 ℤ_[l]} {H : Subgroup G} (hh : IsHom H ρ) {g : G} (hg : g ∈ H) (n : ℕ) :
    ρ (g ^ n) = ρ g ^ n := by
  have one : ρ 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, hh _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem roots_pow_eq_map {c c' : ℂ} {α β : ℂ} (f : ℕ) (h1 : α + β = c) (h2 : α * β = 1) (h3 : α ^ f + β ^ f = c') :
    rt c' = (rt c).map (· ^ f) := by
  rw [roots_eq_of_add_mul h1 h2, roots_eq_of_add_mul h3 (by rw [← mul_pow, h2, one_pow])]
  simp

theorem isDeg_of {P : Ideal Zb} {g : G} {f : ℕ} (hg : g ∈ Gal k) (h : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ f) ∈ P) :
    WeilDeligneTheory.IsDeg k P g f := ⟨hg, f, 0, by simp, fun x => by simpa using h x⟩

theorem frobeniusRoots_map_eq_pow (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic]
    (w : Pl K) (g1 : Good W (und h w)) (g2 : Good (W.map (incl h)) w) :
    sE (W.map (incl h)) w = (sE W (und h w)).map (· ^ fd h w) := by
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hK0 : (W.map (incl h)).Δ ≠ 0 := (W.map (incl h)).isUnit_Δ.ne_zero
  obtain ⟨P, hP, hw⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal :=
    ⟨_, (WeilDeligneTheory.ptV K w).max, (WeilDeligneTheory.ptV K w).ov⟩
  have hu : P.under (𝓞 k) = (und h w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  haveI := hP
  obtain ⟨l, lp, hl⟩ := ex_l P hP
  haveI : Fact l.Prime := ⟨lp⟩
  have Bk := goodAt_compare_good B W hW0 hP _ hu
  have BK := goodAt_compare_good B (W.map (incl h)) hK0 hP w hw
  rw [map_incl] at BK
  set A := W.map (algebraMap k Qb) with hA
  obtain ⟨e, ρ, hT⟩ := ((X k A Bk.1).2.2.2.2 l).1
  have hom : IsHom (Gal k) ρ := (((X k A Bk.1).2.2.2.2 l).2 e ρ hT).1
  have hTK : EllipticTateModule.Tate K A e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti h hg)⟩
  obtain ⟨un, fr⟩ := T l k A e ρ P _ Bk.1 hT hP (Bk.2.2.1 g1) hl
  obtain ⟨-, fr'⟩ := T l K A e ρ P _ BK.1 hTK hP (BK.2.2.1 g2) hl
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨φ', hφ'⟩ := exists_frob K P
  set f := fd h w with hf
  have qk : GaloisComparison.qq k P = q (und h w) := Bk.2.1
  have qK : GaloisComparison.qq K P = q w := BK.2.1
  have qf : q w = q (und h w) ^ f := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h w).1
  have dg : WeilDeligneTheory.IsDeg k P φ' f := isDeg_of (Gal_anti h hφ'.1) fun x => by
    rw [qk, ← qf, ← qK]; exact hφ'.2 x
  have ii := (WeilDeligneTheory.isDeg_iff hφ).1 dg
  rw [zpow_natCast] at ii
  have e1 : ρ φ' = ρ φ ^ f := by
    have e0 : φ' = φ ^ f * ((φ ^ f)⁻¹ * φ') := by simp
    have := hom _ (pow_mem hφ.1 f) _ ii.2
    rw [← e0] at this
    rw [this, un _ ⟨ii.1, ii.2⟩, mul_one, hom_pow hom hφ.1]
  have t1 := (fr φ hφ).1
  have t2 := (fr φ hφ).2.1
  have t3 := (fr' φ' hφ').1
  rw [e1, Units.val_pow_eq_pow_val, lucas_eq_trace_pow (a := a W (und h w)) (q := q (und h w)) _ t1 (by rw [t2, Bk.2.1]; simp)] at t3
  have t4 : lu (a W (und h w)) (q (und h w)) f = a (W.map (incl h)) w := by exact_mod_cast t3
  obtain ⟨α, β, s1, s2, -⟩ := exists_add_mul_roots_eq ((a W (und h w) : ℂ) / (√(q (und h w)) : ℝ))
  have q0 : (√(q (und h w)) : ℝ) ≠ 0 := by
    have := HasseBoundPowerSeries.q2 (und h w)
    exact (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < q (und h w)))).ne'
  have q0' : ((√(q (und h w)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q0
  have sq : ((√(q (und h w)) : ℝ) : ℂ) ^ 2 = q (und h w) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have l1 : (√(q (und h w)) : ℝ) * α + (√(q (und h w)) : ℝ) * β = ((a W (und h w) : ℤ) : ℂ) := by
    rw [← mul_add, s1]; field_simp
  have l2 : ((√(q (und h w)) : ℝ) * α) * ((√(q (und h w)) : ℝ) * β) = ((q (und h w) : ℤ) : ℂ) := by
    rw [mul_mul_mul_comm, s2, mul_one, ← pow_two, sq]; simp
  have l3 := lucas_eq_pow_add_pow l1 l2 f
  rw [t4, mul_pow, mul_pow, ← mul_add] at l3
  have rq : ((√(q w) : ℝ) : ℂ) = ((√(q (und h w)) : ℝ) : ℂ) ^ f := by
    rw [qf, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    simp [Real.sqrt_eq_rpow]
  exact roots_pow_eq_map f s1 s2 (by
    rw [rq, eq_div_iff (pow_ne_zero _ q0'), mul_comm, l3])
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl Cusp UC resP)
open AutomorphicTensorProduct (und fd cf)
open WeilDeligneTheory (ptV Z mv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k K : Fld} [NumberField k] [NumberField K]

theorem bc (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) [IsTotallyReal k]
    [IsTotallyReal K] (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π)
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) :
    ∃ πK : Cusp K (Fin 2), QuaternionJacquetLanglands.IsWeightTwo πK ∧ (∀ w, Good (W.map (incl h)) w → (πK.loc w).Sph ∧ RamanujanSelberg.satR πK w = sE (W.map (incl h)) w) ∧
      ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) πK =
        resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) := by
  obtain ⟨πK, hK, hMK⟩ := mf K (W.map (incl h))
  refine ⟨πK, hK, hMK, ?_⟩
  let u : UC k := ⟨⟨2, π⟩, two_pos, hW.1⟩
  let uK : UC K := ⟨⟨2, πK⟩, two_pos, hK.1⟩
  obtain ⟨S, uS, hR⟩ := C.c6_totallyReal k K h ‹_› u
  have key := Bx.res_key h u uS hR
  have e1 : Bx.toI S = {cf πK two_pos} := sm K _ _ (Bx.unitary_toI₂ S)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact hK.1) (by
      filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (gm k W).2, (gm K (W.map (incl h))).2] with w a b
      refine (key w (hM _ a).1).2.trans ?_
      rw [Bx.satI_singleton₂]
      have c1 : AutomorphicTensorProduct.sat (π.loc (und h w)) = sE W (und h w) := (hM _ a).2
      have c2 : AutomorphicTensorProduct.sat (πK.loc w) = sE (W.map (incl h)) w := (hMK w b).2
      rw [c2, frobeniusRoots_map_eq_pow B X T h W w a b]
      exact congrArg (Multiset.map _) c1)
  have c1 : Multiset.card S = 1 := by
    have := congrArg Multiset.card e1
    simpa [Bx.toI] using this
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c1
  have e2 : TotallyRealFunctoriality.ofUnitaryCusp p.1 = cf πK two_pos := by simpa [Bx.toI] using e1
  have e3 : p.1 = uK := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, πK⟩ : Σ n : ℕ, Cusp K (Fin n)) := congrArg Subtype.val e2
    exact Subtype.ext e0
  have e4 : p.2 = 0 := uS p (Multiset.mem_singleton_self _)
  obtain ⟨p1, p2⟩ := p
  obtain rfl : p1 = uK := e3
  obtain rfl : p2 = 0 := e4
  intro v w o
  have := hR.1 v w o
  simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, SymmetricPowerDeduction.Loc.shift] using this

open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics in
theorem trace_frobenius_pow_of_unramified_restriction (v : Pl k) (h : k ≤ K) (w : Pl K) (hw : (ptV k v).P.under (𝓞 K) = w.asIdeal) (φ : WeilDeligneTheory.Par (ptV k v))
    (hu : SymmetricPowerDeduction.Loc.Unr (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) φ)) {g : G} (hg : IsFrob K (ptV k v).P g)
    (t : ℂˣ) (n : ℤ) : Z (ptV k v) φ t (g ^ n) =
      ((SymmetricPowerDeduction.Loc.sat (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) φ)).map (· ^ (-n))).sum := by
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := (AutomorphicRepresentationsGL.CM.over_iff h v w hw).2 (ptV k v).ov
  have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have := (ptV k v).max
  have := (ptV K w).max
  obtain ⟨t0, ht0, hy⟩ := trans_primes K (ptV k v).P (ptV K w).P (hw.trans (ptV K w).ov.symm)
  let z : Pt := ⟨K, inferInstance, w, (ptV k v).P, (ptV k v).max, hw⟩
  have gz : g ∈ z.W := WeilDeligneTheory.mem_weilGroup_of_isFrob hg
  have dz : deg z.k z.P g = 1 := WeilDeligneTheory.deg_frob hg
  have gn : g ^ n ∈ z.W := zpow_mem gz n
  have dn : deg z.k z.P (g ^ n) = n := by rw [weil_deg_zpow₃ weil z gz, dz, mul_one]
  set g' := t0 * g ^ n * t0⁻¹ with hg'
  have c := weil.conj z t0 g' ht0
  have e : t0⁻¹ * g' * t0 = g ^ n := by rw [hg']; group
  have gy : g' ∈ (ptV K w).W := by
    show g' ∈ WW K (ptV K w).P
    rw [hy]; exact c.1.2 (e ▸ gn)
  have dy : deg (ptV K w).k (ptV K w).P g' = n := by
    show deg K (ptV K w).P g' = n
    rw [hy]; exact c.2.trans (e ▸ dn)
  have r := (Z_res weil ov φ t g').trans (restrictConjCharacter_of_mem gy)
  have r2 := Z_unr hu t gy
  have hd : t0⁻¹ * mv (ptV k v) (ptV K w) ∈ (ptV k v).D :=
    ⟨mem_Dec.2 (by rw [mul_smul, ← ov.eq, hy, inv_smul_smul]), (Gal k).mul_mem ((Gal k).inv_mem (Gal_anti h ht0)) ov.mem⟩
  have r3 := Z_cls weil φ t hd (g ^ n)
  rw [dy] at r2
  rw [← r3]
  refine Eq.trans ?_ r2
  refine Eq.trans ?_ r.symm
  refine congrArg _ ?_
  simp only [hg', mul_inv_rev, inv_inv, mul_assoc]
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {x y : Pt} {s : G}

theorem res_zero (o : Ov x y s) {φ : Par x} (hu : Unr (AutomorphicRepresentationsGL.resP x y s φ)) : ∀ e ∈ φ, e.1.2 = 0 := by
  intro e he
  obtain ⟨n, n0, ha⟩ := e.1.1.isB (b := True)
  have hr := o.res weil ha
  have hs := hr.sum_boundedConstituents
  have ne : boundedConstituents y.k y.P (restrictConjCharacter y.W s e.1.1.1) ≠ 0 := fun h0 => by
    rw [h0] at hs
    have := congrFun hs 1
    simp only [Multiset.map_zero, Multiset.sum_zero, Pi.zero_apply] at this
    rw [hr.one] at this
    exact n0.ne (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero ne
  have : ((c, e.1.2), e.2) ∈ AutomorphicRepresentationsGL.resP x y s φ := by
    refine Multiset.mem_bind.2 ⟨e, he, Multiset.mem_map.2 ⟨(c, e.1.2), ?_, rfl⟩⟩
    exact Multiset.mem_map.2 ⟨c, hc, rfl⟩
  exact (hu _ this).1

theorem dim_eq {a : IrrF x} {n : ℕ} (h : IsSmoothCharacterBounded True x.k x.P n a.1.1) : (locOf x).dim a = n * (a.2 + 1) := by
  show ⌊(a.1.1 1).re⌋₊ * (a.2 + 1) = _
  rw [h.one]; simp

theorem dim_one {φ : Par x} (h0 : ∀ e ∈ φ, e.1.2 = 0) (h1 : parameterDim φ = 1) :
    ∃ (b : BoundedIrreducibleWeilCharacter x.k x.P) (r : ℝ), φ = {((b, 0), r)} ∧ IsSmoothCharacterBounded True x.k x.P 1 b.1 := by
  have pos : ∀ e ∈ φ, ∃ n, 0 < n ∧ IsSmoothCharacterBounded True x.k x.P n e.1.1.1 ∧ (locOf x).dim e.1 = n := fun e he => by
    obtain ⟨n, n0, ha⟩ := e.1.1.isB (b := True)
    exact ⟨n, n0, ha, by rw [dim_eq ha, h0 e he]; simp⟩
  rcases Multiset.empty_or_exists_mem φ with rfl | ⟨e, he⟩
  · simp [parameterDim] at h1
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨n, n0, ha, hd⟩ := pos e he
  have e1 : n + parameterDim t = 1 := by simpa [parameterDim, hd] using h1
  have t0 : t = 0 := by
    rcases Multiset.empty_or_exists_mem t with rfl | ⟨c, hc⟩
    · rfl
    · exfalso
      obtain ⟨m, m0, -, hm⟩ := pos c (Multiset.mem_cons_of_mem hc)
      have : m ≤ parameterDim t := by
        rw [← hm]
        exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ hc)
      omega
  subst t0
  obtain rfl : n = 1 := by simpa [parameterDim] using e1
  obtain ⟨⟨a, j⟩, r⟩ := e
  obtain rfl : j = 0 := h0 _ he
  exact ⟨a, r, rfl, ha⟩

theorem one_of_unr {a : BoundedIrreducibleWeilCharacter x.k x.P} (u : IsUnramifiedIrreducible a) : IsSmoothCharacterBounded True x.k x.P 1 a.1 := by
  obtain ⟨n, n0, ha⟩ := a.isB (b := True)
  have := ha.one
  rw [u 1 (one_mem _)] at this
  obtain rfl : n = 1 := by exact_mod_cast this.symm
  exact ha

theorem dim_cons (e : IrrF x × ℝ) (t : Multiset (IrrF x × ℝ)) :
    parameterDim (l := locOf x) (e ::ₘ t) = (locOf x).dim e.1 + parameterDim (l := locOf x) t := by
  unfold parameterDim
  exact (congrArg Multiset.sum (Multiset.map_cons _ _ _)).trans (Multiset.sum_cons _ _)

theorem trace_eq_add_twisted_characters {a b : BoundedIrreducibleWeilCharacter x.k x.P} {r r' : ℝ} {χa χb : x.W →* ℂ} (ea : a.1 = subgroupExtendByZero₃ χa) (eb : b.1 = subgroupExtendByZero₃ χb)
    {φ : Multiset (IrrF x × ℝ)} (hφ : φ = ((a, 0), r) ::ₘ {((b, 0), r')}) (g : G) (hg : g ∈ x.W) :
    Z x φ 1 g = χa ⟨g, hg⟩ * ((x.q : ℂ) ^ (-(r : ℂ))) ^ (-deg x.k x.P g) +
      χb ⟨g, hg⟩ * ((x.q : ℂ) ^ (-(r' : ℂ))) ^ (-deg x.k x.P g) := by
  have e1 : a.1 g = χa ⟨g, hg⟩ := by rw [ea]; exact subgroupExtendByZero_of_mem₂ _ hg
  have e2 : b.1 g = χb ⟨g, hg⟩ := by rw [eb]; exact subgroupExtendByZero_of_mem₂ _ hg
  rw [hφ, ← Multiset.singleton_add, map_add, Pi.add_apply, Pi.add_apply, Z_single, Z_single]
  simp only [TwistedIrreducibleInvariant, Pi.mul_apply, symPowTrace_zero, mul_one, nrm_val]
  rw [e1, e2]

theorem key2 {a b : BoundedIrreducibleWeilCharacter x.k x.P} {r r' : ℝ} (ha : IsSmoothCharacterBounded True x.k x.P 1 a.1) (hb : IsSmoothCharacterBounded True x.k x.P 1 b.1) (ua : IsUnramifiedIrreducible a)
    {φ : Multiset (IrrF x × ℝ)} (hφ : φ = ((a, 0), r) ::ₘ {((b, 0), r')})
    (H : ∀ g, IsFrob x.k x.P g → ∃ α β : ℂ, α * β = 1 ∧ ∀ (t : ℂˣ) (n : ℤ), Z x φ t (g ^ n) = α ^ (-n) + β ^ (-n)) :
    IsUnramifiedIrreducible b := by
  have hmax := x.max
  obtain ⟨χa, -, ea⟩ := ha.hom
  obtain ⟨χb, -, eb⟩ := hb.hom
  have Zv := trace_eq_add_twisted_characters ea eb hφ
  generalize (x.q : ℂ) ^ (-(r : ℂ)) = ca at Zv
  generalize (x.q : ℂ) ^ (-(r' : ℂ)) = cb at Zv
  have key : ∀ g (hg : IsFrob x.k x.P g), (χa ⟨g, mem_weilGroup_of_isFrob hg⟩ * ca ^ (-1 : ℤ)) * (χb ⟨g, mem_weilGroup_of_isFrob hg⟩ * cb ^ (-1 : ℤ)) = 1 := by
    intro g hg
    obtain ⟨α, β, hαβ, hZ⟩ := H g hg
    have gW : g ∈ x.W := mem_weilGroup_of_isFrob hg
    have d1 : deg x.k x.P g = 1 := deg_frob hg
    have z1 := hZ 1 1
    have z2 := hZ 1 2
    have e2 : g ^ (2 : ℤ) = g * g := by rw [zpow_ofNat, pow_two]
    rw [zpow_one, Zv g gW, d1] at z1
    have g2 : g * g ∈ x.W := mul_mem gW gW
    have d2 : deg x.k x.P (g * g) = 2 := by rw [deg_mul gW gW, d1]; rfl
    rw [e2, Zv _ g2, d2] at z2
    have m1 : ∀ χ : x.W →* ℂ, χ ⟨g * g, g2⟩ = χ ⟨g, gW⟩ * χ ⟨g, gW⟩ := fun χ => by
      rw [← map_mul]; rfl
    rw [m1, m1] at z2
    have ia : α ^ (-1 : ℤ) = β := by rw [zpow_neg_one]; exact inv_eq_of_mul_eq_one_right hαβ
    have ib : β ^ (-1 : ℤ) = α := by
      rw [zpow_neg_one]; exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hαβ)
    have p2 : ∀ c : ℂ, c ^ (-2 : ℤ) = (c ^ (-1 : ℤ)) ^ 2 := fun c => by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [p2, p2, p2 α, p2 β, ia, ib] at z2
    rw [ia, ib] at z1
    linear_combination (1 / 2) * (χa ⟨g, gW⟩ * ca ^ (-1 : ℤ) + χb ⟨g, gW⟩ * cb ^ (-1 : ℤ) + β + α) * z1 - (1 / 2) * z2 + hαβ
  intro τ hτ
  obtain ⟨φ0, hφ0⟩ := exists_frob x.k x.P
  have τW : τ ∈ x.W := (weil.le x).1 hτ
  have f2 : IsFrob x.k x.P (φ0 * τ) :=
    (deg_eq_one (mul_mem (mem_weilGroup_of_isFrob hφ0) τW)).1 (by rw [deg_mul (mem_weilGroup_of_isFrob hφ0) τW, deg_frob hφ0, deg_eq_zero_of_mem_localInertiaGroup hτ]; rfl)
  have k1 := key φ0 hφ0
  have k2 := key _ f2
  have m : ∀ χ : x.W →* ℂ, χ ⟨φ0 * τ, mem_weilGroup_of_isFrob f2⟩ = χ ⟨φ0, mem_weilGroup_of_isFrob hφ0⟩ * χ ⟨τ, τW⟩ := fun χ => by
    rw [← map_mul]; rfl
  have a1 : χa ⟨τ, τW⟩ = 1 := by
    have := ua τ hτ
    rw [ea] at this
    exact (subgroupExtendByZero_of_mem₂ _ τW).symm.trans this
  have e : b.1 τ = χb ⟨τ, τW⟩ := by rw [eb]; exact subgroupExtendByZero_of_mem₂ _ τW
  rw [m, m, a1, mul_one] at k2
  rw [e]
  linear_combination k2 - χb ⟨τ, τW⟩ * k1

theorem unr_of {φ : Par x} (h0 : ∀ e ∈ φ, e.1.2 = 0) (h2 : parameterDim φ = 2)
    (H : ∀ g, IsFrob x.k x.P g → ∃ α β : ℂ, α * β = 1 ∧ ∀ (t : ℂˣ) (n : ℤ), Z x φ t (g ^ n) = α ^ (-n) + β ^ (-n))
    {e : IrrF x × ℝ} (he : e ∈ φ) (u : IsUnramifiedIrreducible e.1.1) : Unr φ := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨⟨a, j⟩, r⟩ := e
  obtain rfl : j = 0 := h0 _ he
  have ha : IsSmoothCharacterBounded True x.k x.P 1 a.1 := one_of_unr u
  have d1 : parameterDim (l := locOf x) t = 1 := by
    have : (locOf x).dim (a, 0) + parameterDim (l := locOf x) t = 2 :=
      (dim_cons ((a, 0), r) t).symm.trans ((congrArg (parameterDim (l := locOf x)) ht).symm.trans h2)
    rw [dim_eq ha] at this
    simp only [zero_add, mul_one] at this
    omega
  obtain ⟨b, r', ht', hb⟩ := dim_one (fun e he => h0 e (ht ▸ Multiset.mem_cons_of_mem he)) d1
  have hφ : φ = ((a, 0), r) ::ₘ {((b, 0), r')} := by rw [ht, ht']; rfl
  have ub := key2 ha hb u hφ H
  intro c hc
  rw [hφ] at hc
  rcases Multiset.mem_cons.1 hc with rfl | hc
  · exact ⟨rfl, u⟩
  · rw [Multiset.mem_singleton.1 hc]; exact ⟨rfl, ub⟩
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl Cusp UC resP)
open WeilDeligneTheory (ptV Z mv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k : Fld} [NumberField k]

theorem jIntegralAtPrime_of_jIntegral (W : WeierstrassCurve k) (v : Pl k) (hj : IsJIntegralAt₂ W v) {P : Ideal Zb} (hv : P.under (𝓞 k) = v.asIdeal) :
    IsJIntegralAt (W.map (algebraMap k Qb)) P := by
  intro O hO
  obtain ⟨n, d, e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := k) v _ hj
  have hd : algebraMap (𝓞 k) Zb d ∉ P := fun h => d.2 (by
    have t : (d : 𝓞 k) ∈ P.under (𝓞 k) := h
    rw [hv] at t; exact t)
  have v1 : O.valuation ((algebraMap (𝓞 k) Zb d : Zb) : Qb) = 1 := le_antisymm
    ((O.valuation_le_one_iff _).2 (hO _).1) (not_lt.1 fun h => hd ((hO _).2.2 h))
  have c : ((algebraMap (𝓞 k) Zb (d : 𝓞 k) : Zb) : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k d) := rfl
  have c' : ((algebraMap (𝓞 k) Zb n : Zb) : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k n) := rfl
  have e2 := congrArg (algebraMap k Qb) e
  rw [map_mul, ← c, ← c'] at e2
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_div₀, ← O.valuation_le_one_iff]
  have e3 := congrArg O.valuation e2
  rw [map_mul, v1, mul_one] at e3
  rw [e3]
  exact (O.valuation_le_one_iff _).2 (hO _).1

theorem generalLinearAtP₂ (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch)
    (fa : TotallyRealFieldWithFrobeniusPower) [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π)
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k) (N : Fld) (fN : FiniteDimensional ℚ N)
    (gN : GalOver k N) (hN : ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → Ine (ptV k v).P ⊓ Gal K ≤ Gal N →
      ∃ a, EllipticTateModule.GoodAt K (W.map (algebraMap k Qb)) (ptV k v).P a) {g : G} {d : ℕ} (hgk : g ∈ Gal k)
    (hg : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) (d0 : 0 < d) :
    ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧ (∀ e ∈ AutomorphicRepresentationsGL.Cusp.par (ptV k v) π, e.1.2 = 0) ∧
      SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) = 2 ∧ ∃ (α β : ℂ) (b : ℤ), α * β = 1 ∧
        α + β = (b : ℂ) / (√((GaloisComparison.qq k (ptV k v).P ^ d : ℕ)) : ℝ) ∧
        (∀ (t : ℂˣ) (n : ℤ), Z (ptV k v) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) t (g ^ n) = α ^ (-n) + β ^ (-n)) ∧
        ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
          (l : Zb) ∉ (ptV k v).P → Unram K (ptV k v).P ρ ∧ (ρ g).val.trace = b := by
  have hP := (ptV k v).max
  obtain ⟨K, h, fK, tK, fr, qK, hI⟩ := fa k (ptV k v).P g N d hP hgk hg fN gN d0
  haveI : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨a₀, ga⟩ := hN K h fK hI
  obtain ⟨πK, hK, hMK, hb⟩ := bc mf C sm B X T h W π hW hM
  let w : Pl K := (WeilDeligneTheory.ptP K fK (ptV k v).P hP).v
  have hw : (ptV k v).P.under (𝓞 K) = w.asIdeal := rfl
  have hK0 : (W.map (incl h)).Δ ≠ 0 := (W.map (incl h)).isUnit_Δ.ne_zero
  have BK := goodAt_compare_good B (W.map (incl h)) hK0 hP w hw
  rw [map_incl] at BK
  have gd : Good (W.map (incl h)) w := BK.2.2.2 a₀ ga
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := (AutomorphicRepresentationsGL.CM.over_iff h v w hw).2 (ptV k v).ov
  have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have ep := hb v w o
  let uK : UC K := ⟨⟨2, πK⟩, two_pos, hK.1⟩
  have pw := pu K uK w
  have sp : RamanujanSelberg.sph uK w := (hMK w gd).1
  have hu : SymmetricPowerDeduction.Loc.Unr (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π)) :=
    ep ▸ pw.1.1 sp
  have hs : SymmetricPowerDeduction.Loc.sat (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π)) =
      rt ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ)) :=
    (congrArg SymmetricPowerDeduction.Loc.sat ep.symm).trans ((pw.2 sp).trans (hMK w gd).2)
  obtain ⟨α, β, s1, s2, s3⟩ := exists_add_mul_roots_eq ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ))
  refine ⟨K, h, fK, res_zero ov hu, ?_, α, β, a (W.map (incl h)) w, s2, ?_, ?_, ?_⟩
  · have c := AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_card hu
    rw [hs, s3] at c
    rw [← WeilDeligneTheory.dim_restrictParameter WeilDeligneTheory.weil ov]
    exact c.symm
  · rw [s1, ← qK, show q w = GaloisComparison.qq K (ptV k v).P from BK.2.1.symm]
  · intro t n
    rw [trace_frobenius_pow_of_unramified_restriction v h w hw _ hu fr t n, hs, s3]
    simp
  · intro l _ e ρ hT hl
    have hTK : EllipticTateModule.Tate K (W.map (algebraMap k Qb)) e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti h hg)⟩
    obtain ⟨un, f⟩ := T l K _ e ρ _ _ BK.1 hTK hP (BK.2.2.1 gd) hl
    exact ⟨un, (f g fr).1⟩
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (ptV Z LocalInertiaGroup)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k : Fld} [NumberField k]

theorem fin_img {Γ M : Type*} [Group Γ] [Group M] (I L : Subgroup Γ) [L.FiniteIndex] (r : Γ → M)
    (hr : ∀ a ∈ I, ∀ b ∈ I, r (a * b) = r a * r b) (ht : ∀ g ∈ I, g ∈ L → r g = 1) : (r '' I).Finite := by
  have hc : ∀ m : r '' I, ∃ a ∈ I, r a = m := fun m => m.2
  choose c c1 c2 using hc
  have : Finite (r '' I) := Finite.of_injective (fun m => (QuotientGroup.mk (c m) : Γ ⧸ L)) fun m m' e => by
    have e' := QuotientGroup.eq.1 e
    have i1 : (c m)⁻¹ * c m' ∈ I := mul_mem (inv_mem (c1 m)) (c1 m')
    have := hr _ (c1 m) _ i1
    rw [ht _ i1 e', mul_one, mul_inv_cancel_left, c2, c2] at this
    exact Subtype.ext this.symm
  exact Set.toFinite _

theorem mul_inertia_smul_sub_pow_mem {P : Ideal Zb} {a τ : G} {Q : ℕ} (ha : a ∈ Dec P) (h : ∀ x : Zb, a • x - x ^ Q ∈ P) (hτ : τ ∈ Ine P)
    (x : Zb) : (a * τ) • x - x ^ Q ∈ P := by
  have h1 : τ • x - x ∈ P := (AddSubgroup.mem_inertia.1 hτ) x
  have h2 : a • (τ • x - x) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul a _ P h1
    rwa [mem_Dec.1 ha] at this
  have := P.add_mem h2 (h x)
  rw [smul_sub] at this
  simpa [mul_smul] using this

theorem inv_sum {α β : ℂ} (h : α * β = 1) : α ^ (-1 : ℤ) + β ^ (-1 : ℤ) = α + β := by
  rw [zpow_neg_one, zpow_neg_one, inv_eq_of_mul_eq_one_right h,
    inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h), add_comm]

theorem hom_inv {l : ℕ} [Fact l.Prime] {ρ : Rep 2 ℤ_[l]} {H : Subgroup G} (hh : IsHom H ρ) {g : G} (hg : g ∈ H) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  have one : ρ 1 = 1 := by simpa using hh 1 (one_mem _) 1 (one_mem _)
  have := hh g hg _ (inv_mem hg)
  rw [mul_inv_cancel, one] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem core (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower) (pg : PotentiallyGoodReduction) (no : NeronOggShafarevichPotentiallyGood)
    (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (B : EllipticTateModule.T.MinimalModelComparison) [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k)
    (hj : IsJIntegralAt₂ W v) (ng : ¬ Good W v) : ∀ e ∈ AutomorphicRepresentationsGL.Cusp.par (ptV k v) π, ¬ WeilDeligneTheory.IsUnramifiedIrreducible e.1.1 := by
  intro e he u
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := goodAt_compare_good B W hW0 hP v hv
  have hJ := jIntegralAtPrime_of_jIntegral W v hj hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP hJ
  have AT := fun {g : G} {d : ℕ} => @generalLinearAtP₂ k _ mf C sm B X T pu fa _ W _ π hW hM v N fN gN hN g d
  obtain ⟨φ0, hφ0⟩ := exists_frob k (ptV k v).P
  have a1 : ∀ g, IsFrob k (ptV k v).P g → ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ 1) ∈ (ptV k v).P := fun g hg x => by
    rw [pow_one]; exact hg.2 x
  obtain ⟨K0, _, f0, z0, d2, _, _, _, _, _, _, hρ0⟩ := AT hφ0.1 (a1 _ hφ0) one_pos
  have hun : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) := unr_of z0 d2 (fun g hg => by
    obtain ⟨_, _, _, _, _, α, β, _, p, _, hZ, _⟩ := AT hg.1 (a1 g hg) one_pos
    exact ⟨α, β, p, hZ⟩) he u
  obtain ⟨l, lp, hl⟩ := ex_l _ hP
  haveI : Fact l.Prime := ⟨lp⟩
  obtain ⟨e', ρ, hT⟩ := ((X k _ Bk.1).2.2.2.2 l).1
  have hom : IsHom (Gal k) ρ := (((X k _ Bk.1).2.2.2.2 l).2 e' ρ hT).1
  have same : ∀ (g g' : G) (d : ℕ), g ∈ Gal k → g' ∈ Gal k →
      (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) →
      (∀ x : Zb, g' • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) → 0 < d →
      (ρ g).val.trace = (ρ g').val.trace := by
    intro g g' d hg hg' ag ag' d0
    obtain ⟨_, _, _, _, _, α, β, b, p, s, hZ, hr⟩ := AT hg ag d0
    obtain ⟨_, _, _, _, _, α', β', b', p', s', hZ', hr'⟩ := AT hg' ag' d0
    have D := isDeg_of (P := (ptV k v).P) hg ag
    have D' := isDeg_of (P := (ptV k v).P) hg' ag'
    have dg : WeilDeligneTheory.deg (ptV k v).k (ptV k v).P g = d := D.deg_eq
    have dg' : WeilDeligneTheory.deg (ptV k v).k (ptV k v).P g' = d := D'.deg_eq
    have z := hZ 1 1
    have z' := hZ' 1 1
    rw [zpow_one, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_unr hun 1 (WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, D⟩), dg, inv_sum p, s] at z
    rw [zpow_one, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_unr hun 1 (WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, D'⟩), dg', inv_sum p', s'] at z'
    have Q0 : ((√((GaloisComparison.qq k (ptV k v).P ^ d : ℕ)) : ℝ) : ℂ) ≠ 0 := by
      have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ k (ptV k v).P
      have : (0 : ℝ) < (GaloisComparison.qq k (ptV k v).P ^ d : ℕ) := by exact_mod_cast pow_pos (by omega) d
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    have e1 : (b : ℂ) = b' := (div_left_inj' Q0).1 (z.symm.trans z')
    have e2 : b = b' := by exact_mod_cast e1
    rw [(hr l e' ρ hT hl).2, (hr' l e' ρ hT hl).2, e2]
  have hφD : φ0 ∈ Dec (ptV k v).P := (WeilDeligneTheory.frob_loc hφ0).1
  have g2 : ∀ x : Zb, (φ0 * φ0) • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ 2) ∈ (ptV k v).P := fun x => by
    have h1 : φ0 • φ0 • x - (φ0 • x) ^ GaloisComparison.qq k (ptV k v).P ∈ (ptV k v).P := hφ0.2 _
    have h2 : φ0 • x - x ^ GaloisComparison.qq k (ptV k v).P ∈ (ptV k v).P := hφ0.2 x
    rw [← Ideal.Quotient.eq] at h1 h2 ⊢
    rw [mul_smul, h1, map_pow, h2, ← map_pow, ← pow_mul, pow_two]
  have hII : ∀ a ∈ LocalInertiaGroup k (ptV k v).P, ∀ b ∈ LocalInertiaGroup k (ptV k v).P, ρ (a * b) = ρ a * ρ b :=
    fun a ha b hb => hom a ha.2 b hb.2
  let H : Subgroup (GL (Fin 2) ℤ_[l]) :=
    { carrier := ρ '' (LocalInertiaGroup k (ptV k v).P : Set G)
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, hII a ha b hb⟩
      one_mem' := ⟨1, one_mem _, by simpa using hII 1 (one_mem _) 1 (one_mem _)⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, hom_inv hom ha.2⟩ }
  have hF : (H : Set (GL (Fin 2) ℤ_[l])).Finite := by
    have := WeilDeligneTheory.gal_fi f0
    exact fin_img _ (Gal K0) ρ hII fun g h1 h2 => (hρ0 l e' ρ hT hl).1 g ⟨h1.1, h2⟩
  have hφk := hφ0.1
  have ch := fin_triv H hF (ρ φ0) (by
      rintro _ ⟨τ, hτ, rfl⟩
      constructor
      · refine ⟨φ0 * τ * φ0⁻¹, WeilDeligneTheory.conj_II' (WeilDeligneTheory.frob_loc hφ0) hτ, ?_⟩
        rw [hom _ (mul_mem hφk hτ.2) _ (inv_mem hφk), hom _ hφk _ hτ.2, hom_inv hom hφk]
      · refine ⟨φ0⁻¹ * τ * φ0, WeilDeligneTheory.conj_mem_localInertiaGroup (WeilDeligneTheory.frob_loc hφ0) hτ, ?_⟩
        rw [hom _ (mul_mem (inv_mem hφk) hτ.2) _ hφk, hom _ (inv_mem hφk) _ hτ.2, hom_inv hom hφk]) (by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [← hom _ hφk _ hτ.2]
      exact same _ _ 1 (mul_mem hφk hτ.2) hφk (mul_inertia_smul_sub_pow_mem hφD (a1 _ hφ0) hτ.1) (a1 _ hφ0) one_pos) (by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [← hom _ hφk _ hφk, ← hom _ (mul_mem hφk hφk) _ hτ.2]
      exact same _ _ 2 (mul_mem (mul_mem hφk hφk) hτ.2) (mul_mem hφk hφk)
        (mul_inertia_smul_sub_pow_mem (mul_mem hφD hφD) g2 hτ.1) g2 two_pos)
  have un : Unram k (ptV k v).P ρ := fun g hg => ch _ ⟨g, hg, rfl⟩
  obtain ⟨b, gb⟩ := no l k _ e' ρ _ Bk.1 hT hP hl hJ un
  exact ng (Bk.2.2.2 b gb)
end TotallyRealModularity.ConstantTraceCosets
end
end
section
open scoped Classical
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity

theorem locZOf' : LocZOf' := by
  intro mf C _ sm _ pu fa pg no X T B k _ _ W _ π hW hM v hj ng
  refine ⟨UnramifiedQuadraticLocalFactors.not_mult W v hj, fun s => ?_⟩
  have hc := ConstantTraceCosets.core mf C sm pu fa pg no X T B W π hW hM v hj ng
  refine Multiset.prod_eq_one fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  exact if_neg (hc e he)
end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.TateModuleCompatibility

theorem weil' : WeilDeligneTheory.T.Weil := LocalCoefficients.wlf.weil

theorem sq0 {E : Type} [Field E] {N : Matrix (Fin 2) (Fin 2) E} (h : IsNilpotent N) : N * N = 0 := by
  have t1 : N.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  obtain ⟨k, hk⟩ := h
  have d1 : N.det = 0 := by
    have := congrArg Matrix.det hk
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff'.1 this |>.1
  rw [Matrix.trace_fin_two] at t1
  rw [Matrix.det_fin_two] at d1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination N 0 0 * t1 - d1
  · linear_combination N 0 1 * t1
  · linear_combination N 1 0 * t1
  · linear_combination N 1 1 * t1 - d1

theorem tr_exp {A N : Matrix (Fin 2) (Fin 2) ℂ} (hN : IsNilpotent N) {ν : ℂ} (hr : A * N = ν • (N * A)) (hν : ν ≠ 1)
    (c : ℂ) : (A * IsNilpotent.exp (c • N)).trace = A.trace := by
  have s0 : (c • N) ^ 2 = 0 := by rw [pow_two, smul_mul_smul_comm, sq0 hN, smul_zero]
  have t0 : (A * N).trace = 0 := by
    have h1 : (A * N).trace = ν * (N * A).trace := by
      rw [hr, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm N A] at h1
    have h2 : (1 - ν) * (A * N).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hν))
  rw [IsNilpotent.exp_eq_sum s0]
  simp [Finset.sum_range_succ, mul_add, Matrix.trace_add, Matrix.trace_smul, t0]

theorem q_one (x : Pt) : 1 < x.q := (weil'.phi x).2.2.1

theorem zpow_ne_one (x : Pt) {m : ℤ} (hm : m ≠ 0) : ((x.q : ℂ) ^ m) ≠ 1 := by
  intro h
  have q1 := q_one x
  have h' : (((x.q : ℝ) ^ m : ℝ) : ℂ) = 1 := by push_cast; exact h
  have hr : ((x.q : ℝ) ^ m) = 1 := by exact_mod_cast h'
  have : (x.q : ℝ) ^ m = (x.q : ℝ) ^ (0 : ℤ) := by rw [hr, zpow_zero]
  exact hm (zpow_right_injective₀ (by positivity) (by exact_mod_cast q1.ne') this)

theorem trace_eq_trace_weilDeligne {x : Pt} {r : G → Mat 2 ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ 2} (a : AlgebraicWeilDeligne r V) (w : x.W)
    (hw : deg x.k x.P w ≠ 0) : (r w).trace = (V.ρ w).trace := by
  obtain ⟨c, hc⟩ := a.w w
  rw [hc]
  exact tr_exp V.nil (V.rel w) (zpow_ne_one x hw) c

theorem seq_down {s s' : ℕ → ℂ} {t d : ℂ} (hd : d ≠ 0) (hs : ∀ n, s (n + 2) = t * s (n + 1) - d * s n)
    (hs' : ∀ n, s' (n + 2) = t * s' (n + 1) - d * s' n) (n0 : ℕ) (h : ∀ n, n0 ≤ n → s n = s' n) (n : ℕ) :
    s n = s' n := by
  have key : ∀ j n, n0 ≤ n + j → s n = s' n := by
    intro j
    induction j with
    | zero => intro n hn; exact h n (by simpa using hn)
    | succ j ih =>
      intro n hn
      have e1 := ih (n + 1) (by omega)
      have e2 := ih (n + 2) (by omega)
      have a := hs n
      have b := hs' n
      rw [e1, e2] at a
      have : d * s n = d * s' n := by linear_combination a - b
      exact mul_left_cancel₀ hd this
  exact key n0 n (by omega)

theorem ch2 (M : Matrix (Fin 2) (Fin 2) ℂ) : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_fin_two_eq_trace (M : Matrix (Fin 2) (Fin 2) ℂ) : M.det = (M.trace ^ 2 - (M * M).trace) / 2 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem tr_all {x : Pt} (A B : x.W →* Mat 2 ℂ)
    (h : ∀ w : x.W, deg x.k x.P w < 0 → (A w).trace = (B w).trace) (w : x.W) : (A w).trace = (B w).trace := by
  have := x.fd; have := x.max
  let F : x.W := ⟨Phi x.k x.P, (weil'.phi x).1⟩
  have dF : deg x.k x.P F = -1 := (weil'.phi x).2.1
  have dpow : ∀ n : ℕ, deg x.k x.P ((F ^ n * w : x.W) : G) = -n + deg x.k x.P w := fun n => by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, weil'.mul x _ (pow_mem F.2 n) _ w.2, ← zpow_natCast,
      deg_zpow F.2, dF]; ring
  set M := A F; set M' := B F
  have tM : M.trace = M'.trace := h F (by rw [dF]; omega)
  have tM2 : (M * M).trace = (M' * M').trace := by
    rw [← map_mul, ← map_mul]; exact h _ (by rw [Subgroup.coe_mul, weil'.mul x _ F.2 _ F.2, dF]; omega)
  have dM : M.det = M'.det := by rw [det_fin_two_eq_trace, det_fin_two_eq_trace, tM, tM2]
  have inv : M * A F⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have d0 : M.det ≠ 0 := fun z => by
    have := congrArg Matrix.det inv
    rw [Matrix.det_mul, z, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let s : ℕ → ℂ := fun n => (M ^ n * A w).trace
  let s' : ℕ → ℂ := fun n => (M' ^ n * B w).trace
  have hrec : ∀ (N : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) n,
      (N ^ (n + 2) * X).trace = N.trace * (N ^ (n + 1) * X).trace - N.det * (N ^ n * X).trace := by
    intro N X n
    have e1 : N ^ (n + 2) * X = (N * N) * (N ^ n * X) := by
      rw [show n + 2 = 2 + n by ring, pow_add, pow_two, Matrix.mul_assoc]
    have e2 : N ^ (n + 1) * X = N * (N ^ n * X) := by rw [pow_succ', Matrix.mul_assoc]
    rw [e1, e2, ch2, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have e := seq_down (s := s) (s' := s') (t := M.trace) d0 (fun n => hrec M (A w) n)
    (fun n => by show (M' ^ (n + 2) * B w).trace = _; rw [tM, dM]; exact hrec M' (B w) n)
    ((deg x.k x.P w).toNat + 1) (fun n hn => by
      show (M ^ n * A w).trace = (M' ^ n * B w).trace
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      exact h _ (by rw [dpow]; omega)) 0
  simpa [s, s'] using e

theorem nrm_real (x : Pt) (s : ℝ) (g : G) :
    nrm x.k x.P s g = (((x.q : ℝ) ^ ((deg x.k x.P g : ℝ) * s) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl

theorem sg1_ne (x : Pt) (g : G) : sg 1 (tau weil' x g) ≠ 0 := by
  have e : sg 1 (tau weil' x g) = ((tau weil' x g : ℂˣ) : ℂ) + (((tau weil' x g)⁻¹ : ℂˣ) : ℂ) := by
    simp [sg, Finset.sum_range_succ]
  have q0 : (0 : ℝ) < x.q := by have := q_one x; positivity
  set r : ℝ := (x.q : ℝ) ^ ((deg x.k x.P g : ℝ) * (1 / 2)) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos q0 _
  have tv : ((tau weil' x g : ℂˣ) : ℂ) = (r : ℂ) := by
    rw [tau, Units.val_mk0, hr, ← nrm_real]; norm_num
  rw [e, Units.val_inv_eq_inv_val, tv]
  exact_mod_cast (add_pos r0 (inv_pos.2 r0)).ne'

theorem character_eq_of_trace_eq {x : Pt} {A B : x.W →* Mat 2 ℂ} (h : ∀ w, (A w).trace = (B w).trace) : ch A = ch B := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [ch, subgroupExtendByZero_of_mem₂ _ hg, h]
  · simp only [ch, subgroupExtendByZero_of_not_mem _ hg]

theorem par_eq2 {x : Pt} {V V' : WeilDeligneRep₂ x.k x.P ℂ 2} (hc : ch V.ρ = ch V'.ρ) (hN : V.N = 0 ↔ V'.N = 0) :
    V.par = V'.par := by
  by_cases h : V.N = 0
  · rw [WeilDeligneTheory.P.par_N0 V h, WeilDeligneTheory.P.par_N0 V' (hN.1 h), hc]
  · have h' : V'.N ≠ 0 := fun e => h (hN.2 e)
    have : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
    obtain ⟨a, z, ea⟩ := LocalCoefficients.PrincipalSeriesSegments.par_single (n := 1) V (by simpa using h)
    obtain ⟨b, z', eb⟩ := LocalCoefficients.PrincipalSeriesSegments.par_single (n := 1) V' (by simpa using h')
    have hp : chP x V.par = chP x V'.par := by rw [WeilDeligneTheory.P.character_par, WeilDeligneTheory.P.character_par, hc]
    rw [ea, eb] at hp ⊢
    have key : ∀ g, (a.1 * nrm x.k x.P (z : ℂ)) g = (b.1 * nrm x.k x.P (z' : ℂ)) g := fun g => by
      have e := (parameterCharacter_eq_invariant weil' x _ g).symm.trans ((congrFun hp g).trans (parameterCharacter_eq_invariant weil' x _ g))
      simp only [Z_single] at e
      exact mul_right_cancel₀ (sg1_ne x g) e
    refine Z_inj weil' x (funext fun t => funext fun g => ?_)
    rw [Z_single, Z_single]
    show (a.1 * nrm x.k x.P (z : ℂ)) g * sg 1 t = (b.1 * nrm x.k x.P (z' : ℂ)) g * sg 1 t
    rw [key g]

theorem N0_of_unr {x : Pt} {r : G → Mat 2 ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ 2} (a : AlgebraicWeilDeligne r V) {K : Fld}
    (fK : FiniteDimensional ℚ K) (h : ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal K → r σ = 1) : V.N = 0 := by
  obtain ⟨t, N₀, fN, e, ex⟩ := a.t
  have := fN; have := fK
  obtain ⟨σ, hσ, hσK, t0⟩ := ex (N₀ ⊔ K) inferInstance
  have e1 := (e σ hσ (Gal_anti le_sup_left hσK)).symm.trans (h σ hσ (Gal_anti le_sup_right hσK))
  have z := WeilDeligneTheory.exp_inj (V.nil.smul _) .zero (e1.trans IsNilpotent.exp_zero.symm)
  exact (smul_eq_zero_iff_right t0).1 z

theorem unr_of_N0 {x : Pt} {r : G → Mat 2 ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ 2} (a : AlgebraicWeilDeligne r V) (h : V.N = 0) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal N' → r σ = 1 := by
  obtain ⟨N', fN, hN⟩ := V.smooth
  refine ⟨N', fN, fun σ hσ hN' => ?_⟩
  have m : σ ∈ x.W := (weil'.le x).1 hσ
  rw [show σ = ((⟨σ, m⟩ : x.W) : G) from rfl, AutomorphicRepresentationsGL.Wf.eq_N0 a h]
  exact hN ⟨σ, m⟩ hσ hN'

variable {l : ℕ} [Fact l.Prime]

def cl (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap (Ol l) (Ql l)).comp (EllipticTateModule.zO l)

theorem cl_inj : Function.Injective (cl l) := fun a b h => by
  have h' : algebraMap ℚ_[l] (Ql l) (a : ℚ_[l]) = algebraMap ℚ_[l] (Ql l) (b : ℚ_[l]) := h
  exact Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective h')

theorem gen_dual_val₃ (ρ : Rep 2 ℤ_[l]) (g : G) : (gen (EllipticTateModule.du ρ) g).val = (Matrix.transpose ((ρ g)⁻¹).val).map (cl l) := by
  ext i j; rfl

theorem tr_inv {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (hom : IsHom H ρ) {g : G} (hg : g ∈ H) (ι : Ql l ≃+* ℂ) :
    (((gen (EllipticTateModule.du ρ) g⁻¹).val).map ι.toRingHom).trace = ι (cl l ((ρ g).val.trace)) := by
  rw [gen_dual_val₃, ConstantTraceCosets.hom_inv hom hg, inv_inv, Matrix.map_map]
  simp [Matrix.trace_fin_two]

theorem one_of {ρ : Rep 2 ℤ_[l]} {g : G} (ι : Ql l ≃+* ℂ)
    (h : ((gen (EllipticTateModule.du ρ) g).val).map ι.toRingHom = 1) : ρ g = 1 := by
  rw [gen_dual_val₃, Matrix.map_map] at h
  have inj : Function.Injective (ι.toRingHom.comp (cl l)) := ι.injective.comp cl_inj
  have h2 : (Matrix.transpose ((ρ g)⁻¹).val).map (ι.toRingHom.comp (cl l)) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]).map (ι.toRingHom.comp (cl l)) := by
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm
  have h3 := Matrix.map_injective inj h2
  have h4 : ((ρ g)⁻¹).val = 1 := by simpa using congrArg Matrix.transpose h3
  exact inv_eq_one.1 (Units.ext h4)

theorem map_one_of {ρ : Rep 2 ℤ_[l]} {g : G} (ι : Ql l ≃+* ℂ) (h : ρ g = 1) :
    ((gen (EllipticTateModule.du ρ) g).val).map ι.toRingHom = 1 := by
  rw [gen_dual_val₃, h]; simp

theorem N0_iff {x : Pt} {φ : Par x} {V : WeilDeligneRep₂ x.k x.P ℂ 2} (hV : V.par = φ) : V.N = 0 ↔ ∀ e ∈ φ, e.1.2 = 0 := by
  constructor
  · intro h e he
    rw [← hV, WeilDeligneTheory.P.par_N0 V h] at he
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 he
    rfl
  · intro h
    by_contra hn
    have : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
    obtain ⟨a, z, ea⟩ := LocalCoefficients.PrincipalSeriesSegments.par_single (n := 1) V (by simpa using hn)
    have := h ((a, 1), z) (by rw [← hV, ea]; exact Multiset.mem_singleton_self _)
    exact one_ne_zero this

theorem weilDeligne_param_eq_at_place {x : Pt} (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ) (hom : IsHom (Gal x.k) ρ)
    (hrep : IsRep (Gal x.k) (EllipticTateModule.du ρ)) (hl : (l : Zb) ∉ x.P) (φ : Par x) (hd : SymmetricPowerDeduction.Loc.parameterDim φ = 2)
    (hv : ∀ g ∈ x.W, 0 < deg x.k x.P g → ι (cl l ((ρ g).val.trace)) = chP x φ g⁻¹)
    (hN : (∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal K → ρ σ = 1) ↔ ∀ e ∈ φ, e.1.2 = 0) :
    wdPar x ι (fun g => (gen (EllipticTateModule.du ρ) g).val) = φ := by
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen (EllipticTateModule.du ρ)) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  obtain ⟨V', hV'⟩ := LocalCoefficients.Det.ex_wd (n := 2) φ hd
  show ((wd x.k x.P fun g => (gen (EllipticTateModule.du ρ) g).val).map ι.toRingHom).par = φ
  rw [← hV']
  refine par_eq2 (character_eq_of_trace_eq (tr_all _ _ fun w hw => ?_)) ?_
  · have hw' : 0 < deg x.k x.P ((w : G)⁻¹) := by rw [deg_inv w.2]; omega
    have e1 := trace_eq_trace_weilDeligne aw w hw.ne
    have e2 := tr_inv hom ((weil'.le x).2 (inv_mem w.2)).2 ι
    rw [inv_inv] at e2
    refine e1.symm.trans ?_
    show (((gen (EllipticTateModule.du ρ) (w : G)).val).map ι.toRingHom).trace = _
    rw [e2, hv _ (inv_mem w.2) hw', inv_inv]
    have := congrFun (WeilDeligneTheory.P.character_par V') (w : G)
    rw [hV', ch, subgroupExtendByZero_coe] at this
    exact this
  · rw [N0_iff hV', ← hN]
    constructor
    · intro h0
      obtain ⟨N', fN, hN'⟩ := unr_of_N0 aw h0
      exact ⟨N', fN, fun σ hσ hK => one_of ι (hN' σ hσ hK)⟩
    · rintro ⟨K, fK, hK⟩
      exact N0_of_unr aw fK fun σ hσ hσK => map_one_of ι (hK σ hσ hσK)

end TotallyRealModularity.TateModuleCompatibility
end
end
