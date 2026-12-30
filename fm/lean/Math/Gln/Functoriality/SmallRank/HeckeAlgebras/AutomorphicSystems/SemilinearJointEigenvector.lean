import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.IsomorphismClasses
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
section

open Polynomial
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
section
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem comm_aeval {A B : Module.End ℂ X} (h : Commute A B) (q : ℂ[X]) : Commute (aeval A q) B := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_left hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c B).mul_left (h.pow_left n)

variable {k M : Type} [Field k] [AddCommGroup M] [Module k M] (e : k ≃+* ℂ)

theorem map_pow_apply (Φ : X →ₛₗ[e.symm.toRingHom] M) {A : Module.End ℂ X} {A' : Module.End k M}
    (hA : ∀ x, Φ (A x) = A' (Φ x)) (n : ℕ) (x : X) : Φ ((A ^ n) x) = (A' ^ n) (Φ x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hA]

theorem map_aeval (Φ : X →ₛₗ[e.symm.toRingHom] M) {A : Module.End ℂ X} {A' : Module.End k M}
    (hA : ∀ x, Φ (A x) = A' (Φ x)) (q : ℂ[X]) (x : X) :
    Φ (aeval A q x) = aeval A' (q.map e.symm.toRingHom) (Φ x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, Polynomial.map_add, map_add, LinearMap.add_apply]
  | monomial n c =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smulₛₗ, map_pow_apply e Φ hA]

theorem aeval_eig {A' : Module.End k M} {u : k} {f : M} (hf : A' f = u • f) (q : k[X]) :
    aeval A' q f = q.eval u • f := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    have : ∀ n : ℕ, (A' ^ n) f = u ^ n • f := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, hf, map_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [aeval_monomial, Module.End.mul_apply, this, Module.algebraMap_end_apply, eval_monomial, smul_smul]

end
end S1
end TameTaylorWilesSystems
end
section

open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {k M : Type} [Field k] [AddCommGroup M] [Module k M]
  (e : k ≃+* ℂ)

theorem comm_sub {A B : Module.End ℂ V} (h : Commute A B) (c : ℂ) (m : ℕ) :
    Commute A ((B - c • 1) ^ m) := (h.sub_right ((Commute.one_right A).smul_right c)).pow_right m

theorem aeval_X_sub_C_pow (A : Module.End ℂ V) (c : ℂ) (m : ℕ) : aeval A ((X - C c) ^ m) = (A - c • 1) ^ m := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem joint_eig {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℂ V] (T : ι → Module.End ℂ V)
    (hc : ∀ i j, Commute (T i) (T j)) (T' : ι → Module.End k M) (Φ : V →ₛₗ[e.symm.toRingHom] M)
    (hΦ : ∀ j x, Φ (T j x) = T' j (Φ x)) (x₀ : V) (hf : Φ x₀ ≠ 0) (u : ι → k)
    (hu : ∀ j, T' j (Φ x₀) = u j • Φ x₀) : ∃ x : V, x ≠ 0 ∧ ∀ j, T j x = e (u j) • x := by
  have P1 : ∀ s : Finset ι, ∃ x, (∃ c : k, c ≠ 0 ∧ Φ x = c • Φ x₀) ∧
      ∀ j ∈ s, ∃ m, (((T j - e (u j) • 1 : Module.End ℂ V)) ^ m) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x₀, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, by simp⟩
    | insert j s hj ih =>
      obtain ⟨x, ⟨c, hc0, hx⟩, hs⟩ := ih
      have hp : (T j).charpoly ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
      set q := (T j).charpoly /ₘ (X - C (e (u j))) ^ ((T j).charpoly.rootMultiplicity (e (u j)))
      have hq : q.eval (e (u j)) ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero _ hp
      have hev : (q.map e.symm.toRingHom).eval (u j) = e.symm (q.eval (e (u j))) := by
        rw [eval_map, show u j = e.symm.toRingHom (e (u j)) by simp, eval₂_at_apply]; simp
      refine ⟨aeval (T j) q x, ⟨c * (q.map e.symm.toRingHom).eval (u j), mul_ne_zero hc0 ?_, ?_⟩, ?_⟩
      · rw [hev]; exact fun h => hq (e.symm.injective (h.trans (map_zero _).symm))
      · rw [map_aeval e Φ (hΦ j), hx, map_smul, aeval_eig (hu j), smul_smul, mul_comm]
      · intro j' hj'
        rcases Finset.mem_insert.1 hj' with rfl | hj'
        · refine ⟨(T j').charpoly.rootMultiplicity (e (u j')), ?_⟩
          rw [← aeval_X_sub_C_pow, ← Module.End.mul_apply, ← map_mul, pow_mul_divByMonic_rootMultiplicity_eq,
            LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
        · obtain ⟨m, hm⟩ := hs j' hj'
          refine ⟨m, ?_⟩
          rw [← Module.End.mul_apply, ← (comm_aeval (comm_sub (hc j j') (e (u j')) m) q).eq,
            Module.End.mul_apply, hm, map_zero]
  obtain ⟨x₁, ⟨c, hc0, hx₁⟩, hgen⟩ := P1 Finset.univ
  have hx₁0 : x₁ ≠ 0 := fun h => hf (by
    rw [h, map_zero, eq_comm] at hx₁; exact (smul_eq_zero.1 hx₁).resolve_left hc0)
  have P2 : ∀ s : Finset ι, ∃ x, x ≠ 0 ∧ (∀ j, ∃ m, (((T j - e (u j) • 1 : Module.End ℂ V)) ^ m) x = 0) ∧
      ∀ j ∈ s, T j x = e (u j) • x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x₁, hx₁0, fun j => hgen j (Finset.mem_univ j), by simp⟩
    | insert j s hj ih =>
      obtain ⟨x, hx0, hxg, hxs⟩ := ih
      set A := T j - e (u j) • 1
      have ex : ∃ i, (A ^ (i + 1)) x = 0 := by
        obtain ⟨m, hm⟩ := hxg j
        rcases m with _ | m
        · simp at hm; exact absurd hm hx0
        · exact ⟨m, hm⟩
      set i := Nat.find ex
      have hi : (A ^ (i + 1)) x = 0 := Nat.find_spec ex
      have hw : (A ^ i) x ≠ 0 := by
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · rw [h0]; simpa using hx0
        · have := Nat.find_min ex (show i - 1 < i by omega)
          rwa [Nat.sub_add_cancel hpos] at this
      refine ⟨(A ^ i) x, hw, fun j' => ?_, fun j' hj' => ?_⟩
      · obtain ⟨m, hm⟩ := hxg j'
        refine ⟨m, ?_⟩
        rw [← Module.End.mul_apply, ← ((comm_sub (hc j j') (e (u j')) m).sub_left
          ((Commute.one_left _).smul_left (e (u j)))).pow_left i |>.eq, Module.End.mul_apply, hm, map_zero]
      · rcases Finset.mem_insert.1 hj' with rfl | hj'
        · have : A ((A ^ i) x) = 0 := by rw [← Module.End.mul_apply, ← pow_succ']; exact hi
          simpa [A, sub_eq_zero] using this
        · have hcA : Commute (T j') (A ^ i) := ((hc j' j).sub_right ((Commute.one_right _).smul_right _)).pow_right i
          rw [← Module.End.mul_apply, hcA.eq, Module.End.mul_apply, hxs j' hj', map_smul]
  obtain ⟨x, hx0, -, hx⟩ := P2 Finset.univ
  exact ⟨x, hx0, fun j => hx j (Finset.mem_univ j)⟩

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section

theorem characterClass_injective {x : WeilDeligneTheory.Pt} : Function.Injective (BaseChangeAndInduction.ch : BaseChangeAndInduction.Chr x → LocalHarmonicAnalysis.LinkedSegments.Cl x) := by
  intro χ χ' e
  obtain ⟨f, E, hE⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e
  ext z
  let g : GL (Fin 1) x.K := Matrix.GeneralLinearGroup.scalar (Fin 1) z
  have hd : ∀ h : GL (Fin 1) x.K, Matrix.GeneralLinearGroup.det
      (Units.map (Matrix.reindexAlgEquiv x.K x.K f).toMulEquiv.toMonoidHom h) = Matrix.GeneralLinearGroup.det h :=
    fun h => Units.ext (by simp [Subsingleton.elim (f.symm 0) 0])
  have hg : Matrix.GeneralLinearGroup.det g = z := Units.ext (by simp [g, Matrix.GeneralLinearGroup.scalar])
  let o : (AutomorphicRepresentationsGL.reidx f (LocalCoefficients.chr x χ)).Y := (1 : ℂ)
  have := hE g o
  change E ((χ (Matrix.GeneralLinearGroup.det
      (Units.map (Matrix.reindexAlgEquiv x.K x.K f).toMulEquiv.toMonoidHom g)) : ℂ) • o) =
    (χ' (Matrix.GeneralLinearGroup.det g) : ℂ) • (E o) at this
  rw [hd, hg, map_smul] at this
  have h1 : E o ≠ 0 := fun h => (one_ne_zero : (1:ℂ) ≠ 0) (E.injective (h.trans (map_zero E).symm))
  have := smul_left_injective ℂ h1 this
  exact_mod_cast this

theorem order_eq_one_of_uniformiser {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {ϖ : (Fv v)ˣ}
    (h : Unif ϖ) : WeilDeligneTheory.E.F.od ϖ = 1 := WeilDeligneTheory.E.F.ord_eq_iff_valued_eq.2 h

theorem residueCard_point_eq (K : Fld) [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    ((WeilDeligneTheory.ptV K w).q : ℂ) = (SymplecticTransfer.qv w : ℂ) := by
  have h : (WeilDeligneTheory.ptV K w).P.under (𝓞 K) = w.asIdeal := (WeilDeligneTheory.ptV K w).ov
  simp only [WeilDeligneTheory.Pt.q, GaloisComparison.qq, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  norm_cast
  exact congrArg (fun I : Ideal (𝓞 K) => Nat.card (𝓞 K ⧸ I)) h

theorem nu_unif (K : Fld) [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {ϖ : (Fv w)ˣ} (h : Unif ϖ) (z : ℂ) :
    (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) z ϖ : ℂ) = (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
  have e := WeilDeligneTheory.E.coe_normQuasicharacter (x := WeilDeligneTheory.ptV K w) z ϖ
  refine e.trans ?_
  have : WeilDeligneTheory.E.F.od (v := w) ϖ = 1 := order_eq_one_of_uniformiser h
  erw [this, residueCard_point_eq]
  simp

theorem sat_sum (hG : BaseChangeAndInduction.Glob) (K : Fld) [NumberField K] {a : ℕ} (ha : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a))
    (w : HeightOneSpectrum (𝓞 K)) (hs : (π.loc w).Sph) (z : Fin a → ℂ)
    (hz : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV K w) (π.loc w)) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i))))
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) :
    ∑ i, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i) ϖ : ℂ) = (AutomorphicTensorProduct.sat (π.loc w)).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -⟩ := hG K a π w ha
  obtain ⟨-, Z, hsat, hsupp⟩ := hsph hs
  have e1 : (Z.map (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w))).map BaseChangeAndInduction.ch =
      ((Finset.univ.val.map z).map (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w))).map BaseChangeAndInduction.ch := by
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
    exact hsupp.symm.trans hz
  have e2 := Multiset.map_injective characterClass_injective e1
  have e3 := congrArg (fun m : Multiset (BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K w)) => (m.map fun χ => (χ ϖ : ℂ)).sum) e2
  simp only [Multiset.map_map, Function.comp_def] at e3
  rw [hsat, ← Finset.sum_map_val, ← e3]
  congr 1
  exact Multiset.map_congr rfl fun x _ => nu_unif K w hϖ x

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section

theorem trace_hp {l a : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (M : Matrix (Fin a) (Fin a) (Ql l)) (c : ℂ)
    (s : Multiset ℂ) (hs : s.card = a) (ha : 0 < a)
    (h : M.charpoly.map ι.toRingHom = (s.map fun α => X - C (c * α)).prod) : ι M.trace = c * s.sum := by
  have e := Polynomial.multiset_prod_X_sub_C_coeff_card_pred (s.map fun α => c * α) (by simpa [hs] using ha)
  rw [Multiset.map_map] at e
  simp only [Function.comp_def, Multiset.card_map, hs] at e
  rw [← h, Polynomial.coeff_map] at e
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, map_neg, Fintype.card_fin]
  change -(ι.toRingHom _) = _
  rw [e, neg_neg, Multiset.sum_map_mul_left, Multiset.map_id']

theorem place_eq_of_over {K : Fld} [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {P : Ideal Zb} (h : Ov w P)
    (hP : P.IsMaximal) : (PolarisedDeformation.pt K P hP).v = w := HeightOneSpectrum.ext h.2

theorem residueCard_eq_absNorm₁₀ {K : Fld} [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {P : Ideal Zb} (h : Ov w P) :
    GaloisComparison.qq K P = Ideal.absNorm w.asIdeal := by
  simp only [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply, h.2]

theorem half_cpow {a : ℕ} (ha : Odd a) (N : ℕ) :
    (N : ℂ) ^ (((a : ℂ) - 1) / 2) = (N : ℂ) ^ (PolarisedDeformation.hf a) := by
  obtain ⟨k, rfl⟩ := ha
  have : (((2 * k + 1 : ℕ) : ℂ) - 1) / 2 = ((k : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_natCast]
  simp [PolarisedDeformation.hf, Nat.add_sub_cancel, Nat.mul_div_cancel_left k two_pos]

theorem principalCongruenceSubgroup_le_maximalCompact {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {a : ℕ} :
    PrincipalCongruenceSubgroup₅ w a 1 ≤ Kx w a := (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem sph_field (hF : TameTaylorWilesSystems.T.FinIdx) (hS : TameTaylorWilesSystems.T.SphericalHeckeEigenvalueSupport) (hG : BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] (ha : Odd a) (ha1 : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a))
    (w : Pl K) (P : Ideal Zb) (hw : Ov w P) (R : Rep a (Ol l))
    (hFr : PolarisedDeformation.Sph π P → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (PolarisedDeformation.hp π (PolarisedDeformation.hf a) P hw.1))
    {M : Type} [AddCommGroup M] [Module (Ql l) M] (τ : Representation (Ql l) (Gv w a) M)
    (W : Submodule (Ql l) M)
    (hW : W ≤ Submodule.span (Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y}) :
    W ⊓ Iso τ (Kx w a) 1 ≠ ⊥ → Unram K P R ∧ ∀ ϖ φ, Unif ϖ → IsFrob K P φ →
      ∀ f ∈ W ⊓ Iso τ (Kx w a) 1, hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f =
        (gen R φ⁻¹).val.trace • f := by
  intro hne
  have hgood := (hG K a π w ha1).1
  have h1 : (fun g : Gv w a => ι ((1 : Gv w a → Ql l) g)) = 1 := by funext; simp
  have LV : ∀ f ∈ W ⊓ Iso τ (Kx w a) 1, ∃ (n : ℕ) (φ : Fin n → ((π.loc w).Y →ₛₗ[ι.symm.toRingHom] M))
      (y : Fin n → (π.loc w).Y), (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i ((π.loc w).π h y) = τ h (φ i y)) ∧
      (∀ i, y i ∈ Iso (π.loc w).π (Kx w a) 1) ∧ f = ∑ i, φ i (y i) := fun f hf => by
    obtain ⟨n, φ, y, a1, a2, a3⟩ := loc_vec ι (π.loc w) hgood τ (Kx w a) le_rfl principalCongruenceSubgroup_le_maximalCompact 1 rfl
      (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) W hW (Submodule.mem_inf.1 hf).1
      (Submodule.mem_inf.1 hf).2
    exact ⟨n, φ, y, a1, fun i => h1 ▸ a2 i, a3⟩
  obtain ⟨f0, hf0, hf00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, φ0, y0, -, hy0, hs0⟩ := LV f0 hf0
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hf00 (by rw [hs0]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  have hIso : Iso (π.loc w).π (Kx w a) 1 ≠ ⊥ := fun e => hi0 (by
    have := hy0 i0; rw [e] at this; exact (Submodule.mem_bot _).1 this)
  have hsph : (π.loc w).Sph := ⟨y0 i0, hi0, fun k hk => by
    have := mem_Iso.1 (hy0 i0) k (integralGL_le_Kx hk); simpa using this⟩
  have hsphP : PolarisedDeformation.Sph π P := ⟨hw.1, by rw [place_eq_of_over hw]; exact hsph⟩
  obtain ⟨hU, hch⟩ := hFr hsphP
  refine ⟨hU, fun ϖ φ hϖ hφ f hf => ?_⟩
  obtain ⟨z, hz, hk⟩ := hS (WeilDeligneTheory.ptV K w) a (π.loc w) ϖ hgood hϖ ha1 hIso
  set c : ℂ := (Ideal.absNorm w.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) * ∑ i, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i) ϖ : ℂ)
  obtain ⟨n, φ', y, hφ', hy, hs⟩ := LV f hf
  have step : hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = ι.symm c • f := by
    rw [hs, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    haveI := (hF K w a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a 1))).1
    have hk' : hkR (π.loc w).π (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) (y i) = c • y i := hk (y i) (hy i)
    rw [← map_doubleCoset_hecke ι (π.loc w).π τ (φ' i) (hφ' i).2 _ _ 1 1 (fun _ => by simp), hk', map_smulₛₗ]
    rfl
  rw [step]
  congr 1
  apply ι.injective
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph2, -⟩ := hG K a π w ha1
  obtain ⟨⟨α, -, hα⟩, -⟩ := hsph2 hsph
  have hc := hch φ hφ
  simp only [PolarisedDeformation.hp] at hc
  rw [place_eq_of_over hw] at hc
  rw [trace_hp ι _ _ _ (by rw [hα]; simp) ha1 hc, RingEquiv.apply_symm_apply, residueCard_eq_absNorm₁₀ hw,
    ← sat_sum hG K ha1 π w hsph z hz hϖ]
  simp only [c, half_cpow ha]

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {k : Type} [Field k] [CharZero k] {M : Type} [AddCommGroup M] [Module k M]

theorem map_blockCharacter₂ (ι : k ≃+* ℂ) {s : ℕ} (b : Fin a → ℕ) (χ : Fin s → Fv w → k) (g : Gv w a) :
    ι (chB w b χ g) = chB w b (fun j y => ι (χ j y)) g := by simp [chB, map_prod]

theorem tame_map (ι : k ≃+* ℂ) {χ : Fv w → k} (h : IsTameChar w χ) : IsTameChar w (fun y => ι (χ y)) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩

theorem par_vec (hF : TameTaylorWilesSystems.T.FinIdx) (ι : k ≃+* ℂ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) w)) (hρ : ρ.Good)
    (τ : Representation k (Gv w a) M) (W : Submodule k M)
    (hW : W ≤ Submodule.span k {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (b : Fin a → ℕ) {s : ℕ} (χ : Fin s → Fv w → k) (hχ : ∀ j, IsTameChar w (χ j)) {f : M}
    (hf : f ∈ W ⊓ Iso τ (Par w b) (chB w b χ)) :
    ∃ (n : ℕ) (φ : Fin n → (ρ.Y →ₛₗ[ι.symm.toRingHom] M)) (y : Fin n → ρ.Y),
      (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i (ρ.π h y) = τ h (φ i y)) ∧
      (∀ i, y i ∈ Iso ρ.π (Par w b) (chB w b fun j y => ι (χ j y))) ∧ f = ∑ i, φ i (y i) := by
  obtain ⟨c1, cm, -⟩ := (hF K w a b b 1).2.2 k s χ hχ
  have kp := principalCongruence_le_parahoric_and_char_eq_one hF b χ hχ
  obtain ⟨n, φ, y, a1, a2, a3⟩ := loc_vec ι ρ hρ τ (Par w b) (parahoric_le_maximalCompact_of_finiteIndex hF b) kp.1 (chB w b χ) c1 cm kp.2 W hW
    (Submodule.mem_inf.1 hf).1 (Submodule.mem_inf.1 hf).2
  refine ⟨n, φ, y, a1, fun i => ?_, a3⟩
  have e : (fun g => ι (chB w b χ g)) = chB w b fun j y => ι (χ j y) := funext (map_blockCharacter₂ ι b χ)
  exact e ▸ a2 i

theorem par_ne (hF : TameTaylorWilesSystems.T.FinIdx) (ι : k ≃+* ℂ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) w)) (hρ : ρ.Good)
    (τ : Representation k (Gv w a) M) (W : Submodule k M)
    (hW : W ≤ Submodule.span k {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (b : Fin a → ℕ) {s : ℕ} (χ : Fin s → Fv w → k) (hχ : ∀ j, IsTameChar w (χ j))
    (hne : W ⊓ Iso τ (Par w b) (chB w b χ) ≠ ⊥) :
    Iso ρ.π (Par w b) (chB w b fun j y => ι (χ j y)) ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, φ, y, -, hy, hs⟩ := par_vec hF ι ρ hρ τ W hW b χ hχ hf
  intro e
  apply hf0
  rw [hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hy i; rw [e] at this; rw [(Submodule.mem_bot _).1 this]; exact map_zero _

theorem eig_vec (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (ι : k ≃+* ℂ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) w))
    (hρ : ρ.Good) (τ : Representation k (Gv w a) M) (W : Submodule k M)
    (hW : W ≤ Submodule.span k {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (χ : Fin a → Fv w → k) (hχ : ∀ j, IsTameChar w (χ j)) (ϖ : (Fv w)ˣ) (hϖ : Unif ϖ) (u : ℕ → k)
    {f : M} (hf : f ∈ W ⊓ Iso τ (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ)) (hf0 : f ≠ 0)
    (hu : ∀ j ≤ a, hkR τ (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) :
    ∃ y ∈ Iso ρ.π (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun j y => ι (χ j y)), y ≠ 0 ∧
      ∀ j ≤ a, hkR ρ.π (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun j y => ι (χ j y))
        (diagonalPowerOnSet ϖ (firstS a j)) y = ι (u j) • y := by
  set ψc := chB w (fun i : Fin a => i.val) fun j y => ι (χ j y)
  have hχc : ∀ j, IsTameChar w (fun y => ι (χ j y)) := fun j => tame_map ι (hχ j)
  obtain ⟨n, φ, y, hφ, hy, hs⟩ := par_vec hF ι ρ hρ τ W hW (fun i => i.val) χ hχ hf
  set E := Iso ρ.π (IwahoriSubgroup₃ w a) ψc
  have hadm := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π hρ.1 hρ.2
  obtain ⟨W0, hW0, hW0'⟩ := hadm.2 (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1) isOpen_principalCongruenceGL_one
  have kp := principalCongruence_le_parahoric_and_char_eq_one hF (fun i : Fin a => i.val) (fun j y => ι (χ j y)) hχc
  have hEW : E ≤ W0 := fun z hz => hW0' z fun j hj => by
    have h1 : ρ.π j z = ψc j • z := mem_Iso.1 hz j (kp.1 (principalCongruenceGL_one_le hj))
    have h2 : ψc j = 1 := kp.2 j (principalCongruenceGL_one_le hj)
    rw [h1, h2, one_smul]
  haveI : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le hEW
  let nS : ℕ → Fin a → ℤ := fun j i => if i ∈ firstS a j then 1 else 0
  have hanti : ∀ j, Antitone (nS j) := fun j i i' hii' => by
    simp only [nS, firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2 <;> first | omega | (exfalso; exact h2 (lt_of_le_of_lt hii' h1)) | simp
  have hU' := fun j j' => hU K w a ℂ ρ.Y ρ.π (fun j y => ι (χ j y)) ϖ (nS j) (nS j') hχc hϖ (hanti j) (hanti j')
  have hmap : ∀ j : ℕ, ∀ m ∈ E, hkR ρ.π (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) ψc (diagonalPowerOnSet ϖ (firstS a j)) m ∈ E :=
    fun j m hm => (hU' j j m hm).1
  let T : Fin (a + 1) → Module.End ℂ E := fun j =>
    (hkR ρ.π (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) ψc (diagonalPowerOnSet ϖ (firstS a j))).restrict (hmap j)
  have hTc : ∀ j j', Commute (T j) (T j') := fun j j' => by
    ext m
    simp only [T, Module.End.mul_apply, LinearMap.restrict_apply]
    have e1 := (hU' j j' m m.2).2
    have e2 := (hU' j' j m m.2).2
    simp only [diagonalPowerOnSet] at *
    rw [e1, e2, add_comm]
  let Tt : Fin (a + 1) → Module.End ℂ (Fin n → E) := fun j => LinearMap.pi fun i => (T j).comp (LinearMap.proj i)
  have hTtc : ∀ j j', Commute (Tt j) (Tt j') := fun j j' => by
    ext x i
    simp only [Tt, Module.End.mul_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← Module.End.mul_apply, (hTc j j').eq, Module.End.mul_apply]
  let Φ : (Fin n → E) →ₛₗ[ι.symm.toRingHom] M :=
    { toFun := fun x => ∑ i, φ i ((x i : E) : ρ.Y)
      map_add' := fun x x' => by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, Submodule.coe_smul, map_smulₛₗ, Finset.smul_sum] }
  have hΦ : ∀ j x, Φ (Tt j x) = hkR τ (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a j)) (Φ x) := by
    intro j x
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Tt, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, T, LinearMap.restrict_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    haveI := (hF K w a (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS a j))).1
    exact map_doubleCoset_hecke ι ρ.π τ (φ i) (hφ i).2 _ _ ψc _ (fun g => by simp [ψc, ← map_blockCharacter₂]) _ _
  let x₀ : Fin n → E := fun i => ⟨y i, hy i⟩
  have hx₀ : Φ x₀ = f := hs.symm
  obtain ⟨x, hx0, hx⟩ := joint_eig ι Tt hTtc _ Φ hΦ x₀ (by rw [hx₀]; exact hf0) (fun j => u j)
    (fun j => by rw [hx₀]; exact hu j (Nat.lt_succ_iff.1 j.2))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  refine ⟨(x i : ρ.Y), (x i).2, fun h => hi (Subtype.ext h), fun j hj => ?_⟩
  have := congrFun (hx ⟨j, Nat.lt_succ_iff.2 hj⟩) i
  simp only [Tt, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, T, Pi.smul_apply] at this
  exact congrArg Subtype.val this

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section

theorem isRep_mono {l a : ℕ} [Fact l.Prime] {H H' : Subgroup G} {R : Rep a (Ol l)} (h : IsRep H R) (hH : H' ≤ H) :
    IsRep H' R := ⟨fun x hx y hy => h.1 x (hH hx) y (hH hy), h.2.mono fun _ hx => hH hx⟩

theorem rc_eq {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {g : G}
    (hg : rc (PolarisedDeformation.pt K P hP).v P g ≠ 0) : ∃ hW : g ∈ (PolarisedDeformation.pt K P hP).W,
      rc (PolarisedDeformation.pt K P hP).v P g = ((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hW⟩ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K) := by
  have hov : Ov (PolarisedDeformation.pt K P hP).v P := ⟨hP, (PolarisedDeformation.pt K P hP).ov⟩
  unfold rc at hg ⊢
  rw [dif_pos hov] at hg ⊢
  unfold WeilDeligneTheory.subgroupExtendByZero₃ at hg ⊢
  change (if h : g ∈ (PolarisedDeformation.pt K P hP).W then
      ((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, h⟩ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K) else 0) ≠ 0 at hg
  change ∃ hW : g ∈ (PolarisedDeformation.pt K P hP).W, (if h : g ∈ (PolarisedDeformation.pt K P hP).W then
      ((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, h⟩ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K) else 0) = _
  by_cases hW : g ∈ (PolarisedDeformation.pt K P hP).W
  · exact ⟨hW, by rw [dif_pos hW]⟩
  · rw [dif_neg hW] at hg; exact absurd rfl hg

theorem rc_unit {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {g : G}
    (t : (PolarisedDeformation.pt K P hP).Kˣ) (ht : rc (PolarisedDeformation.pt K P hP).v P g = (t : (PolarisedDeformation.pt K P hP).K)) :
    ∃ hW : g ∈ (PolarisedDeformation.pt K P hP).W, WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hW⟩ = t := by
  have hne : rc (PolarisedDeformation.pt K P hP).v P g ≠ 0 := by rw [ht]; exact Units.ne_zero t
  obtain ⟨hW, h⟩ := rc_eq hP hne
  exact ⟨hW, Units.ext (h.symm.trans ht)⟩

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section

theorem q_abs (x : WeilDeligneTheory.Pt) : (x.q : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) := by
  have h : x.P.under (𝓞 x.k) = x.v.asIdeal := x.ov
  simp only [WeilDeligneTheory.Pt.q, GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact_mod_cast congrArg (fun I : Ideal (𝓞 x.k) => Nat.card (𝓞 x.k ⧸ I)) h

theorem nu_pi (x : WeilDeligneTheory.Pt) {ϖ : x.Kˣ} (h : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ)) (s : ℂ) :
    (BaseChangeAndInduction.nu x s ϖ : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-s) := by
  have e := WeilDeligneTheory.E.coe_normQuasicharacter (x := x) s ϖ
  refine e.trans ?_
  have : WeilDeligneTheory.E.F.od (v := x.v) ϖ = 1 := WeilDeligneTheory.E.F.ord_eq_iff_valued_eq.2 h
  erw [this, q_abs]
  simp

theorem ps_field (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces)
    (hGW : TameTaylorWilesSystems.T.GaloisWeilCompatibility) (hG : BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K]
    (ha1 : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (hRg : PolarisedDeformation.Rg π) (hwt : π.Wt 0) (R : Rep a (Ol l))
    (hatt : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf a) R) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    (w : Pl K) (P : Ideal Zb) (hw : Ov w P) (hl : (l : Zb) ∉ P) (jumpPattern_of_ne : PolarisedDeformation.HasOtherSupercuspidalPlace l π P)
    {M : Type} [AddCommGroup M] [Module (Ql l) M] (τ : Representation (Ql l) (Gv w a) M)
    (W : Submodule (Ql l) M)
    (hW : W ≤ Submodule.span (Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (ϖ : (Fv w)ˣ) (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → Ql l) (u : ℕ → Ql l)
    (hϖ : Unif ϖ) (hmono : Monotone b) (hχ : ∀ j, IsTameChar w (χ j))
    (hdist : ∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y)
    (hpar : W ⊓ Iso τ (Par w b) (chB w b χ) ≠ ⊥) (f : M)
    (hf : f ∈ W ⊓ Iso τ (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)) (hf0 : f ≠ 0)
    (hu : ∀ j ≤ a, u j ≠ 0 ∧ hkR τ (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) :
    PSg w P R ϖ (fun i => χ ⟨b i, hb i⟩)
      fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i := by
  have hP := hw.1
  obtain rfl : (PolarisedDeformation.pt K P hP).v = w := place_eq_of_over hw hP
  set x := PolarisedDeformation.pt K P hP
  obtain ⟨hgood, hgen, hgp, -⟩ := hG K a π x.v ha1
  obtain ⟨y, hy, hy0, hyu⟩ := eig_vec hF hU ι (π.loc x.v) hgood τ W hW (fun i => χ ⟨b i, hb i⟩)
    (fun i => hχ _) ϖ hϖ u hf hf0 (fun j hj => (hu j hj).2)
  obtain ⟨ξ, hξc, hξs, hξu, hξϖ⟩ := hJ x a (π.loc x.v) (fun i t => ι (χ ⟨b i, hb i⟩ t)) ϖ (fun j => ι (u j))
    hgood (fun i => tame_map ι (hχ _)) hϖ y hy hy0
    (fun j hj => ⟨fun e => (hu j hj).1 (ι.injective (e.trans (map_zero ι).symm)), hyu j hj⟩)
  have hunl := hPs x a (π.loc x.v) (AutomorphicTensorProduct.ψv x.v) b hb (fun j t => ι (χ j t)) ξ hgp hgood hgen hmono
    (fun j => tame_map ι (hχ j)) (fun i j hij => by
      obtain ⟨t, ht, hne⟩ := hdist i j hij; exact ⟨t, ht, fun e => hne (ι.injective e)⟩)
    (par_ne hF ι (π.loc x.v) hgood τ W hW b χ hχ hpar) hξc hξs
  obtain ⟨hfin, htr⟩ := hGW l a K ι π R P hP ξ hRg hwt hatt hss jumpPattern_of_ne hl hξc hξs hunl
  let ξ' : Fin a → (Fv x.v)ˣ →* (Ql l)ˣ := fun i =>
    (Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2))
  have hξ'v : ∀ i t, ((ξ' i t : (Ql l)ˣ) : Ql l) =
      ι.symm ((ξ i t : ℂ) * (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ)) := fun i t => by simp [ξ']
  have hps := hL l a K x.v P R ϖ ξ' (fun i => χ ⟨b i, hb i⟩) hw (isRep_mono hatt.1 inf_le_right) hϖ
    (fun i => hχ _) (fun i t ht => by
      have h1 : (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ) = 1 := by
        rw [show BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      erw [hξ'v, hξu i t ht, h1, mul_one, RingEquiv.symm_apply_apply])
    hfin (fun g hg t ht => by
      obtain ⟨hW', ht'⟩ := rc_unit hP t ht
      subst ht'
      have h := htr ⟨g, hW'⟩
      apply ι.injective
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [hξ'v, RingEquiv.apply_symm_apply]
      simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
      simp [MonoidHom.mul_apply]
      rfl)
  convert hps using 1
  funext i
  erw [hξ'v, nu_pi x hϖ]
  have h := hξϖ i
  have e : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-((1 - (a : ℂ)) / 2)) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) := by congr 1; ring
  rw [e, h]
  simp [map_div₀]
  rfl

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section

theorem cuspidal_twist {x : WeilDeligneTheory.Pt} {χ : BaseChangeAndInduction.Chr x} (k : Continuous χ) {c : LocalHarmonicAnalysis.LinkedSegments.Cl x} (h : LocalHarmonicAnalysis.LinkedSegments.Cu c) :
    LocalHarmonicAnalysis.LinkedSegments.Cu (BaseChangeAndInduction.tw χ c) := by
  obtain ⟨n, σ, s, e⟩ := h
  have e' : LocalHarmonicAnalysis.LinkedSegments.cl σ = LocalHarmonicAnalysis.LinkedSegments.cl (Quotient.out c).2 := e.trans (LocalHarmonicAnalysis.LinkedSegments.cl_out c).symm
  obtain ⟨f, hf⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e'
  have g' := LocalHarmonicAnalysis.LinkedSegments.good_cl e' s.2.1
  have hm : 0 < (Quotient.out c).1 := by
    have h1 := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card s.2.1
    have h2 := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g'
    rw [e'] at h1
    simp only [Fintype.card_fin] at h1 h2
    rw [← h2, h1]; exact s.1
  have sc' : AutomorphicRepresentationsGL.SC (Quotient.out c).2 := ⟨hm, g', AutomorphicRepresentationsGL.ZelevinskyClassification.sc_iso hf (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_reidx f s.2.2)⟩
  exact ⟨_, _, AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist sc' k, rfl⟩

theorem supercuspidal_of_unramifiedTwist₂ {K : Fld} [NumberField K] {n : ℕ} {π π' : AutomorphicRepresentationsGL.Cusp K (Fin n)} {P : Ideal Zb}
    (hu : PolarisedDeformation.IsUnramifiedTwistAt π π' P) (hs : PolarisedDeformation.IsSupercuspidalAt₂ π' P) : PolarisedDeformation.IsSupercuspidalAt₂ π P := by
  obtain ⟨hP, z, e⟩ := hu
  obtain ⟨hP', c⟩ := hs
  exact ⟨hP, e ▸ cuspidal_twist (WeilDeligneTheory.E.continuous_normQuasicharacter z) c⟩

theorem regular_of_hasPrescribedLocalTypes {K : Fld} [NumberField K] {a : ℕ} {T : Finset (Ideal Zb)} {π' π : AutomorphicRepresentationsGL.Cusp K (Fin a)}
    (h : HasPrescribedLocalTypes T 0 π' π) (ha : Odd a) (ha1 : 1 < a) (hFd : PolarisedDeformation.Fd K) : PolarisedDeformation.Rg π :=
  ⟨ha, ha1, hFd, h.conjSelfDual₂, ⟨0, h.wt⟩, fun P hP => by
    by_cases hs : PolarisedDeformation.Spl K P
    · exact Or.inl hs
    · exact Or.inr (h.inert P hP hs)⟩

theorem act_one {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {m d : ℕ} {l : ℕ} [Fact l.Prime]
    (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (hξ : ξ = 1) (w : Pl L) (h : Gv w a) :
    D.act (m := m) ξ w h = D.tr w (Ql l) (Fin m × Fin d) h := by
  subst hξ
  ext f x i
  simp [Fac.act, Fac.tr, sh, Matrix.one_kronecker_one]

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ : Finset (Ideal Zb)} (𝒢 : DefiniteUnitaryGroupDatum l a K T₀)
  {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)) (E : Cf l) (Q : Finset (Pl K))
  (η : ∀ w : Pl K, Gv w a → OE E)

def cQ (g : 𝒢.Γ) : Ql l := ∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)

theorem cQ_mem_OE (g : 𝒢.Γ) : cQ 𝒢 E Q η g ∈ OE E := prod_mem fun w _ => (η w _).2

variable {ξ} in
theorem tau_mem (hξ : ξ = 1) (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (g : 𝒢.Γ) (i j : Fin 𝒢.n × Fin d) :
    cQ 𝒢 E Q η g * 𝒢.τ ξ g i j ∈ OE E := by
  refine mul_mem (cQ_mem_OE 𝒢 E Q η g) ?_
  subst hξ
  simp only [DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply, MonoidHom.one_apply, Matrix.one_apply]
  split_ifs
  · simpa using hρE g i.1 j.1
  · simpa using zero_mem (OE E)

variable {ξ} in
def integralCoefficientMatrix (hξ : ξ = 1) (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (g : 𝒢.Γ) :
    Matrix (Fin 𝒢.n × Fin d) (Fin 𝒢.n × Fin d) (OE E) :=
  fun i j => ⟨_, tau_mem 𝒢 E Q η hξ hρE g i j⟩

variable {ξ} in
theorem integralCoefficientMatrix_map (hξ : ξ = 1) (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (g : 𝒢.Γ) :
    (integralCoefficientMatrix 𝒢 E Q η hξ hρE g).map (↑) = cQ 𝒢 E Q η g • 𝒢.τ ξ g := by
  ext i j; rfl

theorem tau_mul {g h : 𝒢.Γ} (hg : g ∈ 𝒢.U) (hh : h ∈ 𝒢.U) : 𝒢.τ ξ (g * h) = 𝒢.τ ξ g * 𝒢.τ ξ h := by
  simp only [DefiniteUnitaryGroupDatum.τ, map_mul]
  rw [𝒢.rep.2 g hg h hh]
  exact Matrix.mul_kronecker_mul (𝒢.ρ g) (𝒢.ρ h) (ξ g) (ξ h)

theorem tau_one : 𝒢.τ ξ 1 = 1 := by
  simp only [DefiniteUnitaryGroupDatum.τ, map_one, 𝒢.rep.1]
  exact Matrix.one_kronecker_one

variable {ξ} in
theorem matrix_map_coe_integers_inj (hξ : ξ = 1) (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) {A B : Matrix (Fin 𝒢.n × Fin d) (Fin 𝒢.n × Fin d) (OE E)}
    (h : A.map (↑) = B.map ((↑) : OE E → Ql l)) : A = B :=
  Matrix.map_injective Subtype.val_injective h

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
open S1

theorem autOf (hGAL : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (hF : TameTaylorWilesSystems.T.FinIdx) (hS : TameTaylorWilesSystems.T.SphericalHeckeEigenvalueSupport) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac)
    (hPs : TameTaylorWilesSystems.T.Psi) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGW : TameTaylorWilesSystems.T.GaloisWeilCompatibility) (hG : BaseChangeAndInduction.Glob) : TameTaylorWilesSystems.T.AutOf := by
  intro l a _ K _ ι T₀ T π' 𝒢 𝒟 Q J E ha ha1 hFd hunit hT0 hfar hT hTmax hE hρE hsmall hQ
  obtain ⟨-, hξ⟩ := 𝒟.zero rfl
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q := hT
  have hG0 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) T₀ w := fun w hw => goodPlace_base_of_goodPlace hHT hw
  let D' := restrictedFactorDatum 𝒢.D (levelAtPlaces_le 𝒢.D Q J) hG0 (localInclusion_mem_levelAtPlaces 𝒢.D J hHT hQ)
  refine ⟨D', rfl, rfl, fun η hη => ?_⟩
  obtain ⟨P₁, h₁, P₂, h₂, hfar12⟩ := hfar
  have hsc : ∀ x, ∀ P ∈ T₀, PolarisedDeformation.IsSupercuspidalAt₂ (𝒟.π x) P := fun x P hP =>
    supercuspidal_of_unramifiedTwist₂ ((𝒟.mem x).ut P (hT0 P hP).1 (not_out hP)) (hT0 P hP).2.2.2
  have jumpPattern_of_ne : ∀ x (P : Ideal Zb), P.IsMaximal → PolarisedDeformation.HasOtherSupercuspidalPlace l (𝒟.π x) P := fun x P hP => by
    rcases far_of hP hfar12 with h | h
    · exact ⟨P₁, (hT0 P₁ h₁).2.1, hsc x P₁ h₁, (hT0 P₁ h₁).2.2.1, h⟩
    · exact ⟨P₂, (hT0 P₂ h₂).2.1, hsc x P₂ h₂, (hT0 P₂ h₂).2.2.1, h⟩
  have hrg : ∀ x, PolarisedDeformation.Rg (𝒟.π x) := fun x => regular_of_hasPrescribedLocalTypes (𝒟.mem x) ha ha1 hFd
  have hgal : ∀ x, ∃ R : Rep a (Ol l), PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π x) ι (PolarisedDeformation.hf a) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧
      PolarisedDeformation.Cmp (𝒟.π x) ι R := fun x =>
    hGAL l a K ι (𝒟.π x) P₁ (hrg x) (Or.inl (𝒟.mem x).wt) (hT0 P₁ h₁).2.1 (hsc x P₁ h₁) (hT0 P₁ h₁).2.2.1
  choose r hr using hgal
  have hact : ∀ w h, 𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h :=
    fun w h => act_one 𝒢.D 𝒟.ξ hξ w h
  have hloc : ∀ x (w : Pl K), Gd (PolarisedDeformation.kp K) T₀ w → 𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
        (∀ y, φ y ∈ 𝒟.V x) ∧ (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) _ h (φ y)) ∧
        ∃ y, f = φ y} := fun x w hw => by
    have := 𝒟.loc x w hw
    simpa only [hact] using this
  have hmap : ∀ A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E),
      (A * B).map ((↑) : OE E → Ql l) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := (OE E).subtype)
  have c1 : cQ 𝒢 E Q η 1 = 1 := Finset.prod_eq_one fun w hw => by
    simpa using (hη.1 w hw).2.2.1
  have cmul : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, ∀ h ∈ 𝒢.D.levelAtPlaces Q J,
      cQ 𝒢 E Q η (g * h) = cQ 𝒢 E Q η g * cQ 𝒢 E Q η h := fun g hg h hh => by
    simp only [cQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hgw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hg).2 w hw
    have hhw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hh).2 w hw
    have hm := (hη.1 w hw).2.2.2.1 (𝒢.D.p w h⁻¹) (by rw [map_inv]; exact inv_mem hhw) (𝒢.D.p w g⁻¹)
      (by rw [map_inv]; exact inv_mem hgw)
    rw [mul_inv_rev, map_mul]
    exact hm.trans (mul_comm _ _)
  have cinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, cQ 𝒢 E Q η (g * 𝒢.D.i w h) = cQ 𝒢 E Q η g :=
    fun w hw g h => by
      simp only [cQ]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [mul_inv_rev, map_mul, map_inv, 𝒢.D.po w w' (hG0 w hw) (hQ w' hw') (apart_Q hHT hw hw') h, inv_one,
        one_mul]
  have tinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g :=
    fun w hw g h => by simp only [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w (hG0 w hw) g h, hξ, MonoidHom.one_apply]
  let 𝒜 : Aut D' 𝒢.Δ E (integralCoefficientMatrix 𝒢 E Q η hξ hρE) :=
    { X := 𝒟.X
      V := 𝒟.V
      r := r
      rep := ⟨matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
          rw [integralCoefficientMatrix_map, tau_one, c1, one_smul]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl),
        fun g hg h hh => matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
          rw [hmap, integralCoefficientMatrix_map, integralCoefficientMatrix_map, integralCoefficientMatrix_map, cmul g hg h hh,
            tau_mul 𝒢 𝒟.ξ (levelAtPlaces_le 𝒢.D Q J hg) (levelAtPlaces_le 𝒢.D Q J hh), smul_mul_smul_comm])⟩
      inv := fun w hw g h => matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
        rw [integralCoefficientMatrix_map, integralCoefficientMatrix_map]
        show cQ 𝒢 E Q η (g * 𝒢.D.i w h) • 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = _
        rw [cinv w hw, tinv w hw])
      small := hsmall
      stab := fun x w hw h f hf => by
        have := 𝒟.stab x w (hG0 w hw) h f hf
        rwa [hact] at this
      span := fun Q' b χ hAd => by
        rw [S_eq hHT 𝒢.D D' rfl J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _
          (fun g => integralCoefficientMatrix_map 𝒢 E Q η hξ hρE g) hAd]
        exact 𝒟.span _ _ _ (isAdmissibleOpenLevel_combinedLevel hF hHT hη hAd)
      cont := fun x => (hr x).1.1
      pol := fun x => (hr x).2.2.1
      inert := fun x P hP hout hnot =>
        ((((hr x).2.2.2 P hP (jumpPattern_of_ne x P hP)).1 (hHT P hP hout).2.1).1 ((𝒟.mem x).inert P hP hnot)).1
      sph := fun x w P hw hOv => sph_field hF hS hG ι K ha (by omega) (𝒟.π x) w P hOv (r x)
        (fun hs => (((hr x).2.2.2 P hOv.1 (jumpPattern_of_ne x P hOv.1)).1 (natCast_not_mem_of_goodPlace hHT hw hOv)).1 hs) _ (𝒟.V x)
        (hloc x w (hG0 w hw))
      ps := fun x w P ϖ b hb χ u hw hOv hϖ hmono hχ hdist hpar f hf hf0 hu =>
        ps_field hF hU hJ hPs hL hGW hG ι K (by omega) (𝒟.π x) (hrg x) (𝒟.mem x).wt (r x) (hr x).1
          (hr x).2.1 w P hOv (natCast_not_mem_of_goodPlace hHT hw hOv) (jumpPattern_of_ne x P hOv.1) _ (𝒟.V x) (hloc x w (hG0 w hw)) ϖ b hb χ u
          hϖ hmono hχ hdist hpar f hf hf0 hu }
  exact ⟨integralCoefficientMatrix 𝒢 E Q η hξ hρE, 𝒜, Equiv.refl _, fun g i j => rfl,
    fun x => ⟨rfl, (hr x).1, (hr x).2.1, (hr x).2.2⟩⟩

end TameTaylorWilesSystems
end
