import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open scoped TensorProduct
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section core
variable {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B]
theorem deg_le (b : B) {Q : K[X]} (h0 : Q ≠ 0) (h : aeval ((1 : K) ⊗ₜ[E] b) Q = 0) :
    (minpoly E b).natDegree ≤ Q.natDegree := by
  by_contra hlt
  rw [not_le] at hlt
  have li : LinearIndependent K fun i : Fin (minpoly E b).natDegree => (1 : K) ⊗ₜ[E] (b ^ (i : ℕ)) :=
    Module.Flat.linearIndependent_one_tmul (linearIndependent_pow b)
  rw [aeval_eq_sum_range' hlt, Finset.sum_range] at h
  have e := Fintype.linearIndependent_iff.1 li (fun i => Q.coeff i) (by
    simpa [Algebra.TensorProduct.tmul_pow] using h)
  apply h0
  ext i
  by_cases hi : i < (minpoly E b).natDegree
  · simpa using e ⟨i, hi⟩
  · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem aeval_min (b : B) :
    aeval ((1 : K) ⊗ₜ[E] b) ((minpoly E b).map (algebraMap E K)) = 0 := by
  rw [aeval_map_algebraMap]
  have := aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := E) (A := K) (B := B)) b (minpoly E b)
  rw [minpoly.aeval, map_zero] at this
  exact this

variable {n : ℕ}
theorem charpoly_splitting_eq_map_minpoly (ψ : K ⊗[E] B ≃ₐ[K] Matrix (Fin n) (Fin n) K) (b : B) (hb : IsIntegral E b)
    (hd : (minpoly E b).natDegree = n) :
    (ψ ((1 : K) ⊗ₜ[E] b)).charpoly = (minpoly E b).map (algebraMap E K) := by
  set g := ψ ((1 : K) ⊗ₜ[E] b) with hg
  have m1 : ((minpoly E b).map (algebraMap E K)).Monic := (minpoly.monic hb).map _
  by_contra hne
  have hQ : g.charpoly - (minpoly E b).map (algebraMap E K) ≠ 0 := sub_ne_zero.2 hne
  have hz : aeval ((1 : K) ⊗ₜ[E] b) (g.charpoly - (minpoly E b).map (algebraMap E K)) = 0 := by
    apply ψ.injective
    have e1 := aeval_algHom_apply ψ.toAlgHom ((1 : K) ⊗ₜ[E] b) (g.charpoly - (minpoly E b).map (algebraMap E K))
    have e3 := aeval_algHom_apply ψ.toAlgHom ((1 : K) ⊗ₜ[E] b) ((minpoly E b).map (algebraMap E K))
    rw [aeval_min b, map_zero] at e3
    have e4 : aeval g ((minpoly E b).map (algebraMap E K)) = 0 := e3
    have e5 : aeval g (g.charpoly - (minpoly E b).map (algebraMap E K)) = 0 := by
      rw [map_sub, Matrix.aeval_self_charpoly, e4, sub_zero]
    rw [map_zero]
    exact e1.symm.trans e5
  have h1 := deg_le b hQ hz
  have hdeg : (g.charpoly - (minpoly E b).map (algebraMap E K)).degree < g.charpoly.degree :=
    degree_sub_lt_left (by
      rw [degree_eq_natDegree (Matrix.charpoly_monic g).ne_zero, degree_eq_natDegree m1.ne_zero,
        Matrix.charpoly_natDegree_eq_dim, natDegree_map, hd, Fintype.card_fin])
      (Matrix.charpoly_monic g).ne_zero (by rw [(Matrix.charpoly_monic g).leadingCoeff, m1.leadingCoeff])
  have h2 := natDegree_lt_natDegree hQ hdeg
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
  omega
end core
section main
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
variable {K : Type} [Field K]
def cj (a : Bˣ) : B →ₐ[E] B :=
  { toFun := fun x => (↑a⁻¹ : B) * x * a
    map_one' := by simp
    map_mul' := fun x y => by
      have : (a : B) * (↑a⁻¹ : B) = 1 := a.mul_inv
      calc (↑a⁻¹ : B) * (x * y) * a = (↑a⁻¹ : B) * x * 1 * y * a := by simp [mul_assoc]
        _ = _ := by rw [← this]; simp only [mul_assoc]
    map_zero' := by simp
    map_add' := fun x y => by simp [mul_add, add_mul]
    commutes' := fun e => by
      change (↑a⁻¹ : B) * algebraMap E B e * a = algebraMap E B e
      rw [← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one] }
theorem minpoly_conj (a : Bˣ) (c : B) : minpoly E ((↑a⁻¹ : B) * c * a) = minpoly E c :=
  minpoly.algHom_eq (cj a) (cj a).toRingHom.injective c
theorem descend {L : Type} [Field L] [Algebra E L] (b c : B) (q : L[X])
    (hq : (1 : L) ⊗ₜ[E] c = aeval ((1 : L) ⊗ₜ[E] b) q) : c ∈ Algebra.adjoin E {b} := by
  by_contra hc
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := Subalgebra.toSubmodule (Algebra.adjoin E {b}))
    (x := c) hc inferInstance
  have fz : ∀ i : ℕ, f (b ^ i) = 0 := fun i => by
    have hm : b ^ i ∈ Algebra.adjoin E {b} := pow_mem (Algebra.self_mem_adjoin_singleton E b) i
    have := Submodule.mem_map_of_mem (f := f) (Subalgebra.mem_toSubmodule (Algebra.adjoin E {b}) |>.2 hm)
    rw [f2] at this
    simpa using this
  let T : L ⊗[E] B →ₗ[L] L := (TensorProduct.AlgebraTensorModule.rid E L L).toLinearMap ∘ₗ LinearMap.baseChange L f
  have hT : ∀ x, T ((1 : L) ⊗ₜ[E] x) = algebraMap E L (f x) := fun x => by
    simp [T, LinearMap.baseChange_tmul, Algebra.algebraMap_eq_smul_one]
  have e := congrArg T hq
  rw [hT, aeval_eq_sum_range, map_sum] at e
  apply f1
  apply (algebraMap E L).injective
  rw [e, map_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, Algebra.TensorProduct.tmul_pow, one_pow, hT, fz, map_zero, smul_zero]
end main
theorem cpr : CharpolyOfRepresentation := by
  intro E _ _ B _ _ _ n hn _ hd K _ φ ρ h b hb
  let := φ.toAlgebra
  obtain ⟨ψ, hψ⟩ := BrauerLocalSplitting.iso (K := K) hn hd ρ h
  rw [← hψ]
  exact charpoly_splitting_eq_map_minpoly ψ b (Algebra.IsIntegral.isIntegral b) hb
theorem minpolyStaysIrreducible_holds : MinpolyStaysIrreducible := by
  intro E _ _ B _ _ _ w hw b
  have hi : IsIntegral E b := Algebra.IsIntegral.isIntegral b
  have m := minpoly.monic hi
  have dp := minpoly.natDegree_pos hi
  have md : ((minpoly E b).map (algebraMap E (Fv E w))).natDegree = (minpoly E b).natDegree := natDegree_map _
  have mm := m.map (algebraMap E (Fv E w))
  refine ⟨fun hu => ?_, fun f g e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  have f0 : f ≠ 0 := fun h => mm.ne_zero (by rw [e, h, zero_mul])
  have g0 : g ≠ 0 := fun h => mm.ne_zero (by rw [e, h, mul_zero])
  have hd : f.natDegree + g.natDegree = (minpoly E b).natDegree := by
    rw [← md, e, natDegree_mul f0 g0]
  have z : aeval ((1 : Fv E w) ⊗ₜ[E] b) f * aeval ((1 : Fv E w) ⊗ₜ[E] b) g = 0 := by
    rw [← map_mul, ← e]; exact aeval_min b
  by_cases hf : aeval ((1 : Fv E w) ⊗ₜ[E] b) f = 0
  · have := deg_le b f0 hf
    right
    exact isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree g0]; norm_cast; omega)
  · have hg : aeval ((1 : Fv E w) ⊗ₜ[E] b) g = 0 := by
      have := (hw _ hf).mul_right_eq_zero.1 z
      exact this
    have := deg_le b g0 hg
    left
    exact isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree f0]; norm_cast; omega)
theorem skolemNoetherMinpoly_holds : SkolemNoetherMinpoly := by
  intro E _ _ B _ _ _ n hn _ hd b c hbc hdeg
  let L := AlgebraicClosure E
  obtain ⟨ψ⟩ := DefiniteUnitaryGroup.nonempty_baseChange_algEquiv_matrix (E := E) (B := B) hd L
  have ib : IsIntegral E b := Algebra.IsIntegral.isIntegral b
  have ic : IsIntegral E c := Algebra.IsIntegral.isIntegral c
  obtain ⟨X, X0, hX⟩ := Div.mat_inter hn (ψ ((1 : L) ⊗ₜ[E] c)) (ψ ((1 : L) ⊗ₜ[E] b))
    (by rw [charpoly_splitting_eq_map_minpoly ψ c ic (hbc ▸ hdeg), charpoly_splitting_eq_map_minpoly ψ b ib hdeg, hbc])
  let Φ : B →ₗ[E] B := LinearMap.mulLeft E c - LinearMap.mulRight E b
  have hΦ : ∀ z, Φ.baseChange L z = (1 ⊗ₜ[E] c) * z - z * (1 ⊗ₜ[E] b) := by
    intro z
    induction z with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]; noncomm_ring
    | tmul a d =>
      simp [Φ, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  by_contra hc
  have hk : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra h0
    have e : c * u - u * b = 0 := hu
    rw [sub_eq_zero] at e
    exact hc ⟨Units.mk0 u h0, e.symm⟩
  have hdet : Φ.det ≠ 0 := fun h0 => (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' hk
  have hu : IsUnit (Φ.baseChange L) := by
    rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_baseChange]
    exact (IsUnit.mk0 _ hdet).map _
  have : Φ.baseChange L (ψ.symm X) = 0 := by
    rw [hΦ]
    apply ψ.injective
    rw [map_sub, map_mul, map_mul, ψ.apply_symm_apply, hX, map_zero, sub_self]
  exact X0 (by
    have := (Module.End.isUnit_iff _).1 hu |>.1 (this.trans (map_zero _).symm)
    rw [← ψ.apply_symm_apply X, this, map_zero])
theorem cen : CentraliserEqAdjoin := by
  intro E _ _ B _ _ _ n hn _ hd b c hdeg hcb
  by_cases b0 : b = 0
  · subst b0
    have : n = 1 := by rw [← hdeg, minpoly.zero]; exact natDegree_X
    subst this
    have h1 : Module.finrank E B = 1 := by simpa using hd
    have := Subalgebra.bot_eq_top_of_finrank_eq_one (F := E) (E := B) h1
    exact Algebra.adjoin_mono (Set.empty_subset _) (by
      rw [Algebra.adjoin_empty, this]; exact Algebra.mem_top)
  by_cases c0 : c = 0
  · subst c0; exact zero_mem _
  by_contra hc
  let L := AlgebraicClosure E
  obtain ⟨ψ⟩ := DefiniteUnitaryGroup.nonempty_baseChange_algEquiv_matrix (E := E) (B := B) hd L
  have ib : IsIntegral E b := Algebra.IsIntegral.isIntegral b
  let j : B →* Matrix (Fin n) (Fin n) L :=
    (ψ.toAlgHom.toRingHom.comp (Algebra.TensorProduct.includeRight (R := E) (A := L) (B := B)).toRingHom).toMonoidHom
  let g : GL (Fin n) L := Units.map j (Units.mk0 b b0)
  let a : GL (Fin n) L := Units.map j (Units.mk0 c c0)
  have gv : g.val = ψ ((1 : L) ⊗ₜ[E] b) := rfl
  have av : a.val = ψ ((1 : L) ⊗ₜ[E] c) := rfl
  have sep : g.val.charpoly.Separable := by
    rw [gv, charpoly_splitting_eq_map_minpoly ψ b ib hdeg]
    exact ((minpoly.irreducible ib).separable).map
  have hag : a * g = g * a := by
    simp only [a, g, ← map_mul]
    congr 1
    exact Units.ext hcb
  have ha := (SimpleTraceFormula.EllipticCentraliserCocompact.mem_adj hn sep a).1 hag
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨q, hq⟩ := ha
  have hq' : (1 : L) ⊗ₜ[E] c = aeval ((1 : L) ⊗ₜ[E] b) q := by
    apply ψ.injective
    have := aeval_algHom_apply ψ.toAlgHom ((1 : L) ⊗ₜ[E] b) q
    exact av.symm.trans (hq.symm.trans this)
  exact hc (descend b c q hq')
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem conj_cen {G : Type} [Group G] {r c s t : G} (hs : ∀ y, Commute y s) (ht : ∀ y, Commute y t) :
    (c * s)⁻¹ * (r * t) * (c * s) = c⁻¹ * r * c * t := by
  have h1 : r * t * s = s * (r * t) := (hs _).eq
  have h2 : c * t = t * c := (ht c).eq
  rw [(hs c).eq, _root_.mul_inv_rev]
  calc c⁻¹ * s⁻¹ * (r * t) * (s * c) = c⁻¹ * (s⁻¹ * (r * t * s)) * c := by simp only [mul_assoc]
    _ = c⁻¹ * (r * t) * c := by rw [h1, inv_mul_cancel_left]
    _ = c⁻¹ * r * c * t := by simp only [mul_assoc]; rw [h2]
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
theorem two_comm (A : Arch n (E := E) B) (y : DivisionAlgebraAdelicUnits A) : Commute y (two A) := by
  refine Prod.ext (funext fun i => ?_) (by simp [two])
  refine Units.ext ?_
  exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm.eq
theorem two_zpow_comm (A : Arch n (E := E) B) (k : ℤ) (y : DivisionAlgebraAdelicUnits A) : Commute y (two A ^ k) :=
  (two_comm A y).zpow_right k
theorem component_rational_divisionAlgebra (A : Arch n (E := E) B) (w : Pl E) (c : Bˣ) :
    (prB (B := B) w (rationalUnits A c).2).val = (1 : Fv E w) ⊗ₜ[E] c.val := by
  simp [prB, rationalUnits, DefiniteUnitaryGroup.pr]
end
section
variable {K R : Type} [Field K] [Ring R] [Algebra K R]
def unitConjAlgHom (a : Rˣ) : R →ₐ[K] R :=
  { toFun := fun x => (↑a⁻¹ : R) * x * a
    map_one' := by simp
    map_mul' := fun x y => by
      simp only [mul_assoc, Units.mul_inv_cancel_left]
    map_zero' := by simp
    map_add' := fun x y => by simp [mul_add, add_mul]
    commutes' := fun e => by
      rw [← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one] }
theorem minpoly_units_conj (a : Rˣ) (c : R) : minpoly K ((↑a⁻¹ : R) * c * a) = minpoly K c := by
  have hi : Function.Injective (unitConjAlgHom (K := K) a) := fun x y h => by
    have h' : (↑a⁻¹ : R) * x * a = (↑a⁻¹ : R) * y * a := h
    simpa using h'
  exact minpoly.algHom_eq (unitConjAlgHom a) hi c
end
theorem auxiliaryHypothesis₂ (hs : DivisionIdeleGroupProperties) : ConjugateMinpolyExponentEq := by
  intro n E _ _ _ B _ _ _ A S hn hc hf hd hsp b b' k k' z hz h
  have hm := (hs n E B A S hn hc hf hd hsp).2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨c, m⟩, rfl, -⟩ := (hm z).1 hz
  rw [conj_cen (two_zpow_comm A m) (two_zpow_comm A k)] at h
  have hg : rationalUnits A b' * two A ^ k' ∈ RationalUnitsLattice A := by
    rw [← h]
    exact mul_mem (mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_left ⟨c, rfl⟩)) (Subgroup.mem_sup_left ⟨b, rfl⟩))
      (Subgroup.mem_sup_left ⟨c, rfl⟩)) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  obtain ⟨p, -, hu⟩ := (hm _).1 hg
  have e1 := hu (c⁻¹ * b * c, k) (by simpa using h.symm)
  have e2 := hu (b', k') rfl
  have e3 := e1.trans e2.symm
  have e4 : c⁻¹ * b * c = b' := congrArg Prod.fst e3
  refine ⟨?_, congrArg Prod.snd e3⟩
  rw [← e4]
  simpa using (minpoly_conj (E := E) c b.val).symm
theorem aux_of_divisionIdeleGroupProperties (hs : DivisionIdeleGroupProperties) (_hi : MinpolyStaysIrreducible) : EllipticElementHasDegree := by
  intro n E _ _ _ B _ _ _ A S hn hc hf hd hsp fr w z hz x he
  have hm := (hs n E B A S hn hc hf hd hsp).2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨c, k⟩, rfl, -⟩ := (hm z).1 hz
  refine ⟨c, k, rfl, ?_⟩
  rw [IsEllipticRegularDivision, fr.ram] at he
  have e1 : prB (B := B) w.1 (x⁻¹ * (rationalUnits A c * two A ^ k) * x).2 =
      (prB w.1 x.2)⁻¹ * prB w.1 (rationalUnits A c).2 * prB w.1 x.2 := by
    have : (two A ^ k).2 = 1 := by simp [two]
    simp [Prod.snd_mul, this]
  rw [e1, Units.val_mul, Units.val_mul] at he
  have e2 := minpoly_units_conj (K := Fv E w.1) (prB (B := B) w.1 x.2) (prB (B := B) w.1 (rationalUnits A c).2).val
  rw [e2, component_rational_divisionAlgebra] at he
  have hi : IsIntegral E c.val := Algebra.IsIntegral.isIntegral _
  have h0 : aeval ((1 : Fv E w.1) ⊗ₜ[E] c.val) ((minpoly E c.val).map (algebraMap E (Fv E w.1))) = 0 := aeval_min c.val
  have hint : IsIntegral (Fv E w.1) ((1 : Fv E w.1) ⊗ₜ[E] c.val) := ⟨_, (minpoly.monic hi).map _, by simpa [aeval_def] using h0⟩
  have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ h0) ((minpoly.monic hi).map _).ne_zero
  rw [natDegree_map] at h1
  have h2 := deg_le (K := Fv E w.1) c.val (minpoly.ne_zero hint) (minpoly.aeval _ _)
  omega
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem divisionAlgebraGeometricSide_holds (hs : DivisionIdeleGroupProperties) : DivisionAlgebraGeometricSide := by
  intro n E _ _ _ B _ _ _ A S hn hc hf hd hsp _ _ μ' _ D' hD' fr φ' cφ w₀ hw₀ ι hι b hb hbn T _ _ _ _ ν _ i Λ Ef h
  have hn0 : 0 < n := by omega
  have hδ : ∀ p : ι, rationalUnits A (b p) * two A ^ p.1.2 ∈ RationalUnitsLattice A := fun p =>
    mul_mem (Subgroup.mem_sup_left ⟨b p, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  have key := SimpleTraceFormula.geo (DivisionAlgebraAdelicUnits A) μ' (RationalUnitsLattice A) D' hD' (MonoidHom.id _) continuous_id (fun _ h => h) φ' cφ.measurable
    ι T ν i Λ Ef (fun p => rationalUnits A (b p) * two A ^ p.1.2)
    (fun p => ⟨(h p).1, (h p).2.1, (h p).2.2.1, hδ p, (h p).2.2.2.1, (h p).2.2.2.2.1, (h p).2.2.2.2.2⟩)
    (fun p p' z hz e => by
      obtain ⟨e1, e2⟩ := auxiliaryHypothesis₂ hs n E B A S hn hc hf hd hsp (b p) (b p') p.1.2 p'.1.2 z hz e
      exact Subtype.ext (Prod.ext (by rw [← hb p, ← hb p', e1]) e2))
    (fun γ hγ x hx => by
      obtain ⟨c, k, rfl, hck⟩ := aux_of_divisionIdeleGroupProperties hs minpolyStaysIrreducible_holds n E B A S hn hc hf hd hsp fr w₀ γ hγ x (hw₀ _ hx)
      have hm := hι c k x hck hx
      let p : ι := ⟨_, hm⟩
      obtain ⟨u, hu⟩ := skolemNoetherMinpoly_holds E B n hn0 hc hf c.val (b p).val (hb p).symm hck
      have hu' : c = u⁻¹ * b p * u := by
        rw [mul_assoc, eq_inv_mul_iff_mul_eq]
        exact Units.ext (by simpa using hu)
      refine ⟨p, rationalUnits A u, Subgroup.mem_sup_left ⟨u, rfl⟩, ?_⟩
      show rationalUnits A c * two A ^ k = (rationalUnits A u)⁻¹ * (rationalUnits A (b p) * two A ^ k) * rationalUnits A u
      have e := conj_cen (r := rationalUnits A (b p)) (c := rationalUnits A u) (s := 1) (t := two A ^ k)
        (fun y => Commute.one_right y) (two_zpow_comm A k)
      rw [mul_one] at e
      rw [e]
      congr 1
      rw [← map_inv, ← map_mul, ← map_mul, ← hu'])
  exact key
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
