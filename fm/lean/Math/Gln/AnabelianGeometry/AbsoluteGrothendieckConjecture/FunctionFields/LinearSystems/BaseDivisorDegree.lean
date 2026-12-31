import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem iInf_ord_le_ord {r : ℕ} (V : Place k F) (f : Fin (r + 1) → F) (i : Fin (r + 1)) :
    ⨅ j : Fin (r + 1), ord V (f j) ≤ ord V (f i) :=
  ciInf_le (f := fun j : Fin (r + 1) => ord V (f j)) (Set.finite_range _).bddBelow i

theorem exists_ord_eq_iInf {r : ℕ} (V : Place k F) (f : Fin (r + 1) → F) :
    ∃ i : Fin (r + 1), ord V (f i) = ⨅ j : Fin (r + 1), ord V (f j) :=
  exists_eq_ciInf_of_finite (f := fun j : Fin (r + 1) => ord V (f j))

theorem iInf_ord_eq_of_le_of_exists_eq {r : ℕ} (V : Place k F) (f : Fin (r + 1) → F) {n : ℤ} (h1 : ∀ i, n ≤ ord V (f i))
    (h2 : ∃ i, ord V (f i) = n) : ⨅ j : Fin (r + 1), ord V (f j) = n := by
  obtain ⟨i, hi⟩ := h2
  obtain ⟨j, hj⟩ := exists_ord_eq_iInf V f
  exact le_antisymm (hi ▸ iInf_ord_le_ord V f i) (hj ▸ h1 j)

theorem finite_support_iInf_ord {r : ℕ} (f : Fin (r + 1) → F) :
    (Function.support fun V : Place k F => ⨅ j : Fin (r + 1), ord V (f j)).Finite := by
  refine (Set.finite_iUnion fun i : Fin (r + 1) => ord_finite (k := k) (f i)).subset fun V hV => ?_
  obtain ⟨i, hi⟩ := exists_ord_eq_iInf V f
  exact Set.mem_iUnion.mpr ⟨i, fun h => hV (hi.symm.trans h)⟩

def linearSystemDivisor (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {r : ℕ}
    (f : Fin (r + 1) → F) : Dv k F :=
  -Finsupp.ofSupportFinite (fun V : Place k F => ⨅ j : Fin (r + 1), ord V (f j)) (finite_support_iInf_ord f)

theorem baseDivisor_apply_eq_neg_iInf_ord {r : ℕ} (f : Fin (r + 1) → F) (V : Place k F) :
    linearSystemDivisor k f V = -⨅ j : Fin (r + 1), ord V (f j) := rfl

theorem deg_linearSystemDivisor {r : ℕ} (f : Fin (r + 1) → F) : deg (linearSystemDivisor k f) = sysDeg k f := by
  rw [linearSystemDivisor, deg_neg, deg_eq_finsum]
  rfl

theorem sysDeg_div_eq {r : ℕ} (f : Fin (r + 1) → F) (hf : ∀ i, f i ≠ 0) {c : F} (hc : c ≠ 0) :
    sysDeg k (fun i => f i / c) = sysDeg k f := by
  have h : linearSystemDivisor k (fun i => f i / c) = linearSystemDivisor k f + dv k c := by
    ext V
    rw [Finsupp.add_apply, baseDivisor_apply_eq_neg_iInf_ord, baseDivisor_apply_eq_neg_iInf_ord, principal_divisor_apply_eq_ord,
      iInf_ord_eq_of_le_of_exists_eq V (fun i => f i / c) (n := (⨅ j : Fin (r + 1), ord V (f j)) - ord V c)]
    · ring
    · intro i
      rw [ord_div V (hf i) hc]
      have := iInf_ord_le_ord V f i
      omega
    · obtain ⟨i, hi⟩ := exists_ord_eq_iInf V f
      exact ⟨i, by rw [ord_div V (hf i) hc, hi]⟩
  rw [← deg_linearSystemDivisor, ← deg_linearSystemDivisor, h, deg_add, deg_principal_divisor_eq_zero₂, add_zero]

theorem succ_le_dim_baseDivisor_of_linearIndependent {r : ℕ} (f : Fin (r + 1) → F) (hf : LinearIndependent k f) : r + 1 ≤ dm k (LL (linearSystemDivisor k f)) := by
  have := riemannRochSpace_finiteDimensional (linearSystemDivisor k f)
  have hm : ∀ i, f i ∈ RiemannRochSubspace₄ (linearSystemDivisor k f) := fun i => (mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun V => by
    rw [baseDivisor_apply_eq_neg_iInf_ord, neg_neg]; exact iInf_ord_le_ord V f i)
  have h2 : LinearIndependent k fun i => (⟨f i, hm i⟩ : RiemannRochSubspace₄ (linearSystemDivisor k f)) :=
    LinearIndependent.of_comp (RiemannRochSubspace₄ (linearSystemDivisor k f)).subtype hf
  simpa [dim_eq_finrank_riemannRochSpace] using h2.fintype_card_le_finrank

theorem exists_transcendental_finrank_le_deg_of_two_le_dim {D : Dv k F} (h : 2 ≤ dm k (LL D)) :
    ∃ u : F, Transcendental k u ∧ (Module.finrank k⟮u⟯ F : ℤ) ≤ deg D := by
  obtain ⟨f, hf, hfD⟩ := (dim_riemannRoch_pos_iff D).mp (by omega)
  have h0 : (0 : Dv k F) ≤ D + dv k f := fun V => by
    have := hfD V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, principal_divisor_apply_eq_ord]
    omega
  have h2 : 2 ≤ dm k (LL (D + dv k f)) := by rwa [dim_riemannRoch_add_principal D hf]
  have hne : ¬ RiemannRochSubspace₄ (D + dv k f) ≤ RiemannRochSubspace₄ (0 : Dv k F) := fun hle => by
    have := riemannRochSpace_finiteDimensional (0 : Dv k F)
    have h3 := Submodule.finrank_mono hle
    rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at h3
    omega
  obtain ⟨u, hu, hu0⟩ := SetLike.not_le_iff_exists.mp hne
  have ht : Transcendental k u := fun ha => by
    obtain ⟨c, rfl⟩ := const_of_algebraic ha
    exact hu0 ((mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun V => by simp [ord_const]))
  have hu1 : u ≠ 0 := fun h => hu0 (h ▸ zero_mem _)
  have hu2 := ((mem_riemannRochSpace_iff₆ _ _).mp hu).resolve_left hu1
  refine ⟨u, ht, ?_⟩
  have hB : (0 ⊔ -dv k u) ≤ D + dv k f := sup_le h0 fun V => by
    have := hu2 V
    simp only [Finsupp.coe_neg, Pi.neg_apply, principal_divisor_apply_eq_ord]
    omega
  have h4 := deg_mono hB
  rw [deg_add, deg_principal_divisor_eq_zero₂, add_zero, deg_eq_finsum] at h4
  rw [(poleDivisorDegree_holds₂ u ht).2]
  refine le_of_eq_of_le (finsum_congr fun V => ?_) h4
  rw [Finsupp.sup_apply]
  rfl

theorem exists_adjoin_eq_top_of_deg_add_one_le_dim {D : Dv k F} (h1 : 1 ≤ deg D) (h2 : deg D + 1 ≤ dm k (LL D)) : ∃ u : F, k⟮u⟯ = ⊤ := by
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  have hle : D - Finsupp.single P (deg D - 1) ≤ D := by
    refine sub_le_self _ ?_
    rw [Finsupp.single_nonneg]
    omega
  have h3 := dim_riemannRoch_sub_le_deg_sub hle
  have h4 : deg (D - Finsupp.single P (deg D - 1)) = 1 := by rw [deg_sub, deg_single]; ring
  obtain ⟨u, ht, hu⟩ := exists_transcendental_finrank_le_deg_of_two_le_dim (D := D - Finsupp.single P (deg D - 1)) (by omega)
  have := (poleDivisorDegree_holds₂ u ht).1
  have h5 : 0 < Module.finrank k⟮u⟯ F := Module.finrank_pos
  exact ⟨u, IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)⟩

theorem le_sysDeg_and_rational_of_eq {r : ℕ} (f : Fin (r + 1) → F) (hf : LinearIndependent k f) (hr : 1 ≤ r) :
    (r : ℤ) ≤ sysDeg k f ∧ ((r : ℤ) = sysDeg k f → ∃ u : F, k⟮u⟯ = ⊤) := by
  have h1 := succ_le_dim_baseDivisor_of_linearIndependent f hf
  have h2 : 0 ≤ deg (linearSystemDivisor k f) := by
    by_contra h
    rw [dim_riemannRoch_eq_zero_of_deg_neg (not_le.mp h)] at h1
    omega
  have h3 := dim_riemannRoch_le_deg_add_one (D := linearSystemDivisor k f) (by omega)
  rw [← deg_linearSystemDivisor]
  exact ⟨by omega, fun h => exists_adjoin_eq_top_of_deg_add_one_le_dim (D := linearSystemDivisor k f) (by omega) (by omega)⟩

theorem sysDeg_algebraMap_eq_finrank_mul {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']
    {r : ℕ} (f : Fin (r + 1) → F) :
    sysDeg k (fun i => algebraMap F F' (f i)) = Module.finrank F F' * sysDeg k f := by
  obtain ⟨h1, h2⟩ := fund (k := k) (F := F) F'
  choose π hπ using h1
  choose t ht using fun V : Place k F => exists_isUnif_thm V
  have he : ∀ (V' : Place k F') (V : Place k F) (s : F), V'.1.comap (algebraMap F F') = V.1 → IsUnif V s →
      ord V' (algebraMap F F' (t (π V'))) = ord V' (algebraMap F F' s) := by
    intro V' V s h hs
    have hV : V = π V' := Subtype.ext (h.symm.trans (hπ V'))
    subst hV
    rw [ord_algebraMap_eq_ramification_mul h (ht _) s, ord_unif _ hs, mul_one]
  have h3 := (finsum_pullback_eq_finrank_mul π hπ (fun V' => ord V' (algebraMap F F' (t (π V')))) he _ (finite_support_iInf_ord f)).2
  unfold sysDeg
  rw [mul_neg, ← h3]
  congr 1
  refine finsum_congr fun V' => ?_
  have hpos := (h2 (π V') _ (ht _)).2.1 V' (hπ V')
  refine iInf_ord_eq_of_le_of_exists_eq V' _ (fun i => ?_) ?_
  · rw [ord_algebraMap_eq_ramification_mul (hπ V') (ht _) (f i)]
    exact mul_le_mul_of_nonneg_left (iInf_ord_le_ord _ f i) (by omega)
  · obtain ⟨i, hi⟩ := exists_ord_eq_iInf (π V') f
    exact ⟨i, by rw [ord_algebraMap_eq_ramification_mul (hπ V') (ht _) (f i), hi]⟩

theorem subfield_functionField_of_nonconstant_mem (E : IntermediateField k F) {u : F} (hu : u ∈ E) (ht : Transcendental k u) :
    FiniteDimensional E F ∧ ∃ _ : Algebra (RatFunc k) E, IsScalarTower k (RatFunc k) E ∧
      FiniteDimensional (RatFunc k) E ∧ (algebraMap (RatFunc k) E RatFunc.X : F) = u := by
  have hle : k⟮u⟯ ≤ E := IntermediateField.adjoin_simple_le_iff.mpr hu
  have hfin := (poleDivisorDegree_holds₂ u ht).1
  let φ : RatFunc k →ₐ[k] E :=
    (IntermediateField.inclusion hle).comp (RatFunc.algEquivOfTranscendental u ht).toAlgHom
  letI A1 : Algebra k⟮u⟯ E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k⟮u⟯ E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨Module.Finite.of_restrictScalars_finite k⟮u⟯ E F, φ.toRingHom.toAlgebra, ?_, ?_, ?_⟩
  · letI : Algebra (RatFunc k) E := φ.toRingHom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  · letI : Algebra (RatFunc k) E := φ.toRingHom.toAlgebra
    haveI : FiniteDimensional k⟮u⟯ E := FiniteDimensional.left k⟮u⟯ E F
    exact Module.Finite.of_equiv_equiv (RatFunc.algEquivOfTranscendental u ht).symm.toRingEquiv (RingEquiv.refl E)
      (by
        ext x
        show ((φ ((RatFunc.algEquivOfTranscendental u ht).symm x) : E) : F) = _
        simp [φ]
        rfl)
  · exact RatFunc.algEquivOfTranscendental_X u ht

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
