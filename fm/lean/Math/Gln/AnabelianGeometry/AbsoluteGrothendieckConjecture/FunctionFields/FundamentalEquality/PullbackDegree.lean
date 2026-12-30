import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality.PlaceBelow

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_function_pole_only_at_place (V : Place k F) : ∃ f : F, ord V f < 0 ∧ ∀ W : Place k F, W ≠ V → 0 ≤ ord W f := by
  classical
  obtain ⟨γ, hγ, -⟩ := riemann (k := k) (F := F)
  set N : ℤ := max γ 0 + 1 with hN
  set D : Dv k F := Finsupp.single V N with hD
  have h1 := hγ D
  rw [deg_single] at h1
  have h2 : 1 < Module.finrank k (RiemannRochSubspace₄ D) := by
    rw [← dim_eq_finrank_riemannRochSpace]
    have : (2 : ℤ) ≤ dm k (LL D) := by omega
    omega
  set K1 : Submodule k F := k ∙ (1 : F) with hK1
  have hnle : ¬ RiemannRochSubspace₄ D ≤ K1 := fun hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at this
    omega
  obtain ⟨f, hfL, hfK⟩ := SetLike.not_le_iff_exists.mp hnle
  have hf0 : f ≠ 0 := fun h => hfK (h ▸ K1.zero_mem)
  rcases (mem_riemannRochSpace_iff₆ D f).mp hfL with h | hf
  · exact absurd h hf0
  have hW : ∀ W : Place k F, W ≠ V → 0 ≤ ord W f := fun W hW => by
    have h3 := hf W
    have h4 : D W = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hW)]
    rw [h4, neg_zero] at h3
    exact h3
  refine ⟨f, ?_, hW⟩
  by_contra hV
  push Not at hV
  obtain ⟨c, hc⟩ := const_of_regular (fun W => if h : W = V then (by rw [h]; exact hV) else hW W h)
  exact hfK (by rw [hc, Algebra.algebraMap_eq_smul_one]; exact K1.smul_mem c (Submodule.mem_span_singleton_self 1))

section
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem finrank_adjoin_algebraMap_eq_mul (f : F) : Module.finrank k⟮algebraMap F F' f⟯ F' = Module.finrank k⟮f⟯ F * Module.finrank F F' := by
  let K := k⟮f⟯
  rw [Module.finrank_mul_finrank K F F']
  have heq : k⟮algebraMap F F' f⟯ = K.map (IsScalarTower.toAlgHom k F F') := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [heq]
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom k F F')).toRingEquiv
    (RingEquiv.refl F') (by ext x; rfl)).symm

variable (F') in
theorem finsum_ord_algebraMap_uniformizer_eq_finrank (V : Place k F) (t : F) (ht : IsUnif V t) :
    {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}.Finite ∧
    (∀ V' : Place k F', V'.1.comap (algebraMap F F') = V.1 → 1 ≤ ord V' (algebraMap F F' t)) ∧
    ∑ᶠ V' ∈ {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}, ord V' (algebraMap F F' t) =
      Module.finrank F F' := by
  classical
  set S := {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1} with hS
  obtain ⟨f, hfV, hfW⟩ := exists_function_pole_only_at_place V
  set m := -ord V f with hm
  have hmpos : 0 < m := by omega
  have hord : ∀ V' : Place k F', max 0 (-ord V' (algebraMap F F' f)) =
      S.indicator (fun V' => m * ord V' (algebraMap F F' t)) V' := by
    intro V'
    rw [Set.indicator_apply]
    by_cases h : V' ∈ S
    · rw [if_pos h, ord_algebraMap_eq_ord_uniformizer_mul_ord h ht f]
      have := one_le_ord_algebraMap_uniformizer h ht
      rw [max_eq_right (by nlinarith)]
      ring
    · rw [if_neg h]
      obtain ⟨s, hs⟩ := exists_isUnif_thm (placeBelow₄ (F := F) V')
      rw [ord_algebraMap_eq_ord_uniformizer_mul_ord (comap_eq_placeBelow V') hs f]
      have hne : placeBelow₄ V' ≠ V := fun h' => h (comap_eq_iff_placeBelow_eq.mpr h')
      have := hfW _ hne
      have := one_le_ord_algebraMap_uniformizer (comap_eq_placeBelow V') hs
      exact max_eq_left (by nlinarith)
  have hfin : S.Finite := (ord_finite (k := k) (F := F') (algebraMap F F' f)).subset fun V' hV' => by
    simp only [Function.mem_support]
    rw [ord_algebraMap_eq_ord_uniformizer_mul_ord hV' ht f]
    have := one_le_ord_algebraMap_uniformizer hV' ht
    exact mul_ne_zero (by omega) (by omega)
  have htr : Transcendental k f := fun halg => by
    obtain ⟨c, hc⟩ := const_of_algebraic halg
    rw [hc, ord_const] at hfV
    omega
  have htr' : Transcendental k (algebraMap F F' f) := fun halg => htr
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F F') (algebraMap F F').injective).mp halg)
  obtain ⟨-, hpr⟩ := poleDivisorDegree_holds₂ (k := k) (F := F) f htr
  obtain ⟨-, hpr'⟩ := poleDivisorDegree_holds₂ (k := k) (F := F') (algebraMap F F' f) htr'
  have hpr1 : (Module.finrank k⟮f⟯ F : ℤ) = m := by
    rw [hpr, finsum_eq_single _ V (fun W hW => by have := hfW W hW; exact max_eq_left (by omega))]
    exact max_eq_right (by omega)
  have hpr2 : (Module.finrank k⟮algebraMap F F' f⟯ F' : ℤ) = m * ∑ᶠ V' ∈ S, ord V' (algebraMap F F' t) := by
    rw [hpr', finsum_congr hord, ← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
  refine ⟨hfin, fun V' hV' => one_le_ord_algebraMap_uniformizer hV' ht, ?_⟩
  have h3 : m * ∑ᶠ V' ∈ S, ord V' (algebraMap F F' t) = m * (Module.finrank F F' : ℤ) := by
    rw [← hpr2, finrank_adjoin_algebraMap_eq_mul, Nat.cast_mul, hpr1]
  exact mul_left_cancel₀ hmpos.ne' h3

theorem finsum_pullback_eq_finrank_mul_finsum (π : Place k F' → Place k F) (hπ : ∀ V' : Place k F', V'.1.comap (algebraMap F F') = (π V').1)
    (e : Place k F' → ℤ) (he : ∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 →
      IsUnif V t → e V' = ord V' (algebraMap F F' t))
    (g : Place k F → ℤ) (hg : (Function.support g).Finite) :
    (Function.support fun V' : Place k F' => e V' * g (π V')).Finite ∧
      ∑ᶠ V' : Place k F', e V' * g (π V') = (Module.finrank F F' : ℤ) * ∑ᶠ V : Place k F, g V := by
  classical
  have exists_place_above₆ : ∀ V : Place k F, {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}.Finite ∧
      ∑ᶠ V' ∈ {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}, e V' = Module.finrank F F' := by
    intro V
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨h1, -, h3⟩ := finsum_ord_algebraMap_uniformizer_eq_finrank F' V t ht
    refine ⟨h1, ?_⟩
    rw [← h3]
    exact finsum_mem_congr rfl (fun V' hV' => he V' V t hV' ht)
  have hπV : ∀ V' V, V'.1.comap (algebraMap F F') = V.1 → π V' = V := fun V' V h =>
    Subtype.ext ((hπ V').symm.trans h)
  let fib : Place k F → Finset (Place k F') := fun V => (exists_place_above₆ V).1.toFinset
  set A := hg.toFinset with hA
  set T := A.biUnion fib with hT
  have hsupp : (Function.support fun V' => e V' * g (π V')) ⊆ ↑T := by
    intro V' hV'
    simp only [Function.mem_support] at hV'
    have hg0 : g (π V') ≠ 0 := right_ne_zero_of_mul hV'
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨π V', ?_, ?_⟩
    · rw [hA, Set.Finite.mem_toFinset]; exact hg0
    · show V' ∈ (exists_place_above₆ (π V')).1.toFinset
      rw [Set.Finite.mem_toFinset]; exact hπ V'
  refine ⟨(T.finite_toSet).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_biUnion]
  · rw [finsum_eq_sum_of_support_subset g (s := A) (by intro V hV; rw [Finset.mem_coe, hA, Set.Finite.mem_toFinset]; exact hV),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    have h1 : ∀ V' ∈ fib V, e V' * g (π V') = e V' * g V := fun V' hV' => by
      have : V' ∈ (exists_place_above₆ V).1.toFinset := hV'
      rw [Set.Finite.mem_toFinset] at this
      rw [hπV V' V this]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← (exists_place_above₆ V).2, finsum_mem_eq_finite_toFinset_sum _ (exists_place_above₆ V).1]
  · intro V₁ _ V₂ _ hne
    show Disjoint (fib V₁) (fib V₂)
    rw [Finset.disjoint_left]
    intro V' h1 h2
    have h1' : V' ∈ (exists_place_above₆ V₁).1.toFinset := h1
    have h2' : V' ∈ (exists_place_above₆ V₂).1.toFinset := h2
    rw [Set.Finite.mem_toFinset] at h1' h2'
    exact hne (Subtype.ext (h1'.symm.trans h2'))
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
