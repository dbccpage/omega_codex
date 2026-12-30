import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.GenericDivisorRigid

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem isAlgebraic_adjoin_iff_mem_closure (T : Set k') (c : k') :
    IsAlgebraic (IntermediateField.adjoin k T) c ↔ c ∈ (AlgebraicIndependent.matroid k k').closure T := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem Fix_alg {T : Set k'} {τ : k' ≃ₐ[k] k'} (h : fixesAlgebraicOver T τ) {a : k'} (ha : IsAlgebraic (IntermediateField.adjoin k T) a) :
    fixesAlgebraicOver {a} τ := fun c hc => h c (by
  rw [isAlgebraic_adjoin_iff_mem_closure] at hc ha ⊢
  exact Matroid.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr ha) hc)

theorem transcendental_adjoin_empty_apply_X (φ : M →ₐ[k] k') : Transcendental (IntermediateField.adjoin k ((∅ : Finset k') : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) := by
  intro h
  have h1 : Transcendental k (φ (algebraMap (RatFunc k) M RatFunc.X)) := fun h2 =>
    RatFunc.transcendental_X (K := k) ((isAlgebraic_algHom_iff
      (φ.comp (IsScalarTower.toAlgHom k (RatFunc k) M)) (RingHom.injective _)).mp h2)
  have h3 := le_card_of_algebraicIndependent_of_isAlgebraic (k := k) (n := 1) (fun _ => φ (algebraMap (RatFunc k) M RatFunc.X)) (algebraicIndependent_unique_type_iff.mpr h1) ∅ fun _ => h
  simp at h3

theorem transcendental_exchange (φ : M →ₐ[k] k') {a : k'} (ha : Transcendental (IntermediateField.adjoin k {φ (algebraMap (RatFunc k) M RatFunc.X)}) a) :
    Transcendental (IntermediateField.adjoin k (({a} : Finset k') : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) := by
  intro h
  apply ha
  have h0 : ¬ IsAlgebraic (IntermediateField.adjoin k ((∅ : Finset k') : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) := transcendental_adjoin_empty_apply_X φ
  rw [isAlgebraic_adjoin_iff_mem_closure] at h h0 ⊢
  rw [Finset.coe_empty] at h0
  rw [Finset.coe_singleton, ← insert_empty_eq] at h
  have h2 := Matroid.mem_closure_insert h0 h
  rwa [insert_empty_eq] at h2

theorem exists_isIndependentEmbeddings (B : hasGenericEmbeddings k M k') : ∀ n : ℕ, ∃ φ : Fin n → (M →ₐ[k] k'), isIndependentEmbeddings φ
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr (algebraMap k k').injective⟩
  | n + 1 => by
    classical
    obtain ⟨φ, hφ⟩ := exists_isIndependentEmbeddings B n
    obtain ⟨ψ, hψ⟩ := B.ex (embeddingValues φ)
    rw [IntermediateField.transcendental_adjoin_iff] at hψ
    have hset : (embeddingValues φ : Set k') = Set.range fun i => φ i (algebraMap (RatFunc k) M RatFunc.X) := by
      simp only [embeddingValues, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hset] at hψ
    have h1 := ((AlgebraicIndependent.option_iff_transcendental hφ _).mpr hψ).comp _ (finSuccEquiv n).injective
    refine ⟨fun i => (finSuccEquiv n i).elim ψ φ, ?_⟩
    unfold isIndependentEmbeddings
    convert h1 using 1
    funext i
    simp only [Function.comp]
    cases finSuccEquiv n i <;> rfl

theorem card_coordinates_le_deg (hι : IsConstExt k k' ι) {Q : Dv k' M'} (hQ : 0 ≤ Q) : ((coordinateValuesOfDivisor hι Q).card : ℤ) ≤ deg Q := by
  classical
  have h1 : (coordinateValuesOfDivisor hι Q).card ≤ Q.support.card := by
    unfold coordinateValuesOfDivisor
    exact Finset.card_image_le
  have h2 : (Q.support.card : ℤ) ≤ deg Q := by
    unfold deg Finsupp.sum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun V hV => ?_
    have h3 : (0 : ℤ) ≤ Q V := hQ V
    have h4 := Finsupp.mem_support_iff.mp hV
    show ((1 : ℕ) : ℤ) ≤ Q V
    omega
  omega

theorem divisor_sub_single_nonneg {Q : Dv k' M'} (hQ : 0 ≤ Q) {W : Place k' M'} (hW : Q W ≠ 0) :
    0 ≤ Q - Finsupp.single W 1 := fun V => by
  have h3 : (0 : ℤ) ≤ Q V := hQ V
  show (0 : ℤ) ≤ Q V - Finsupp.single W (1 : ℤ) V
  by_cases h : V = W
  · subst h
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne h]
    omega

theorem exists_effective_of_deg_eq_genus {D : Dv k' M'} (h : deg D = gen k' M') : ∃ u : M', u ≠ 0 ∧ 0 ≤ D + dv k' u := by
  have hr := riemann_roch₂ D
  obtain ⟨u, hu, h2⟩ := (dim_riemannRoch_pos_iff D).mp (by omega)
  refine ⟨u, hu, fun V => ?_⟩
  have h3 := h2 V
  show (0 : ℤ) ≤ D V + ord V u
  omega

end
end AbsoluteGrothendieck.CurveSurfaceGroup
