import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.AutomorphismsOnPlaces

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']

structure isConstantExtensionAction (ι : M →+* M') (act : (k' ≃ₐ[k] k') →* RingAut M') : Prop where
  ext : IsConstExt k k' ι
  fix : ∀ (σ : k' ≃ₐ[k] k') (a : M), act σ (ι a) = ι a
  cst : ∀ (σ : k' ≃ₐ[k] k') (c : k'), act σ (algebraMap k' M' c) = algebraMap k' M' (σ c)

variable {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem constantAction_symm_apply (σ : k' ≃ₐ[k] k') (z : M') : (act σ).symm z = act σ⁻¹ z := by
  rw [map_inv]; rfl

theorem constantAction_inv_apply_apply (σ : k' ≃ₐ[k] k') (z : M') : act σ⁻¹ (act σ z) = z := by
  rw [← constantAction_symm_apply]; exact (act σ).symm_apply_apply z

theorem constantAction_apply_inv_apply (σ : k' ≃ₐ[k] k') (z : M') : act σ (act σ⁻¹ z) = z := by
  rw [← constantAction_symm_apply]; exact (act σ).apply_symm_apply z

variable (act) in
def constantActPlace (σ : k' ≃ₐ[k] k') (V : Place k' M') : Place k' M' := mapPlaceRingEquiv (act σ) V

theorem P_h (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') (c : k') :
    (act σ).symm (algebraMap k' M' c) ∈ V.1 := by
  rw [constantAction_symm_apply, H.cst]; exact V.2.1 _

theorem mem_constantActPlace_iff (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') (z : M') :
    z ∈ (constantActPlace act σ V).1 ↔ act σ⁻¹ z ∈ V.1 := by
  rw [constantActPlace, mem_mapPlace_iff _ V (P_h H σ V), constantAction_symm_apply]

theorem apply_mem_constantActPlace_iff (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') (z : M') :
    act σ z ∈ (constantActPlace act σ V).1 ↔ z ∈ V.1 := apply_mem_mapPlace_iff _ V (P_h H σ V) z

theorem P_ord (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') (f : M') :
    ord (constantActPlace act σ V) (act σ f) = ord V f := tr_ord _ (apply_mem_constantActPlace_iff H σ V) f

theorem constantActPlace_mul (H : isConstantExtensionAction ι act) (σ τ : k' ≃ₐ[k] k') (V : Place k' M') :
    constantActPlace act (σ * τ) V = constantActPlace act σ (constantActPlace act τ V) :=
  place_ext_of_mem_iff₂ fun z => by
    rw [mem_constantActPlace_iff H, mem_constantActPlace_iff H, mem_constantActPlace_iff H, mul_inv_rev, map_mul]; rfl

theorem constantActPlace_one (H : isConstantExtensionAction ι act) (V : Place k' M') : constantActPlace act 1 V = V :=
  place_ext_of_mem_iff₂ fun z => by rw [mem_constantActPlace_iff H, inv_one, map_one]; rfl

theorem constantActPlace_inv_constantActPlace (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') : constantActPlace act σ⁻¹ (constantActPlace act σ V) = V := by
  rw [← constantActPlace_mul H, inv_mul_cancel, constantActPlace_one H]

theorem P_inv' (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k' M') : constantActPlace act σ (constantActPlace act σ⁻¹ V) = V := by
  rw [← constantActPlace_mul H, mul_inv_cancel, constantActPlace_one H]

theorem constantActPlace_injective (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') : Function.Injective (constantActPlace act σ) := fun V W h => by
  rw [← constantActPlace_inv_constantActPlace H σ V, h, constantActPlace_inv_constantActPlace H σ W]

theorem constantActPlace_eq_of_over (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {V' : Place k' M'} {V : Place k M} (h : Over ι V' V) :
    constantActPlace act σ V' = V' := by
  rw [pt_up_eq H.ext h]
  refine (pt_up_eq H.ext ?_).symm.trans rfl |>.symm
  show (constantActPlace act σ (pt_up H.ext V)).1.comap ι = V.1
  ext a
  rw [ValuationSubring.mem_comap, mem_constantActPlace_iff H, H.fix, ← ValuationSubring.mem_comap,
    show (pt_up H.ext V).1.comap ι = V.1 from pt_up_over H.ext V]

theorem P_up (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (V : Place k M) :
    constantActPlace act σ (pt_up H.ext V) = pt_up H.ext V := constantActPlace_eq_of_over H σ (pt_up_over H.ext V)

def embeddingPlace (hι : IsConstExt k k' ι) (φ : M →ₐ[k] k') : Place k' M' := (pt_exists hι φ).choose

theorem isVal_embeddingPlace (hι : IsConstExt k k' ι) (φ : M →ₐ[k] k') : IsVal ι (embeddingPlace hι φ) φ :=
  (pt_exists hι φ).choose_spec

theorem eq_embeddingPlace_of_isVal (hι : IsConstExt k k' ι) {V' : Place k' M'} {φ : M →ₐ[k] k'} (h : IsVal ι V' φ) :
    V' = embeddingPlace hι φ := by
  have hp := pts (k := k) (F := M)
  unfold ClassPointsExist at hp
  exact ((hp k' M' ι hι).1 φ).unique h (isVal_embeddingPlace hι φ)

theorem embeddingPlace_inj (hι : IsConstExt k k' ι) {φ ψ : M →ₐ[k] k'} (h : embeddingPlace hι φ = embeddingPlace hι ψ) : φ = ψ :=
  pt_isVal_eq (isVal_embeddingPlace hι φ) (by rw [h]; exact isVal_embeddingPlace hι ψ)

theorem pt_not (hι : IsConstExt k k' ι) (φ : M →ₐ[k] k') (V : Place k M) : ¬ Over ι (embeddingPlace hι φ) V := by
  have hp := pts (k := k) (F := M)
  unfold ClassPointsExist at hp
  exact ((hp k' M' ι hι).2 (embeddingPlace hι φ)).1.mpr ⟨φ, isVal_embeddingPlace hι φ⟩ V

theorem pt_ne_up (hι : IsConstExt k k' ι) (φ : M →ₐ[k] k') (V : Place k M) : embeddingPlace hι φ ≠ pt_up hι V :=
  fun h => pt_not hι φ V (h ▸ pt_up_over hι V)

theorem place_eq_lift_or_embeddingPlace (hι : IsConstExt k k' ι) (V' : Place k' M') :
    (∃ V : Place k M, V' = pt_up hι V) ∨ ∃ φ : M →ₐ[k] k', V' = embeddingPlace hι φ := by
  by_cases h : ∃ V : Place k M, Over ι V' V
  · obtain ⟨V, hV⟩ := h
    exact Or.inl ⟨V, pt_up_eq hι hV⟩
  · push Not at h
    have hp := pts (k := k) (F := M)
    unfold ClassPointsExist at hp
    obtain ⟨φ, hφ⟩ := ((hp k' M' ι hι).2 V').1.mp h
    exact Or.inr ⟨φ, eq_embeddingPlace_of_isVal hι hφ⟩

theorem P_pt (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (φ : M →ₐ[k] k') :
    constantActPlace act σ (embeddingPlace H.ext φ) = embeddingPlace H.ext ((σ : k' →ₐ[k] k').comp φ) := by
  refine eq_embeddingPlace_of_isVal H.ext fun a => ?_
  have h1 := (isVal_embeddingPlace H.ext φ) a
  have h2 : act σ (ι a - algebraMap k' M' (φ a)) =
      ι a - algebraMap k' M' (((σ : k' →ₐ[k] k').comp φ) a) := by
    rw [map_sub, H.fix, H.cst]; rfl
  rw [← h2]
  exact (tr_lt1 _ (apply_mem_constantActPlace_iff H σ _) _).mpr h1

end
end AbsoluteGrothendieck.CurveSurfaceGroup
