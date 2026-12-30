import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.ConstantActionOnPlaces
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

variable (act) in
def constantActDivisor (σ : k' ≃ₐ[k] k') (D : Dv k' M') : Dv k' M' := Finsupp.mapDomain (constantActPlace act σ) D

theorem constantActDivisor_constantActPlace (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (D : Dv k' M') (V : Place k' M') :
    constantActDivisor act σ D (constantActPlace act σ V) = D V := Finsupp.mapDomain_apply_of_injective (constantActPlace_injective H σ) D V

theorem constantActDivisor_apply (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (D : Dv k' M') (V : Place k' M') :
    constantActDivisor act σ D V = D (constantActPlace act σ⁻¹ V) := by
  conv_lhs => rw [← P_inv' H σ V]
  exact constantActDivisor_constantActPlace H σ D _

theorem deg_constantActDivisor (σ : k' ≃ₐ[k] k') (D : Dv k' M') : deg (constantActDivisor act σ D) = deg D := by
  unfold deg constantActDivisor
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem constantActDivisor_add (σ : k' ≃ₐ[k] k') (D E : Dv k' M') : constantActDivisor act σ (D + E) = constantActDivisor act σ D + constantActDivisor act σ E :=
  Finsupp.mapDomain_add

theorem constantActDivisor_sub (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (D E : Dv k' M') :
    constantActDivisor act σ (D - E) = constantActDivisor act σ D - constantActDivisor act σ E := by
  ext V
  simp only [constantActDivisor_apply H, Finsupp.coe_sub, Pi.sub_apply]

theorem constantActDivisor_smul (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (n : ℤ) (D : Dv k' M') :
    constantActDivisor act σ (n • D) = n • constantActDivisor act σ D := by
  ext V
  simp only [constantActDivisor_apply H, Finsupp.coe_smul, Pi.smul_apply]

theorem constantActDivisor_single (σ : k' ≃ₐ[k] k') (V : Place k' M') (n : ℤ) :
    constantActDivisor act σ (Finsupp.single V n) = Finsupp.single (constantActPlace act σ V) n := Finsupp.mapDomain_single

theorem constantActDivisor_mul (H : isConstantExtensionAction ι act) (σ τ : k' ≃ₐ[k] k') (D : Dv k' M') :
    constantActDivisor act (σ * τ) D = constantActDivisor act σ (constantActDivisor act τ D) := by
  ext V
  rw [constantActDivisor_apply H, constantActDivisor_apply H, constantActDivisor_apply H, mul_inv_rev, constantActPlace_mul H]

theorem constantActDivisor_one (H : isConstantExtensionAction ι act) (D : Dv k' M') : constantActDivisor act 1 D = D := by
  ext V
  rw [constantActDivisor_apply H, inv_one, constantActPlace_one H]

theorem constantActDivisor_mono (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {D E : Dv k' M'} (h : D ≤ E) :
    constantActDivisor act σ D ≤ constantActDivisor act σ E := fun V => by
  rw [constantActDivisor_apply H, constantActDivisor_apply H]; exact h _

theorem divisorAction_principalDivisor (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (f : M') : constantActDivisor act σ (dv k' f) = dv k' (act σ f) := by
  ext V
  rw [constantActDivisor_apply H, principal_divisor_apply_eq_ord, principal_divisor_apply_eq_ord, ← P_ord H σ (constantActPlace act σ⁻¹ V) f, P_inv' H]

theorem constantActDivisor_lift (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (D : Dv k M) :
    constantActDivisor act σ (ex_up H.ext D) = ex_up H.ext D := by
  ext V
  rw [constantActDivisor_apply H]
  rcases place_eq_lift_or_embeddingPlace H.ext V with ⟨W, rfl⟩ | ⟨φ, rfl⟩
  · rw [P_up H]
  · rw [P_pt H, ex_up_apply_not H.ext D (pt_not H.ext _), ex_up_apply_not H.ext D (pt_not H.ext _)]

theorem act_mem_riemannRochSpace_iff (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') (D : Dv k' M') (f : M') :
    act σ f ∈ LL (constantActDivisor act σ D) ↔ f ∈ LL D := by
  unfold LL
  simp only [Set.mem_ofPred_eq, map_eq_zero]
  refine or_congr Iff.rfl ⟨fun h V => ?_, fun h V => ?_⟩
  · have := h (constantActPlace act σ V)
    rwa [constantActDivisor_constantActPlace H, P_ord H] at this
  · rw [constantActDivisor_apply H]
    have := h (constantActPlace act σ⁻¹ V)
    rwa [← P_ord H σ (constantActPlace act σ⁻¹ V) f, P_inv' H] at this

theorem act_mem_riemannRochSpace (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {D : Dv k' M'} {f : M'} (hf : f ∈ LL D) :
    act σ f ∈ LL (constantActDivisor act σ D) := (act_mem_riemannRochSpace_iff H σ D f).mpr hf

theorem act_inv_mem_riemannRochSpace (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {D : Dv k' M'} {f : M'}
    (hf : f ∈ LL (constantActDivisor act σ D)) : act σ⁻¹ f ∈ LL D := by
  rw [← act_mem_riemannRochSpace_iff H σ, constantAction_apply_inv_apply]; exact hf

def hasOnlyConstantSections (D : Dv k' M') : Prop := ∀ f ∈ LL D, ∃ c : k', f = algebraMap k' M' c

theorem Cst_D (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {D : Dv k' M'} (h : hasOnlyConstantSections D) :
    hasOnlyConstantSections (constantActDivisor act σ D) := fun f hf => by
  obtain ⟨c, hc⟩ := h _ (act_inv_mem_riemannRochSpace H σ hf)
  refine ⟨σ c, ?_⟩
  rw [← H.cst, ← hc, constantAction_apply_inv_apply]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
