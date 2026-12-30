import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.RestrictionKernel.Orthogonal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical MvPowerSeries.WithPiTopology
theorem k0_of (H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) : K0 := by
  intro p _ Y F U o
  obtain ⟨kz, kp, -⟩ := H
  obtain ⟨h, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  have fv := fv_holds₂ ub
  have := fv.1
  obtain ⟨_, ⟨_, _⟩, -⟩ := VirtuallySolubleAction.boundedRingNoetherianFactorial_holds p U fv
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  let θ : U →* Br p U := ⟨⟨fun y => uc p U y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩
  have f1 : ∃ (j : U → U) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ (Ψ : ContinuousCharacterPoint p U) y, vl Ψ (uc p U y) = Ψ.1 (j y) * ζ y := ⟨id, 1, continuous_id, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  have f2 : ∃ (j : U → U) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ (Ψ : ContinuousCharacterPoint p U) y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y := ⟨(·⁻¹), 1, continuous_inv, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  have tk : ∀ Ψ : ContinuousCharacterPoint p U, invCharacter Ψ.1 = (vl Ψ).toMonoidHom.comp θ := fun Ψ => MonoidHom.ext fun _ => rfl
  obtain ⟨z1, z2, z3⟩ := u_as' kz Y U h x ω U u fv (uc p U) f1
  obtain ⟨-, z2', -⟩ := u_as' kz Y U h x ω U u fv θ f2
  obtain ⟨κ, -, kq⟩ := u_as' kp Y U h x ω U u fv θ (uc p U) f2 f1
  simp only [vl_comp_uc] at z2 z3
  simp only [← tk] at z2'
  replace kq := fun Ψ : ContinuousCharacterPoint p U => kq Ψ (invCharacter Ψ.1) Ψ.1 (tk Ψ) (vl_comp_uc Ψ).symm
  have : Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) := finite_of_comp_eq_zero_imp x fun s m e => funext fun y => boundedFunctionRing_ext fun Ψ => ((z2 y).choose_spec.2 Ψ _ (mem_zs_uc_iff.1 m Ψ)).trans (by simp [show ∀ i, s (x i) = 0 from congrFun e])
  have pr : ∀ Ψ : ContinuousCharacterPoint p U, ∀ s ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∃ b, IsCupProductPrimitive₂ (invCharacter Ψ.1) Ψ.1 s c b) ↔ k0B (κ.map (vl Ψ)) x s c = 0 := fun Ψ s m c k => by
    have e : ∀ w, mu (⇑(invCharacter Ψ.1 * Ψ.1) ∘ x - 1) w = 0 := fun w => by rw [invCharacter_mul_self]; simp [mu]
    rw [matrix_form_apply_eq_double_sum]
    exact ⟨fun ⟨b, l⟩ => (((kq Ψ).1 s m c k _).1 ⟨b, l, rfl⟩).symm.trans (e _), fun l => (((kq Ψ).1 s m c k 0).2 ((e 0).trans l.symm)).imp fun _ => And.left⟩
  have dn : ∀ Ψ : ContinuousCharacterPoint p U, (∀ i, Ψ.1 (x i) = 1) → Ψ.1 = 1 := fun Ψ e => MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub (Ψ.1.eqLocus 1) (isClosed_eq Ψ.2 continuous_const) e)
  have n1 : HoldsOffThinSet fun ψ : Pt p U => ∀ c, ContinuousTwistedCocycles ψ = vs (vl ⟨ψ, c⟩) (CocycleSectionsAlongFamily (uc p U)) := by
    obtain ⟨E, cE, l, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => p) fun _ => by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
    refine Th_iff_exists_ne_zero_function.2 ⟨uc p U (x (.inl ⟨0, by have := u.2.1.1; omega⟩)) - 1, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨E.toMonoidHom.comp ω, cE.comp u.2.2.1⟩, by simpa [vl_uc_apply, u.2.2.2, l] using (Fact.out : p.Prime).ne_zero⟩, fun Ψ o _ => ?_⟩
    exact ((z3 Ψ _ rfl).2.1 fun k => o (by simp [vl_uc_apply, k])).1
  have e : Kf F U = cocyclesBoundaryOn {y : U | y.1 ∈ F} := rfl
  rw [VertexPerpFamily, e]
  refine ⟨k0_th n1, fun ψ χ c k n => ?_⟩
  obtain ⟨z, hz, nz⟩ : ∃ z : U, z.1 ∈ F ∧ ψ z ≠ 1 := by
    by_contra! e
    exact n fun z hz => MonoidHom.mem_ker.2 (e z hz)
  rw [eq_invCharacter_of_mul_eq_one k]
  exact ⟨k0_le (Ψ := ⟨ψ, c⟩) hz nz, k0_fill (fun w => (z1 w).1) (fun Ψ => (z3 Ψ _ rfl).2.2) pr (fun Ψ => (kq Ψ).2 (invCharacter_mul_self Ψ.1))
    (fun Ψ c m e => funext fun y => ((z2 y).choose_spec.2 Ψ c m).trans (by simp [show ∀ i, c (x i) = 0 from congrFun e])) z2' dn ⟨ψ, c⟩ hz nz⟩
end ProPGrothendieck.SO.U
