import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix B
section
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
theorem du_ad_comp {I : Type} (P : GL n R) (r D : I → Matrix n n R) :
    du (ad P ∘ r) (ad P ∘ D) = ad (GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) P) ∘ du r D := funext fun i => by
  show dualNumberMatrix₂ _ _ = dualNumberMatrix₂ P.1 0 * dualNumberMatrix₂ (r i) (D i) * dualNumberMatrix₂ P⁻¹.1 0
  simp only [dualNumberMatrix_mul, mul_zero, zero_mul, add_zero, zero_add]
  rfl
theorem cup_du_ad_comp (ck : CupProductAlgebra) {g : ℕ} (P : GL n R) (r D x x' y y' : Fin g ⊕ Fin g → Matrix n n R) (k : ∀ j, IsUnit (r j)) :
    cup (du (ad P ∘ r) (ad P ∘ D)) (du (ad P ∘ x) (ad P ∘ x')) (du (ad P ∘ y) (ad P ∘ y')) = cup (du r D) (du x x') (du y y') := by
  rw [du_ad_comp, du_ad_comp, du_ad_comp]
  exact ((ck _ n g).2.1 _ _ _ fun j => ((ck R n g).2.1 r 0 0 k).2.2.2.2.1 j D).2.2.2.1 _
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
theorem inn_of_inn_ad {ρ ρ' : X.Q →* Matrix n n (PS p σ)} {P : GL n (PS p σ)} (e : ∀ q, ρ q = ad P (ρ' q)) {D} (h : IsInnerUpToScalar ρ fun q => ad P (D q)) : IsInnerUpToScalar ρ' D := by
  obtain ⟨s, Z, a, b⟩ := h
  refine ⟨s, P⁻¹.1 * Z * P.1, a, fun q => ?_⟩
  have := congrArg (P⁻¹.1 * · * P.1) (b q)
  simpa only [e, ad, mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this
theorem good_family_of_conj (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (ck : B.CupProductAlgebra) [Nonempty n] {ρ ρ' : X.Q →* Matrix n n (PS p Empty)} {i : ℕ} : IsIntegralResiduallyTrivial ρ → IsIntegralResiduallyTrivial ρ' → AreConjugateRepresentations ρ ρ' → Gd ρ i → Gd ρ' i := by
  rintro - f ⟨P, c⟩ h
  have e : ∀ q, ρ q = ad P (ρ' q) := fun q => (Units.eq_mul_inv_iff_mul_eq P).2 (c q)
  have e' : ⇑ρ = ad P ∘ ρ' := funext e
  refine ⟨hasScalarCommutant_of_conj ⟨P⁻¹, fun q => by rw [e, ad, mul_assoc, Units.inv_mul_cancel_left]⟩ h.1, fun D d => ?_⟩
  have m : D ∈ evM X Empty n (continuousSubmodule X.Q ℂ_[p] ℂ_[p]) := d.1
  obtain ⟨a, s, t, x, s0, y, b⟩ := h.2 (ad P ∘ D) ⟨ev_m_mul m P.1 P⁻¹.1, fun x y => by
    simp only [Function.comp_apply, d.2, e, ad, mul_assoc, mul_add, add_mul, Units.inv_mul_cancel_left]⟩
  have v : ∀ D ∈ evM X Empty n (evS X), ∀ w, cw (ev w) (ad P ∘ D) = ad P ∘ cw (ev w) D := fun D m w => funext ((ev_ev an w).coeffwise_mul_mul m P.1 P⁻¹.1)
  have u := v _ (rep_and_derivation_mem_evM rp f).1
  have v := v _ ((rep_and_derivation_mem_evM rp f).2 D d)
  refine ⟨fun z => inn_of_inn_ad e (a fun w w' => .trans ?_ (z w w')), s, t, x, s0, y, inn_of_inn_ad e ?_⟩
  · rw [dF, dF, e', u, u, v, v, ← cup_du_ad_comp ck P (ρ' ∘ X.z) _ _ _ _ _ fun j => (Group.isUnit _).map ρ']
    simp only [Function.comp_assoc]
  · rw [e'] at b
    refine (congrArg (IsInnerUpToScalar ρ) (funext fun q => ?_)).mp b
    simp only [u, Function.comp_apply, ad, Finsupp.sum, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
end ProPGrothendieck.SurfaceGroupOuterActions
