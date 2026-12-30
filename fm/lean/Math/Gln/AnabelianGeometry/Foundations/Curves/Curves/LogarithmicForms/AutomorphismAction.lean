import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusOnForms
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def formAction (s : ConstantPreservingAut₃ k F) : KaehlerDifferential k F →+ KaehlerDifferential k F :=
  AddMonoidHom.mk' (fun ω => (show KaehlerDifferential k F from
    (TwistedKaehlerDerivation s).liftKaehlerDifferential ω)) (TwistedKaehlerDerivation s).liftKaehlerDifferential.map_add

theorem formAction_d (s : ConstantPreservingAut₃ k F) (f : F) :
    formAction s (KaehlerDifferential.D k F f) = KaehlerDifferential.D k F (s.σ f) :=
  Derivation.liftKaehlerDifferential_comp_D (TwistedKaehlerDerivation s) f

theorem formAction_smul₂ (s : ConstantPreservingAut₃ k F) (f : F) (ω : KaehlerDifferential k F) :
    formAction s (f • ω) = s.σ f • formAction s ω :=
  (TwistedKaehlerDerivation s).liftKaehlerDifferential.map_smul f ω

theorem formAction_formAction_of_leftInverse (s t : ConstantPreservingAut₃ k F) (hst : ∀ f, t.σ (s.σ f) = f)
    (ω : KaehlerDifferential k F) : formAction t (formAction s ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [formAction_d, formAction_d, hst]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [formAction_smul₂, formAction_smul₂, hst, hx]

theorem kaehlerD_aut_ne_zero (s : ConstantPreservingAut₃ k F) {x : F} (h : KaehlerDifferential.D k F x ≠ 0) :
    KaehlerDifferential.D k F (s.σ x) ≠ 0 := by
  intro h0
  apply h
  have := formAction_formAction_of_leftInverse s s.inv (fun f => s.σ.symm_apply_apply f) (KaehlerDifferential.D k F x)
  rw [formAction_d, h0, map_zero] at this
  exact this.symm

theorem formAction_dlog (s : ConstantPreservingAut₃ k F) (f : F) :
    formAction s (PadicSections.O.dlog (k := k) f) = PadicSections.O.dlog (k := k) (s.σ f) := by
  unfold PadicSections.O.dlog
  rw [formAction_smul₂, formAction_d, map_inv₀]

theorem formIn_zero_formAction (s : ConstantPreservingAut₃ k F) {ω : KaehlerDifferential k F}
    (h : FormIn (0 : HDiv k F) ω) : FormIn (0 : HDiv k F) (formAction s ω) := by
  intro V t ht
  obtain ⟨V0, rfl⟩ : ∃ V0, HPlace.push s V0 = V := ⟨_, HPlace.push_inv s V⟩
  obtain ⟨h0, hω, hv⟩ := h V0 (s.σ.symm t) (IsUnif.of_push s V0 ht)
  refine ⟨s.σ h0, ?_, ?_⟩
  · rw [hω]
    show formAction s (h0 • KaehlerDifferential.D k F (s.σ.symm t)) = _
    rw [formAction_smul₂, formAction_d, RingEquiv.apply_symm_apply]
  · simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv ⊢
    have h1 := (HPlace.push_le_iff s V0 (s.σ h0) 1).2 (by simpa using hv)
    simpa using h1

end K
end PadicSections
