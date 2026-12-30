import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.RootOnConstants
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PlaceImage
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.SubfieldImage
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusTwistData

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.TwistIsomorphismOnConstants PadicSections.G.PlacePushforward

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

structure FrobeniusTwistData₄ (p i : ℕ) (C C₁ : Cv k Ω) (Θ : C.F ≃+* C₁.F) (j : C.F →ₐ[Ω] C₁.F) : Prop where
  hΘ : ∀ x, (Θ x) ^ p ^ i = j x
  hTwP : ∀ x : C₁.F, (∃ y ∈ C₁.FunctionSubfieldOver (k0 k k Ω), x = y ^ p ^ i) ↔ ∃ f ∈ C.FunctionSubfieldOver (k0 k k Ω), x = j f

variable {p i : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing k p] [PerfectRing Ω p]
  {C C₁ : Cv k Ω} {Θ : C.F ≃+* C₁.F} {j : C.F →ₐ[Ω] C₁.F}

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] [PerfectRing Ω p] in
theorem cF₁ : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p

set_option linter.unusedSectionVars false in
theorem twist_algebraMap_eq_iterateFrobeniusEquiv_symm (H : FrobeniusTwistData₄ p i C C₁ Θ j) (c : Ω) :
    Θ (algebraMap Ω C.F c) = algebraMap Ω C₁.F ((iterateFrobeniusEquiv Ω p i).symm c) := by
  have := cF₁ (p := p) (C₁ := C₁)
  exact theta_alg p i Θ j H.hΘ (fun c => j.commutes c) c

set_option linter.unusedSectionVars false in
theorem th_k (H : FrobeniusTwistData₄ p i C C₁ Θ j) (c : k) :
    Θ (algebraMap k C.F c) = algebraMap k C₁.F ((iterateFrobeniusEquiv k p i).symm c) := by
  have := cF₁ (p := p) (C₁ := C₁)
  refine theta_alg p i Θ j H.hΘ (fun c => ?_) c
  rw [IsScalarTower.algebraMap_apply k Ω C.F, IsScalarTower.algebraMap_apply k Ω C₁.F]
  exact j.commutes _

set_option linter.unusedSectionVars false in
theorem twist_symm_algebraMap_eq_pow (H : FrobeniusTwistData₄ p i C C₁ Θ j) (c : Ω) :
    Θ.symm (algebraMap Ω C₁.F c) = algebraMap Ω C.F (c ^ p ^ i) := by
  rw [RingEquiv.symm_apply_eq, twist_algebraMap_eq_iterateFrobeniusEquiv_symm H]
  congr 1
  have e : c ^ p ^ i = iterateFrobeniusEquiv _ p i c := by rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [e, RingEquiv.symm_apply_apply]

set_option linter.unusedSectionVars false in
theorem twistSymm_algebraMap_base (H : FrobeniusTwistData₄ p i C C₁ Θ j) (c : k) :
    Θ.symm (algebraMap k C₁.F c) = algebraMap k C.F (c ^ p ^ i) := by
  rw [RingEquiv.symm_apply_eq, th_k H]
  congr 1
  have e : c ^ p ^ i = iterateFrobeniusEquiv _ p i c := by rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [e, RingEquiv.symm_apply_apply]

set_option linter.unusedSectionVars false in
theorem mem_rationalFunctionField_iff_twist_symm_mem (H : FrobeniusTwistData₄ p i C C₁ Θ j) (y : C₁.F) :
    y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ Θ.symm y ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
  have := cF₁ (p := p) (C₁ := C₁)
  constructor
  · intro hy
    obtain ⟨f, hf, hfe⟩ := (H.hTwP (y ^ p ^ i)).1 ⟨y, hy, rfl⟩
    have : y = Θ f := pow_inj p i (by simp only; rw [H.hΘ, hfe])
    rw [this, RingEquiv.symm_apply_apply]; exact hf
  · intro hy
    obtain ⟨y', hy', he⟩ := (H.hTwP (y ^ p ^ i)).2 ⟨_, hy, by rw [← H.hΘ, RingEquiv.apply_symm_apply]⟩
    have : y = y' := pow_inj p i he
    rw [this]; exact hy'

end PadicSections.G.FrobeniusTwistData
