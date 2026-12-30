import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.RootsOfUnity

namespace PadicSections
namespace V

open B

section Tau

variable {K F : Type} [Field K] [Field F] [Algebra K F]

noncomputable def ConstantsAut (s : ConstantPreservingAut₃ K F) : K ≃+* K where
  toFun c := Classical.choose (s.keep c)
  invFun c := Classical.choose (s.keep_symm c)
  left_inv c := by
    apply (algebraMap K F).injective
    have h1 := Classical.choose_spec (s.keep c)
    have h2 := Classical.choose_spec (s.keep_symm (Classical.choose (s.keep c)))
    rw [← h2, ← h1, RingEquiv.symm_apply_apply]
  right_inv c := by
    apply (algebraMap K F).injective
    have h1 := Classical.choose_spec (s.keep_symm c)
    have h2 := Classical.choose_spec (s.keep (Classical.choose (s.keep_symm c)))
    rw [← h2, ← h1, RingEquiv.apply_symm_apply]
  map_mul' a b := by
    have key : ∀ c d : K, s.σ (algebraMap K F c) = algebraMap K F d → Classical.choose (s.keep c) = d :=
      fun c d h => (algebraMap K F).injective ((Classical.choose_spec (s.keep c)).symm.trans h)
    apply key
    rw [map_mul (algebraMap K F), map_mul s.σ, map_mul (algebraMap K F)]
    exact congrArg₂ (· * ·) (Classical.choose_spec (s.keep a)) (Classical.choose_spec (s.keep b))
  map_add' a b := by
    have key : ∀ c d : K, s.σ (algebraMap K F c) = algebraMap K F d → Classical.choose (s.keep c) = d :=
      fun c d h => (algebraMap K F).injective ((Classical.choose_spec (s.keep c)).symm.trans h)
    apply key
    rw [map_add (algebraMap K F), map_add s.σ, map_add (algebraMap K F)]
    exact congrArg₂ (· + ·) (Classical.choose_spec (s.keep a)) (Classical.choose_spec (s.keep b))

theorem constantsAut_spec (s : ConstantPreservingAut₃ K F) (c : K) :
    s.σ (algebraMap K F c) = algebraMap K F (ConstantsAut s c) :=
  Classical.choose_spec (s.keep c)

theorem restricts_to_constantsAut (s : ConstantPreservingAut₃ K F) : ActsOnConstantsBy s (ConstantsAut s) := constantsAut_spec s

theorem constantsAut_comp (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, u.σ f = s.σ (t.σ f)) :
    ConstantsAut u = ConstantsAut s * ConstantsAut t := by
  ext c
  apply (algebraMap K F).injective
  show algebraMap K F (ConstantsAut u c) =
    algebraMap K F (ConstantsAut s (ConstantsAut t c))
  rw [← constantsAut_spec, ← constantsAut_spec, ← constantsAut_spec, h]

theorem constantsAut_one (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) : ConstantsAut s = 1 := by
  ext c
  apply (algebraMap K F).injective
  show algebraMap K F (ConstantsAut s c) = algebraMap K F c
  rw [← constantsAut_spec, h]

noncomputable def ConstantsAutHom {Γ : Type} [Group Γ] (act : Γ → ConstantPreservingAut₃ K F)
    (hmul : ∀ (γ γ' : Γ) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f))
    (hone : ∀ f : F, (act 1).σ f = f) : Γ →* (K ≃+* K) where
  toFun γ := ConstantsAut (act γ)
  map_one' := constantsAut_one _ hone
  map_mul' γ γ' := constantsAut_comp _ _ _ (hmul γ γ')

noncomputable def ActionCyclotomicCharacter {Γ : Type} [Group Γ] (p : ℕ) [Fact p.Prime] (act : Γ → ConstantPreservingAut₃ K F)
    (hmul : ∀ (γ γ' : Γ) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f))
    (hone : ∀ f : F, (act 1).σ f = f) : Γ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter K p).comp (ConstantsAutHom act hmul hone)

theorem actionCyclotomicCharacter_tau {Γ : Type} [Group Γ] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    (hpK : (p : K) ≠ 0) (act : Γ → ConstantPreservingAut₃ K F)
    (hmul : ∀ (γ γ' : Γ) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f))
    (hone : ∀ f : F, (act 1).σ f = f) (γ : Γ) (n : ℕ) (z : K) (hz : z ^ (p ^ n) = 1) :
    ∃ c : ℕ, ((c : ℤ_[p]) - (ActionCyclotomicCharacter p act hmul hone γ : ℤ_[p])) ∈
      Ideal.span {(p : ℤ_[p]) ^ n} ∧ ConstantsAut (act γ) z = z ^ c := by
  have : NeZero (p : K) := ⟨hpK⟩
  refine ⟨((cyclotomicCharacter K p (ConstantsAut (act γ))).val.toZModPow n).val, ?_, ?_⟩
  · rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
    rfl
  · exact cyclotomicCharacter.spec p _ z hz

end Tau

end V
end PadicSections
