import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.StableSubspace

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData Polynomial

section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {c : F} {l : ℕ} {K' : Type} [Field K']
  (K'' : IntermediateField K' (Cl K')) (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c))

def CharacterPullbackMap : (GK (RatFunc F) → ZMod l) →ₗ[ZMod l] ((Cl K' ≃ₐ[K''] Cl K') → ZMod l) :=
  LinearMap.funLeft (ZMod l) (ZMod l) fun g => LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g))

theorem characterPullbackMap_apply (f : GK (RatFunc F) → ZMod l) (g : Cl K' ≃ₐ[K''] Cl K') :
    CharacterPullbackMap K'' th f g = f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g))) := rfl

theorem characterPullbackMap_Ph {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (epF : Cl (RatFunc F) → AlgebraicClosure kk)
    (epU : Cl K' → AlgebraicClosure kk) (yF : Cl (RatFunc F)) (yU : Cl K')
    (gaU : Cl K' ≃ₐ[K''] Cl K') (gaF : GK (RatFunc F))
    (hga : ∀ x : MaximalSolvablePrimeToPExtension₂ p c, gaF x = (th (RestrictScalarsGaloisHom₂ K'' gaU) x : Cl (RatFunc F)))
    (hchi : chi om io epF yF gaF = chi om io epU yU gaU)
    (f : GK (RatFunc F) → ZMod l) (hf : f ∈ AdditiveFunctionsSubmodule p c l yF) :
    CharacterPullbackMap K'' th (TwistedConjugationOperator om io epF yF gaF f) = TwistedConjugationOperator om io epU yU gaU (CharacterPullbackMap K'' th f) := by
  funext g
  rw [characterPullbackMap_apply, Ph_apply_eq_chi_mul_conj, hchi]
  show chi om io epU yU gaU * _ = chi om io epU yU gaU * f (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' (gaU * g * gaU⁻¹))))
  congr 1
  apply hf.2.2
  intro x hx
  set sa := th (RestrictScalarsGaloisHom₂ K'' gaU)
  set sg := th (RestrictScalarsGaloisHom₂ K'' g)
  have hinv : gaF⁻¹ x = ((sa⁻¹ ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) := by
    have e := hga (sa⁻¹ ⟨x, hx⟩)
    rw [show sa (sa⁻¹ ⟨x, hx⟩) = ⟨x, hx⟩ from sa.apply_symm_apply _] at e
    calc gaF⁻¹ x = gaF⁻¹ (gaF ((sa⁻¹ ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F))) := by rw [e]
      _ = ((sa⁻¹ ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) := gaF.symm_apply_apply _
  have a2 := liftNormalToClosure_apply sg (sa⁻¹ ⟨x, hx⟩)
  have a3 := hga (sg (sa⁻¹ ⟨x, hx⟩))
  simp only [map_mul, map_inv, AlgEquiv.mul_apply]
  have a4 : LiftNormalToClosure (sa * sg * sa⁻¹) x = (((sa * sg * sa⁻¹) ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) :=
    liftNormalToClosure_apply _ ⟨x, hx⟩
  rw [hinv, a2, a3, a4]
  rfl

theorem eq_zero_of_characterPullbackMap_eq_zero (hl : l.Prime) (yF : Cl (RatFunc F)) (f : GK (RatFunc F) → ZMod l)
    (hf : f ∈ AdditiveFunctionsSubmodule p c l yF) (M : ℕ) (hM : M < l)
    (hidx : ∀ h : GK (RatFunc F), FixesGeneratorAndConstants p yF h → ∃ e : ℕ, 1 ≤ e ∧ e ≤ M ∧
      ∃ u : Cl K' ≃ₐ[K''] Cl K', ∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, (h ^ e) x = LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' u)) x)
    (h0 : CharacterPullbackMap K'' th f = 0) : f = 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨h1, h2, h3⟩ := hf
  have hf0 : f 1 = 0 := by
    have := h2 1 1 (fixesGeneratorAndConstants_one _) (fixesGeneratorAndConstants_one _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  have hpow : ∀ h, FixesGeneratorAndConstants p yF h → ∀ k : ℕ, f (h ^ k) = k • f h := by
    intro h hh k
    induction k with
    | zero => rw [pow_zero, hf0, zero_smul]
    | succ k ih => rw [pow_succ, h2 _ _ (fixesGeneratorAndConstants_pow hh k) hh, ih, succ_nsmul]
  funext h
  by_cases hh : FixesGeneratorAndConstants p yF h
  · obtain ⟨e, he1, heM, u, hu⟩ := hidx h hh
    have hz : f (h ^ e) = 0 := by
      rw [h3 _ _ hu, ← characterPullbackMap_apply K'' th f u, h0]
      rfl
    rw [hpow h hh e, nsmul_eq_mul] at hz
    have hne : (e : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    exact (mul_eq_zero.1 hz).resolve_left hne
  · exact h1 h hh

end

end LFunctionModPrime
end G
end PadicSections
