import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem adm_main_atEveryPrime : AbsoluteGrothendieck.CharacterOnH2FromWeights.InertiaStableLineFixedAtEveryPrime p := by
  intro _ G η c hG hc0 h
  have hc : ∀ σ : G, galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c = padicIntToPadicComplex₃ (η σ) * c := fun σ => by
    rw [padicIntToPadicComplex_eq_algebraMap]
    exact h σ σ.2
  have hinj : ∀ a b : ℤ_[p], padicIntToPadicComplex₃ a * c = padicIntToPadicComplex₃ b * c → a = b := fun a b hab => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_padicIntToPadicComplex, map_sub, mul_right_cancel₀ hc0 hab, sub_self,
      norm_zero]
  have hfix : ∀ (σ : padicAbsGaloisGroup p) (a : ℤ_[p]), galoisExtendCompletion σ (padicIntToPadicComplex₃ a) = padicIntToPadicComplex₃ a := fun σ a => by
    rw [padicIntToPadicComplex_eq_algebraMap]
    exact padicAbsGalois_smul_algebraMap σ _
  let η0 : G →* ℤ_[p] :=
    { toFun := fun σ => η σ
      map_one' := hinj _ _ (by
        rw [← hc 1, map_one, one_mul]
        exact (instMulSemiringActionAbsGaloisPadicComplex (p := p)).one_smul c)
      map_mul' := fun σ τ => hinj _ _ (by
        rw [← hc (σ * τ), show galoisExtendCompletion (((σ * τ : G) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c =
          galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (galoisExtendCompletion ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c) from
            (instMulSemiringActionAbsGaloisPadicComplex (p := p)).mul_smul _ _ c, hc τ, map_mul, hfix, hc σ, map_mul]
        ring) }
  refine ⟨(adm_B η0 ((p : ℤ_[p]) ^ 3)).map G.subtype,
    adm_open (η := η0) hG hc0 hc (pow_ne_zero 3 PadicInt.prime_p.ne_zero), G.map_subtype_le _, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact adm_top (η := η0) hG hc0 hc σ hσ

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
