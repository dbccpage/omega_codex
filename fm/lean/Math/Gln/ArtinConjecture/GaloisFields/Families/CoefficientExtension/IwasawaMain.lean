import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.IwasawaLimit
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaLimitEvaluation
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints
open ArtinSoluble ArtinSoluble.Iwasawa
variable {B : Base} {D : Datum B} {c : Coef B} [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] [ArtinSoluble.PComplete B.p c.O]

theorem norm_le_one_of_isCh (hl : ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O)) {m : ℕ}
    (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (x : WeightIwasawaAlgebra D c →+* DworkFamily.St.Ql B.p) (hx : IsFiniteOrderCharacterPoint x) (a : WeightIwasawaAlgebra D c) :
    ‖x a‖ ≤ 1 := by
  obtain ⟨U, hU, he⟩ := exists_level_eq_evalLevel_of_isCh hl b hx
  rw [he a]
  exact eval_norm_le U (coefficientInclusion₂ c) (chr x) hU (fun o => sub_le o) (norm_chr_eq_one hx) _

theorem norm_le_one_of_isUnramifiedLinearExtension [ArtinSoluble.PComplete B.p c.Br] (hl : ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O)) {m : ℕ}
    (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (x : WeightIwasawaAlgebra D c →+* DworkFamily.St.Ql B.p) (hx : IsFiniteOrderCharacterPoint x)
    (φ : ArtinSoluble.Iwasawa c.Br (WeightGroup D) →+* ℂ_[B.p]) (hφ : IsUnramifiedLinearExtension x φ) (r : ArtinSoluble.Iwasawa c.Br (WeightGroup D)) : ‖φ r‖ ≤ 1 := by
  obtain ⟨U, hU, -⟩ := exists_level_eq_evalLevel_of_isCh hl b hx
  exact (congrArg norm (eq_evalLevel_of_isUnramifiedLinearExtension hU hφ r)).le.trans (eval_norm_le U (fB c) (chC (chr x)) (chC_one hU)
    (fun o => ArtinGaloisProofs.UnramifiedCoeffCharacters.norm_breve_le_one o) (fun g => (PadicComplex.norm_extends _ _).trans (norm_chr_eq_one hx g)) _)

theorem hasLim_of_isCh_of_ultralimit (hl : ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O)) {m : ℕ}
    (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (x : WeightIwasawaAlgebra D c →+* DworkFamily.St.Ql B.p) (hx : IsFiniteOrderCharacterPoint x)
    (a : ℕ → WeightIwasawaAlgebra D c) (a' : WeightIwasawaAlgebra D c) (h : IsIwasawaUltralimit B.p a a') :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p] (x (a n))) (cstQ B.p (x a')) :=
  (exists_level_eq_evalLevel_of_isCh hl b hx).elim fun U h1 => h1.elim fun hU he => hasLim_apply_of_iwasawaUltralimit (c := c) hU he (norm_le_one_of_isCh hl b x hx) h

end ArtinGaloisProofs.IwasawaLimitEvaluation

open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints ArtinGaloisProofs.IwasawaLimitEvaluation in
theorem ArtinGalois.Fam.UnramifiedIwasawaPoints.iwasawaPointExtension_holds : ArtinGalois.Fam.UnramifiedIwasawaPoints.IwasawaPointExtensionForall := by
  unfold ArtinGalois.Fam.UnramifiedIwasawaPoints.IwasawaPointExtensionForall ArtinGalois.Fam.UnramifiedIwasawaPoints.PIw
  intro _ hO hS B D c
  obtain ⟨m, ⟨b⟩⟩ := (hS B D c).1
  have := ArtinGaloisProofs.EisensteinLimitFiniteness.isFiniteZpModule_Wg b
  have hr := rings hO c
  have i1 := hr.1
  have i2 := hr.2.1
  have i3 := hr.2.2.1
  have hl := hr.2.2.2
  refine ⟨norm_le_one_of_isCh hl b, fun x hx => ?_, fun x hx => ?_, norm_le_one_of_isUnramifiedLinearExtension hl b, fun a a' h x hx => ?_, lim_main hl b⟩
  · obtain ⟨U, hU, he⟩ := exists_level_eq_evalLevel_of_isCh hl b hx
    exact exists_isUnramifiedLinearExtension hU he
  · obtain ⟨U, hU, he⟩ := exists_level_eq_evalLevel_of_isCh hl b hx
    exact exists_extension_of_evalLevel hU he
  · exact hasLim_of_isCh_of_ultralimit hl b x hx a a' h
