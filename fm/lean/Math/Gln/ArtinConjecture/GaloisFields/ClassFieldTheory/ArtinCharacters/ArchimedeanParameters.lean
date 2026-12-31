import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.GaloisCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F] {ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ}

theorem parC_eq_trivial_of_isArtin (hρ : ArtinGalois.Aut.ArtinRep F ρ) {η : AutomorphicRepresentationsGL.Hecke F} (a : AutomorphicRepresentationsGL.IsArt (chi ρ hρ) η) (w : AutomorphicRepresentationsGL.CP F) :
    η.cusp.parC w = {((0 : ℤ), (0 : ℂ))} := by
  refine AutomorphicRepresentationsGL.Hecke.complexParam_cusp_eq LocalCoefficients.locInf η w 0 0 fun z => ?_
  have e : η.co w z = η.χ ((1, Pi.mulSingle w z), 1) := rfl
  rw [e, a, (WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F (chi_cont hρ)).2]
  simp [AutomorphicRepresentationsGL.chC]

theorem parR_eq (hρ : ArtinGalois.Aut.ArtinRep F ρ) {η : AutomorphicRepresentationsGL.Hecke F} (a : AutomorphicRepresentationsGL.IsArt (chi ρ hρ) η) (w : AutomorphicRepresentationsGL.RP F) :
    ∃ e : Bool, η.cusp.parR w = {(Sum.inl (e, 0), 0)} ∧
      ∀ c : ↥(CharactersWithLocalConditions.Gal F), WeilDeligneTheory.IsConjAt F w.1 c → ((chi ρ hρ c : ℂˣ) : ℂ) = (-1) ^ e.toNat := by
  obtain ⟨c0, h0⟩ := AutomorphicRepresentationsGL.exists_conjAt F w.1
  have m0 := AutomorphicRepresentationsGL.conjAt_mem w.2 h0
  obtain ⟨r1, r2⟩ := AutomorphicRepresentationsGL.IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity (chi_cont hρ) a w
  have sq : chi ρ hρ ⟨c0, m0⟩ * chi ρ hρ ⟨c0, m0⟩ = 1 := by
    rw [← map_mul]
    have : (⟨c0, m0⟩ * ⟨c0, m0⟩ : ↥(CharactersWithLocalConditions.Gal F)) = 1 := Subtype.ext (WeilDeligneTheory.F.conj_sq h0)
    rw [this, map_one]
  have sq' : ((chi ρ hρ ⟨c0, m0⟩ : ℂˣ) : ℂ) * (chi ρ hρ ⟨c0, m0⟩ : ℂˣ) = 1 := by
    rw [← Units.val_mul, sq, Units.val_one]
  have pm : ((chi ρ hρ ⟨c0, m0⟩ : ℂˣ) : ℂ) = 1 ∨ ((chi ρ hρ ⟨c0, m0⟩ : ℂˣ) : ℂ) = -1 := mul_self_eq_one_iff.1 sq'
  let e : Bool := decide (((chi ρ hρ ⟨c0, m0⟩ : ℂˣ) : ℂ) = -1)
  have he : ((chi ρ hρ ⟨c0, m0⟩ : ℂˣ) : ℂ) = (-1) ^ e.toNat := by
    have n1 : (1 : ℂ) ≠ -1 := by norm_num
    rcases pm with h | h <;> simp [e, h, n1]
  have all : ∀ c : ↥(CharactersWithLocalConditions.Gal F), WeilDeligneTheory.IsConjAt F w.1 c → ((chi ρ hρ c : ℂˣ) : ℂ) = (-1) ^ e.toNat := fun c hc => by
    rw [← he, ← r1 c hc, r1 ⟨c0, m0⟩ h0]
  refine ⟨e, AutomorphicRepresentationsGL.Hecke.parR_cusp LocalCoefficients.locInf η w e 0 0 fun y => ?_, all⟩
  rcases y.ne_zero.lt_or_gt with h | h
  · have ey : y = -1 * -y := by simp
    rw [ey, map_mul, r1 ⟨c0, m0⟩ h0, r2 (-y) (by simpa using h), mul_one, he]
    simp [AutomorphicRepresentationsGL.chR, sign_neg h]
  · have hs : SignType.sign (y : ℝ) = 1 := sign_pos h
    rw [r2 y h]
    simp [AutomorphicRepresentationsGL.chR, hs]

end ArtinGaloisProofs.ClassFieldTheoryCharacters
