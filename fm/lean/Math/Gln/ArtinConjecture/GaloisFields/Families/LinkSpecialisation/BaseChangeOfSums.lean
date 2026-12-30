import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters

set_option autoImplicit false

open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

theorem inertiaDeg_of_residueCard_eq_pow {F K : DworkFamily.St.Fld} [NumberField F] [NumberField K] (h : F ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    {f : ℕ} (hf : GaloisComparison.qq K P = GaloisComparison.qq F P ^ f) :
    letI := ArtinGalois.alg h; (pl K P hP).asIdeal.inertiaDeg (𝓞 F) = f := by
  letI := ArtinGalois.alg h
  have : (pl K P hP).asIdeal.LiesOver (pl F P hP).asIdeal := ⟨by rw [← under_place₂ h hP]; rfl⟩
  have := (pl K P hP).isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (pl F P hP).asIdeal (pl K P hP).asIdeal
  exact Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ F P) (e.trans hf)

theorem bcSum (hbc : ArtinGalois.BEnd.InCycBC) : UnitarySumBaseChangeStep := by
  intro F K _ _ hFK hT hstep Sm hU hSph
  rcases hstep with rfl | ⟨e, he, hc⟩
  · refine ⟨Sm, hU, hSph, fun P hP a ha => ⟨1, (pow_one _).symm, fun w hw => ?_⟩⟩
    simpa using ha w hw
  · refine ⟨toIsobaricSum (bc hbc hT he hc (cls Sm hSph)), fun _ => rfl,
      fun i => ((bc hbc hT he hc (cls Sm hSph)).toList.get i).rep.2, fun P hP a ha => ?_⟩
    haveI := hP
    obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hc.1 P
    refine ⟨f, hf, fun w hw => ?_⟩
    letI := ArtinGalois.alg hc.1
    obtain rfl : w = pl K P hP := eq_place_of_asIdeal_eq hP hw
    have hv : (pl K P hP).under (𝓞 F) = pl F P hP := under_place₂ hc.1 hP
    obtain ⟨hG, hPv⟩ := good_and_param_class_of_sumSatake hU hSph (ha (pl F P hP) rfl)
    have hb := baseChange_param hbc hT he hc (cls Sm hSph) (pl K P hP) (by rw [hv]; exact hG)
    rw [hv, hPv, inertiaDeg_of_residueCard_eq_pow hc.1 hP hf] at hb
    rw [← hb.2]
    exact sumSatake_toIsobaricSum hb.1

end ArtinGaloisProofs.TamePointReduction
