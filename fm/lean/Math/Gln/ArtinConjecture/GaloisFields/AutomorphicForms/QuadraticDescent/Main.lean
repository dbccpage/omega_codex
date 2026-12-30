import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedDescent

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine)
open ArtinGalois.Fam ArtinGalois.Fam.DescentsExistUnique

theorem desc [CanP] (hI : AutomorphicInputs) (Hi1 : CyclicInductionCuspFormExists) (Hdet : InducedDeterminantIsHeckeCharacter) : QuadraticDescentExists := by
  intro B D A η hη K _ hK
  by_cases h1 : ∀ g ∈ Gal K, A.ω g = 1
  · exact Hi1 B D A η hη K hK h1
  push Not at h1
  obtain ⟨s, hs, hs1⟩ := h1
  obtain ⟨K2, _, hK2, hc, mem⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_quad A hK hs ((A.ωpm s).resolve_left hs1)
  obtain ⟨φ2, g2⟩ := Hi1 B D A η hη K2 hK2 fun g hg => ((mem g).1 hg).2
  have hkF : D.kF ≤ K := hK.1.1
  obtain ⟨Δ, d1⟩ := Hdet B D A η hη K hkF
  obtain ⟨Δ2, d2⟩ := Hdet B D A η hη K2 (hkF.trans hc.1)
  obtain ⟨φ, cφ, hb, hdet⟩ := descend A hI hη hK hK2 hc mem hs hs1 g2 d1 d2
  have hpow : ∀ g ∈ Gal K, g ^ 2 ∈ Gal K2 := fun g hg => (mem _).2 ⟨pow_mem hg 2, omega_sq A hK hg⟩
  have hsK : s ∉ Gal K2 := fun x => hs1 ((mem s).1 x).2
  have := ArtinGaloisProofs.DescentsExistUnique.tc A hK
  have hloc := ((hI.loc K K2 hc.1 2 s (ArtinGaloisProofs.DescentsExistUnique.omegaCharacter A hK) Nat.prime_two hc hs hsK
    (fun g => by rw [ArtinGaloisProofs.DescentsExistUnique.omegaCharacter_eq_one, mem]; exact ⟨fun x => ⟨g.2, x⟩, fun x => x.2⟩) D.N).1 φ φ2 hb).1
  refine ⟨φ, cφ, fun w hp => ⟨?_, fun P f a hP hf ha => ?_⟩⟩
  · obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
    have := hP.1
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
    have hP' := ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := K2) P
    obtain ⟨hd, -, -⟩ := up A hK hK2 hc mem hP hP' hf
    have hp' : (B.p : 𝓞 K2) ∉ (ArtinGaloisProofs.DescentsExistUnique.plU K2 P).asIdeal := fun x => hp ((lies_p hP).2 ((lies_p hP').1 x))
    exact unr_down hI hc hN hb hP hP' (by split <;> norm_num) hd
      (fun Q hQ _ => ur A hK hK2 Q hQ) (g2.2 _ hp').1
  · have := hP.1
    have hP' := ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := K2) P
    obtain ⟨hd, F, o⟩ := up A hK hK2 hc mem hP hP' hf
    have hp' : (B.p : 𝓞 K2) ∉ (ArtinGaloisProofs.DescentsExistUnique.plU K2 P).asIdeal := fun x => hp ((lies_p hP).2 ((lies_p hP').1 x))
    refine ⟨?_, ?_⟩
    · have h := (d1.2 w hp).2 P f _ hP hf (hdet w a ha)
      rwa [Multiset.prod_singleton] at h
    · have h := ((g2.2 _ hp').2 P _ _ hP' F (hloc _ _ _ a hd ha)).2
      rw [if_pos o, pow_one, ← inv_pow] at h
      simpa only [pow_one, Multiset.map_id'] using h

end ArtinGaloisProofs.QuadraticDescentOffP

theorem ArtinGalois.Fam.DescentsExistUnique.quadraticDescentReduction_holds : ArtinGalois.Fam.DescentsExistUnique.QuadraticDescentReduction := by
  intro _ hI _ h1 hd
  exact ArtinGaloisProofs.QuadraticDescentOffP.desc hI h1 hd
