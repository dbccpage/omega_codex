import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.DiagonalUnramifiedParameters
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSplitting
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem over_iff₂ {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) (w' : RamanujanSelberg.Pl L) (w : RamanujanSelberg.Pl K) :
    letI := ArtinGaloisProofs.F8B_loc.alg h
    PlaceLiesAbove w' w ↔ w'.under (𝓞 K) = w := by
  letI := ArtinGaloisProofs.F8B_loc.alg h
  exact ⟨fun hh => HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver h hh), fun e => e ▸ ArtinGaloisProofs.F8B_loc.liesOver_under₄ h w'⟩

theorem wkInd : ArtinGalois.Fam.InductionLocalCompatibility.WeakInductionComparison := by
  intro K L _ _ h n hn χ hχ φ hφ
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro hfd hrk hSχ hSφ hAI
  refine ⟨hSχ, fun _ => rfl, ?_, ?_⟩
  · show (∑ _i : Fin 1, n) = 1 * Module.finrank K L
    rw [Fin.sum_univ_one, one_mul, hrk]
  filter_upwards [hAI, hSφ] with v hv hv2
  intro b hb
  obtain ⟨a, ha⟩ := hv2
  have e := hv b (fun w => w.asIdeal.inertiaDeg (𝓞 K)) a (fun w hw => by
    have hu : w.under (𝓞 K) = v := (over_iff₂ h w v).1 hw
    refine ⟨⟨hw, ?_⟩, (hb w hu).2⟩
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨(ArtinGaloisProofs.F8B_loc.under_of_liesOver h hw).symm⟩
    exact (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 L) v.asIdeal w.asIdeal).symm) ha
  simp only [over_iff₂ h] at e
  refine ⟨fun _ => a, fun _ => ha, ?_⟩
  show _ = ∑ i : Fin 1, a.map fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-(0:ℝ)) : ℝ) : ℂ)
  rw [← e, Fin.sum_univ_one]
  simp

theorem weil_eq_one_of_deg_ne_neg_one {x : LocalCorrespondence.LF} (h : ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ ≠ -1) (w : x.W) : w = 1 := by
  have hS : ∀ g ∈ {w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ |
      w.2 = .ofAdd 1 ∧ ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1 ζ = ζ ^ x.q}, g = 1 := by
    intro g hg
    have hgW : g ∈ x.W := Subgroup.subset_closure hg
    exact absurd (show LocalCorrespondence.LF.deg (⟨g, hgW⟩⁻¹ : x.W) = -1 by simp [LocalCorrespondence.LF.deg, hg.1]) (h _)
  have h1 : x.W ≤ ⊥ := (Subgroup.closure_le _).2 fun g hg => Subgroup.mem_bot.2 (hS g hg)
  exact Subtype.ext (Subgroup.mem_bot.1 (h1 w.2))

theorem unrSplit : ArtinGalois.Fam.InductionLocalCompatibility.UnrSplit := by
  intro x n V hV
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℂˣ, ArtinGaloisProofs.OldFormDetection.Diag V z := by
    by_cases h : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1
    · exact ArtinGaloisProofs.OldFormDetection.diag_of_unr hV h.choose_spec
    · refine ⟨fun _ => 1, hV.1, 1, fun w => ?_⟩
      simp [weil_eq_one_of_deg_ne_neg_one (fun Φ hΦ => h ⟨Φ, hΦ⟩) w]
  exact ⟨_, ArtinGaloisProofs.OldFormDetection.diag_sum hz, fun j => ArtinGaloisProofs.OldFormDetection.unramifiedCharWD_unr _,
    fun Φ _ => ArtinGaloisProofs.InductionLocalCompatibility.charpoly_sum (ArtinGaloisProofs.OldFormDetection.diag_sum hz) Φ⟩

end ArtinGaloisProofs.UnramifiedSplitting
