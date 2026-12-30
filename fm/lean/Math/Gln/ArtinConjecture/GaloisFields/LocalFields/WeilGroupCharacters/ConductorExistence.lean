import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CharacterConductorExistence
open LocalCorrespondence

theorem congr_zero {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {y : LocalCorrespondence.LF} (ϖ : y.Kˣ) {w : y.W} (hd : LocalCorrespondence.LF.deg w = 0) :
    ArtinGalois.EllipticPrimeRank.Congr y ϖ 0 (a y w : y.K) := by
  have h1 : ‖(a y w : y.K)‖ = 1 := by rw [(ha y).2.1, hd]; simp
  unfold ArtinGalois.EllipticPrimeRank.Congr
  rw [pow_zero, norm_one, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp [h1]

end ArtinGaloisProofs.CharacterConductorExistence

theorem ArtinGalois.EllipticWhittakerLocal.e6CondEx_holds : ArtinGalois.EllipticWhittakerLocal.E6CondEx := by
  unfold ArtinGalois.EllipticWhittakerLocal.E6CondEx
  intro hO a εf rr hL y χ ϖ hϖ hR
  have hex := hO a εf rr hL y χ ϖ hϖ
  obtain ⟨w0, hd0, hw0⟩ := hR
  have hf : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · have hs := Nat.find_spec hex
      rw [h] at hs
      exact absurd (hs w0 (ArtinGaloisProofs.CharacterConductorExistence.congr_zero hL.1 ϖ hd0) hd0) hw0
    · exact h
  refine ⟨Nat.find hex, hf, Nat.find_spec hex, ?_⟩
  have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  push_neg at hm
  exact hm
