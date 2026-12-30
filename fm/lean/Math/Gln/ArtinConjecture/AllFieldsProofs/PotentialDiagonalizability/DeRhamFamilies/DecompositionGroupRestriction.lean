import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedDeRhamCriterion
variable {p : ℕ} [Fact p.Prime]

theorem res_onto {j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p} {P : Ideal CharactersWithLocalConditions.Zb} (hj : PadicHodge.Ind j P) {k : CharactersWithLocalConditions.Fld} {g : CharactersWithLocalConditions.G}
    (hg : g ∈ AutomorphyLiftingStatement.loc k P) : ∃ s ∈ PadicHodge.localGaloisComap j k P, PadicHodge.res j s = g := by
  have hr := (PadicHodge.res_homeo hj).2
  have hd : g ∈ (PadicHodge.res j).range := by rw [hr]; exact hg.1
  obtain ⟨s, hs⟩ := hd
  exact ⟨s, by show PadicHodge.res j s ∈ AutomorphyLiftingStatement.loc k P; rw [hs]; exact hg, hs⟩

theorem res_nhds {j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p} {P : Ideal CharactersWithLocalConditions.Zb} (hj : PadicHodge.Ind j P) {k : CharactersWithLocalConditions.Fld}
    (U : Subgroup (PadicHodge.Γ p)) (hU : IsOpen (U : Set (PadicHodge.Γ p))) :
    ∃ V ∈ nhds (1 : CharactersWithLocalConditions.G), ∀ g ∈ V, g ∈ AutomorphyLiftingStatement.loc k P → ∃ s ∈ PadicHodge.localGaloisComap j k P, s ∈ U ∧ PadicHodge.res j s = g := by
  obtain ⟨V, hV, hVU⟩ := ((PadicHodge.res_homeo hj).1.isInducing.isOpen_iff).1 hU
  refine ⟨V, hV.mem_nhds ?_, fun g hgV hg => ?_⟩
  · have h1 : (1 : PadicHodge.Γ p) ∈ (PadicHodge.res j) ⁻¹' V := by rw [hVU]; exact U.one_mem
    simpa using h1
  · obtain ⟨s, hs, rfl⟩ := res_onto hj hg
    have : s ∈ (PadicHodge.res j) ⁻¹' V := hgV
    rw [hVU] at this
    exact ⟨s, hs, this, rfl⟩

end ArtinAllFieldsProofs.ClosedDeRhamCriterion
