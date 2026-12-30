import Gln.AnabelianGeometry.Foundations.Valuations.Places.Main
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ConstantsUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Main
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Structure
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.FixedElements

noncomputable section

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData AffineCurveCorrespondences

theorem pc_holds₂ : PlacesBasicProperties := by
  have hT0 : DecompositionGroupBasics := decompositionGroupBasics_holds
  intro p l _ _ hpl ka K _ _ _ _ _ hK
  intro X w hfd hw
  haveI : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨h1, h2, h3, -, h5⟩ := hT0 p l hpl ka K hK w hw
  have hconj : ∀ w₁ : ValuationSubring (HE.Cl K), w₁ ≠ ⊤ → ∀ (M : IntermediateField K (HE.Cl K)) w₂,
      (∀ z ∈ M, z ∈ w₁ ↔ z ∈ w₂) → ∃ τ ∈ M.fixingSubgroup, HE.act τ w₂ = w₁ :=
    fun w₁ hw₁ => (hT0 p l hpl ka K hK w₁ hw₁).1
  have hagr : ∀ w₁ w₂ : ValuationSubring (HE.Cl K), w₁.comap (algebraMap X.F (HE.Cl K)) =
      w₂.comap (algebraMap X.F (HE.Cl K)) → ∀ z ∈ X.F, z ∈ w₁ ↔ z ∈ w₂ := fun w₁ w₂ h z hz =>
    SetLike.ext_iff.mp h ⟨z, hz⟩
  obtain ⟨⟨u, hu⟩, hu2⟩ := h5 X.F hfd
  set v := w.comap (algebraMap X.F (HE.Cl K)) with hvd
  have hv : v ≠ ⊤ := by
    intro htop
    have hi : (⟨u⁻¹, X.F.inv_mem hu.1⟩ : X.F) ∈ v := by rw [htop]; exact ValuationSubring.mem_top _
    have hlt := hu.2.2.1
    rw [valuation_lt_one_iff_inv_not_mem _ hu.2.1] at hlt
    exact hlt hi
  refine ⟨exists_residue_section_onto_constants w h3, ?_, inertia_and_frobenius_on_constants w h3 h2, ⟨u, hu.1, hu, hu2 u hu⟩, ?_, ?_⟩
  · obtain ⟨hfin, w₀, hw₀, g, hg1, hg2⟩ := exists_place_over_and_frobenius_element p hK X hfd v hv
    obtain ⟨τ, hτ, hact⟩ := h1 X.F w₀ (hagr w w₀ hw₀.symm)
    haveI := hfin
    haveI : CharP X.F p := charP_of_injective_algebraMap (algebraMap K X.F).injective p
    have hRc : CharP (IsLocalRing.ResidueField v) p := by
      rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
      have h0 : (p : v) = 0 := by
        apply Subtype.ext
        push_cast
        exact CharP.cast_eq_zero X.F p
      rw [← map_natCast (IsLocalRing.residue v), h0, map_zero]
    letI := Fintype.ofFinite (IsLocalRing.ResidueField v)
    obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField v) p
    have hN : Nat.card (IsLocalRing.ResidueField v) = p ^ (n : ℕ) := by
      rw [Nat.card_eq_fintype_card, hn]
    have hc := frobenius_congr_conj_act (τ := τ) hg1 hg2
    rw [hact, hN] at hc
    refine ⟨τ * g.1 * τ⁻¹, X.G.mul_mem (X.G.mul_mem hτ g.2) (X.G.inv_mem hτ), n, n.pos, hc.1, hc.2⟩
  · intro w' hw'
    obtain ⟨τ, hτ, hact⟩ := h1 X.F w' (hagr w w' hw'.symm)
    refine ⟨τ⁻¹, X.G.inv_mem hτ, ?_⟩
    rw [← hact, act_inv_act₂]
  · obtain ⟨F, _, _, _, _, hF⟩ := finiteExtensionIsFunctionField_holds p ka K hK X.F hfd
    exact finite_geometric_orbits_over_place X F hF w hu.1 hu.2.1 hu.2.2.1 hconj

theorem ow_holds : OrdinaryCriterionOnMatrix := placesReductionOne_holds RamifiedWittVectors.W1_holds (RamifiedWittVectors.wittDigitFirstReduction_holds RamifiedWittVectors.W1_holds) pc_holds₂

end FermatCoverSystems
end G
end PadicSections
