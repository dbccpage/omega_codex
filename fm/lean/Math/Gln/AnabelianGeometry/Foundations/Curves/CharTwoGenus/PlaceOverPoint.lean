import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Lemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem transcendental_inv_sub_algebraMap₂ {z : Y} (hz : Transcendental K z) (α : K) :
    Transcendental K (z - algebraMap K Y α)⁻¹ := by
  rw [Transcendental, IsAlgebraic.inv_iff]
  intro h
  apply hz
  have := (h.isIntegral.add (isIntegral_algebraMap (R := K) (x := α))).isAlgebraic
  simpa using this

theorem exists_place_valuation_sub_algebraMap_lt_one [IsAlgClosed K] (hF : IsFunField K Y) {z : Y} (hz : Transcendental K z)
    (α : K) : ∃ V : HPlace K Y, V.1.valuation (z - algebraMap K Y α) < 1 := by
  classical
  set w := z - algebraMap K Y α with hw
  have hwt := transcendental_inv_sub_algebraMap₂ hz α
  obtain ⟨⟨D, hD⟩, hall⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds K Y hF w⁻¹ hwt
  obtain ⟨hfd, hrk⟩ := hall D hD
  have hpos : 0 < Module.finrank (IntermediateField.adjoin K ({w⁻¹} : Set Y)) Y :=
    Module.finrank_pos
  obtain ⟨-, hunif, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base K Y hF
  have hE : ∃ V, PadicSections.O.DivisorPolePart₂ D V ≠ 0 := by
    by_contra h
    push Not at h
    have : PadicSections.O.DivisorPolePart₂ D = 0 := Finsupp.ext h
    rw [this] at hrk
    simp [HDiv.deg] at hrk
    omega
  obtain ⟨V, hV⟩ := hE
  have hneg : D V < 0 := by
    have e : PadicSections.O.DivisorPolePart₂ D V = max (-(D V)) 0 := Finsupp.mapRange_apply
    rw [e] at hV
    by_contra h
    apply hV
    simp only [max_eq_right_iff]
    omega
  obtain ⟨t, ht⟩ := hunif V
  have ht0 := Voc_unif_ne_zero V ht
  have hv : V.1.valuation w⁻¹ = V.1.valuation t ^ D V := hD V t ht
  have h1 : 1 < V.1.valuation w⁻¹ := by
    rw [hv]
    have h1 : V.1.valuation t ^ (0 : ℤ) < V.1.valuation t ^ D V := by
      by_contra hc
      have := le_of_zpow_le_zpow_of_lt_one₃ ht0 ht.1 (not_lt.1 hc)
      omega
    simpa using h1
  refine ⟨V, ?_⟩
  rw [map_inv₀] at h1
  exact (one_lt_inv₀ (zero_lt_iff.2 (by
    intro h0; rw [h0, inv_zero] at h1; exact absurd h1 (not_lt.2 zero_le)))).1 h1

end G
end PadicSections
