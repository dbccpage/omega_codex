import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]
theorem unif_eq {W : HPlace κ L} {s s' : L} (h : IsUnif W s) (h' : IsUnif W s') :
    W.1.valuation s = W.1.valuation s' := le_antisymm (h'.2 s h.1) (h.2 s' h'.1)
variable [IsAlgClosed κ] (hF : IsFunField κ L)
include hF
theorem val_ex (W : HPlace κ L) {f : L} (hf : f ∈ W.1) : ∃ c, Val W f c :=
  Q.DeL.exists_value_of_deg_one W ((PadicSections.V.CBaseT_base κ L hF).2.2.2.2.2.1 W) hf
theorem unif_ex (W : HPlace κ L) : ∃ s, IsUnif W s := (PadicSections.V.CBaseT_base κ L hF).2.1 W
theorem disc (W : HPlace κ L) {f : L} (hf : f ≠ 0) : ∃ k : ℤ, ∀ s, IsUnif W s → W.1.valuation f = W.1.valuation s ^ k := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base κ L hF).2.2.1 f hf
  exact ⟨D W, fun s hs => hD W s hs⟩
theorem finite_valuation_ne_one₂ {f : L} (hf : f ≠ 0) : {W : HPlace κ L | W.1.valuation f ≠ 1}.Finite := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base κ L hF).2.2.1 f hf
  refine D.support.finite_toSet.subset ?_
  intro W hW
  obtain ⟨s, hs⟩ := (PadicSections.V.CBaseT_base κ L hF).2.1 W
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0; apply hW; rw [hD W s hs, h0, zpow_zero]
theorem ord_bd (W : HPlace κ L) {f : L} (hf : f ≠ 0) : ∃ m : ℕ, ∀ s, IsUnif W s → W.1.valuation s ^ m ≤ W.1.valuation f := by
  obtain ⟨s0, hs0⟩ := unif_ex hF W
  obtain ⟨k, hk⟩ := disc hF W hf
  have h0 : 0 < W.1.valuation s0 := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs0)
  refine ⟨k.toNat, fun s hs => ?_⟩
  rw [hk s hs, unif_eq hs hs0, ← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ h0 hs0.1.le (Int.self_le_toNat k)
end P
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
