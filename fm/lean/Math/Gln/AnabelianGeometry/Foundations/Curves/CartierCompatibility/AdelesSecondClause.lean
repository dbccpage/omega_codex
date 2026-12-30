import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.AdelesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem frobeniusCartierPairing_of_cartier (hCa : CartierOperatorStatement) : FrobeniusCartierPairing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ ξ h
  have := Fact.mk hp
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hc := hCa p K k Ω hp hU C hC Δ
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_mapRange_index (fun V => by rw [zero_mul, residue_zero₂ hp hU hC Δ])]
  unfold Finsupp.sum
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun V _ => ?_
  show Δ.rs V (ξ V ^ p * h) = Δ.rs V (ξ V * Δ.CartierOperator p h) ^ p
  rw [← (hc.2.2.2.2.2.2 V (ξ V ^ p * h)).1, hc.2.1.2.1]

end PadicSections.G.Mv
