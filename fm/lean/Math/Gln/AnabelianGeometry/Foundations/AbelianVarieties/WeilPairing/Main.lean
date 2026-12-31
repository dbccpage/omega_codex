import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.TranslationCommutator
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.Nondegenerate

noncomputable section

namespace PadicSections.G.WeilPairingProperties

open PadicSections.G.ThetaVarieties PadicSections.G.WeilPairingBilinear PadicSections.G.WeilPairingGaloisEquivariance PadicSections.G.WeilPairingNondegenerate₂

theorem s2_of (h0c : S0c) (hDv : Dv) : ThetaFunctionThirdStatement → S2 := by
  intro hDs p K k Ω _ _ _ _ _ _ _ hp hU h T hT n hn
  exact ⟨fun A A' B hA hA' hB => ⟨weilPairing_add_left hA hA' hB, weilPairing_add_right₂ hA hA' hB⟩,
    fun A B hA hB => weilPairing_eq_one_of_mem_lattice hT hA hB, fun A B hA hB => weilPairing_pow_eq_one hT hA hB,
    fun A _ => weilPairing_self n A, fun σ A B hA hB => weilPairing_galois_equivariant hp hT σ hA hB,
    fun m A B _ hB => weilPairing_mul_level m n hB,
    fun A hA hAB => weilPairing_nondegenerate₂ hp hU hT h0c hDv hDs hn hA (fun B hB => hAB B hB),
    ⟨-1, fun A B f hA hB => tr_comm n hA hB f⟩⟩

end PadicSections.G.WeilPairingProperties
