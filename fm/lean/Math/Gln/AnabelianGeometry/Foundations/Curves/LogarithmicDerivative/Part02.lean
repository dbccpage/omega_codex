import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Part22
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem localTermAdditive_holds : LocalTermAdditive := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ x h hD hδ hx hK hh V γ₁ γ₂ h1 h2 h10 h20
  unfold LocalPlaceTerm
  rw [← residue_add₂ hp hU hC Δ V]
  congr 1
  have hm := ((hδ.1 γ₁ h1 γ₂ h2).2.2)
  rw [hm, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem localTermDependsOnOrder_holds : LocalTermDependsOnOrder := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ x h hD hδ hx hK hh V γ₁ γ₂ h1 h2 h10 h20 hv
  set u := γ₂ / γ₁ with hu
  have huL : u ∈ C.FunctionSubfieldOver L := Subfield.div_mem _ h2 h1
  have hu0 : u ≠ 0 := div_ne_zero h20 h10
  have hv1 : V.1.valuation γ₁ ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have huv : V.1.valuation u = 1 := by rw [hu, map_div₀, hv, div_self (hv ▸ hv1)]
  have huV : u ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 huv.le
  have hiV : u⁻¹ ∈ V.1 :=
    (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, huv, inv_one])
  have e : γ₂ = γ₁ * u := by rw [hu]; field_simp
  rw [e, localTermAdditive_holds p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh V γ₁ u h1 huL h10 hu0]
  suffices LocalPlaceTerm Δ δ x h V u = 0 by rw [this, add_zero]
  unfold LocalPlaceTerm
  have hk := hK V u huL huV
  have e2 : (δ u - (Finsupp.single C.inf x) V * Δ.dr u) / u * h =
      ((δ u - (Finsupp.single C.inf x) V * Δ.dr u) * u⁻¹) * h := by rw [div_eq_mul_inv]
  rw [e2]
  exact PadicSections.G.Mv.RegularDifferentialsPart22.regularDifferentials_lemma2 hp hU hC Δ (ValuationSubring.mul_mem _ _ _ hk hiV) hh

end PadicSections.G.Mv
