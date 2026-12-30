import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.LocalNormalization
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace DiscParameterValuation
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem small {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (c : K)
    (h : V.1.valuation (algebraMap K L c) < 1) : c = 0 := by
  by_contra hc
  rw [DiscFunctionNormalization.cval V c hc] at h
  exact lt_irrefl _ h
theorem ovr (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1))
    (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P (X.w j)) : ∃ c : Ω, ‖b.j c‖ < 1 ∧ P = Q j c := by
  have hch : M.ch (X.w j) = M.t⁻¹ := by
    unfold GaussModel.ch
    rw [if_neg]
    exact (X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  have hta : X.ta j ∈ IntegralOverChart b (M.ch (X.w j)) := hch ▸ (X.pl.2.2.2 j).2.1
  obtain ⟨c, hc1, hc2⟩ := hP (X.ta j) hta
  have hu := ((X.pl.2.2.2 j).2.2.1).1
  have hr : b.r c = 0 := by
    apply small (X.w j).2
    have e : algebraMap κ (M.Fb (X.w j).1) (b.r c) = M.red (X.w j).1 (X.ta j) -
        (M.red (X.w j).1 (X.ta j) - algebraMap κ (M.Fb (X.w j).1) (b.r c)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hc2)
  have hnu : ¬ IsUnit c := fun h => by
    have := h.map b.r
    rw [hr] at this
    exact not_isUnit_zero this
  have hlt : ‖b.j c‖ < 1 := by
    by_contra hge
    have hle : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2
    have h1 : ‖b.j c‖ = 1 := le_antisymm hle (not_lt.1 hge)
    have hc0 : (c : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hinv : (c : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    have e1 : c * (⟨(c : Ω)⁻¹, hinv⟩ : b.O) = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hc0])
    exact hnu ⟨⟨c, _, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  exact ⟨c, hlt, ((hQ j c hlt).1 P).2 ⟨hP, hc1⟩⟩
theorem discPlace_injective₂ (hM2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j j' : Fin (r + 1)) (z z' : Ω)
    (hz : ‖b.j z‖ < 1) (hz' : ‖b.j z'‖ < 1) (h : Q j z = Q j' z') : j = j' ∧ z = z' := by
  have o1 : M.PlaceReducesTo₂ (Q j z) (X.w j) := (((hQ j z hz).1 (Q j z)).1 rfl).1
  have v1 : Val (Q j z) (X.ta j) z := (((hQ j z hz).1 (Q j z)).1 rfl).2
  have o2 : M.PlaceReducesTo₂ (Q j z) (X.w j') := by rw [h]; exact (((hQ j' z' hz').1 (Q j' z')).1 rfl).1
  have hS : M.SameChartValues (X.w j) (X.w j') := (((hM2 l Ω κ F b M).2.2 (X.w j)).2.1 (Q j z) (X.w j') o1).1 o2
  have hw : X.w j' = X.w j := (X.pl.2.2.2 j).1.1 _ hS
  have hj : j = j' := (X.pl.2.1 hw).symm
  subst hj
  refine ⟨rfl, ?_⟩
  have v2 : Val (Q j z) (X.ta j) z' := by rw [h]; exact (((hQ j z' hz').1 (Q j z')).1 rfl).2
  have : z' - z = 0 := by
    apply small (Q j z)
    have e : algebraMap Ω F (z' - z) = (X.ta j - algebraMap Ω F z) - (X.ta j - algebraMap Ω F z') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt v1 v2)
  exact (sub_eq_zero.1 this).symm
theorem vta (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1)) (c z : Ω)
    (hc : ‖b.j c‖ < 1) (hzc : z ≠ c) : (Q j c).1.valuation (X.ta j - algebraMap Ω F z) = 1 := by
  have hu := ((hQ j c hc).2.1).1
  have e : X.ta j - algebraMap Ω F z = algebraMap Ω F (c - z) + (X.ta j - algebraMap Ω F c) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_left, DiscFunctionNormalization.cval _ _ (sub_ne_zero.2 hzc.symm)]
  rw [DiscFunctionNormalization.cval _ _ (sub_ne_zero.2 hzc.symm)]
  exact hu
theorem discParameter_sub_ne_zero (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1)) (z : Ω)
    (hz : ‖b.j z‖ < 1) : X.ta j - algebraMap Ω F z ≠ 0 := by
  intro h0
  have := Voc_unif_ne_zero (Q j z) (hQ j z hz).2.1
  rw [h0, map_zero] at this
  exact this rfl
end DiscParameterValuation
end PadicSections.G.LocalCurveModels
