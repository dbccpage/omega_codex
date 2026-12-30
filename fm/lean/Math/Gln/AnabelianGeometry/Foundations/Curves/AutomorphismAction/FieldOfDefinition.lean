import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.DegreeZeroDivisors

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem push_mem_rationallySpannedDivisors (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {L : IntermediateField K Ω}
    (hL : k0 K k Ω ≤ L) {X : C.Dv} (hX : X ∈ RationallySpannedDivisors C L) : B.HDiv.push (ka γ) X ∈ RationallySpannedDivisors C L := by
  obtain ⟨G, hG1, hG2, -⟩ := hRa p K k Ω hp hU C hC L
  have hinf : C.IsRationalPointOver L C.inf := by
    have h0 := (hPv p K k Ω hp hU C hC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1
    refine (hPv p K k Ω hp hU C hC L C.inf).2 fun f hf hfV => ?_
    have := h0 f hf hfV
    rw [IntermediateField.mem_bot] at this
    obtain ⟨c, hc⟩ := this
    rw [← hc]; exact L.algebraMap_mem c
  have hV0 : C.IsRationalPointOver L (B.HPlace.push (ka γ⁻¹) C.inf) := rational_point_push_of_rational_aut (inv_mem_rationalAutomorphisms hγ) hL hinf
  have hXG : X ∈ G := (hG1 X).2 hX
  intro N
  have hY : X + N • C.pnt (B.HPlace.push (ka γ⁻¹) C.inf) ∈ G :=
    G.add_mem hXG (G.zsmul_mem (hG2 _ hV0) N)
  have h0 := (hG1 _).1 hY 0
  have e0 : C.nInf 0 = 0 := by simp [Cv.nInf]
  rw [e0, add_zero] at h0
  have h1 := ovr_map_automorphism hγ hL h0
  rw [map_riemannRochSpace_eq_push, map_add, map_zsmul, Cv.pnt, divisor_push_single₂, place_push_push_inv] at h1
  exact h1

theorem fl_push_le_of_fl_le (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {L : IntermediateField K Ω}
    (hL : k0 K k Ω ≤ L) {X : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (hfl : C.fl X ≤ L) :
    C.fl (B.HDiv.push (ka γ) X) ≤ L := by
  obtain ⟨G, hG1, -, hG3⟩ := hRa p K k Ω hp hU C hC L
  obtain ⟨y, hy, hXy⟩ := ((hG3 X hX).1).1 hfl
  have hgl : B.HDiv.push (ka γ) (X + y) ∈ RationallySpannedDivisors C L :=
    push_mem_rationallySpannedDivisors hRa hPv hp hU hC hγ hL ((hG1 _).1 hXy)
  rw [map_add] at hgl
  exact ((hG3 _ (divisor_push_mem_div0 γ hX)).1).2 ⟨_, push_mem_prin γ hy, (hG1 _).2 hgl⟩

end PadicSections.G.Mv
