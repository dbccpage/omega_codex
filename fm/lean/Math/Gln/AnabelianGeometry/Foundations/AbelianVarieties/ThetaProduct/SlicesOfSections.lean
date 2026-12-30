import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Part04

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaSectionSlices

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

open ThetaProductFreezeSecond

theorem div_eq3 (a b c : Ω) (hb : b ≠ 0) : a / c = a / b * (b / c) := by
  rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

theorem sec_slice1 (hS0a : S0a) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L')
    (hLL : L ≤ L') (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X2 : T'.M) (hX2 : T'.IsFixedOverSubfield L' X2) :
    (fun X1 => G ((X1, X2) : T.M × T'.M)) ∈ T.Sec L' n C.1 := by
  intro E hE hEs
  apply ThetaProductLocalRegularity.Rg_of_locally_product
  intro F
  have hC1 : T.IsFixedOverSubfield L C.1 := ThetaProductFixedPoints.fx_fst_of_fx_prod T T' L C hC
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT L hL
  obtain ⟨E1, hE1f, hE1s, hyp135⟩ := c4 n C.1 F hn hC1
  have r1 := regular_slice_div_thetaProd hS0a hp hU T T' hT hT' L L' hL hL' hLL n hn C hC G hG X2 hX2 E1 hE1f hE1s
  obtain ⟨c1', -, -, -⟩ := hS0a p K k Ω hp hU h T hT L' hL'
  have hA' : T.IsFixedOverSubfield L' C.1 := isRationalPoint_of_le T hLL hC1
  have s1 : T.ThetaTranslateProduct E1 ∈ T.Sec L' n C.1 := by
    have := c1' n E1 hn (fun i => isRationalPoint_of_le T hLL (hE1f i)); rwa [hE1s] at this
  have s2 : T.ThetaTranslateProduct E ∈ T.Sec L' n C.1 := by
    have := c1' n E hn hE; rwa [hEs] at this
  have r2 := (hS0b p K k Ω hp hU h T hT L' hL' n C.1 (T.ThetaTranslateProduct E1) hn hA' s1).2.2.2 (T.ThetaTranslateProduct E) s2
  refine ⟨T.ThetaTranslateProduct E1, fun X1 => G ((X1, X2) : T.M × T'.M) / T.ThetaTranslateProduct E1 X1, T.ThetaTranslateProduct E, T.ThetaTranslateProduct E1 / T.ThetaTranslateProduct E,
    r1, r2, fun X hX => ⟨fun h0 => ⟨hyp135 X hX, h0⟩, ?_⟩⟩
  show G ((X, X2) : T.M × T'.M) / T.ThetaTranslateProduct E X = G ((X, X2) : T.M × T'.M) / T.ThetaTranslateProduct E1 X * (T.ThetaTranslateProduct E1 X / T.ThetaTranslateProduct E X)
  exact div_eq3 _ _ _ (hyp135 X hX)

theorem sec_slice2 (hS0a : S0a) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L')
    (hLL : L ≤ L') (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X1 : T.M) (hX1 : T.IsFixedOverSubfield L' X1) :
    (fun X2 => G ((X1, X2) : T.M × T'.M)) ∈ T'.Sec L' n C.2 := by
  intro E hE hEs
  apply ThetaProductLocalRegularity.Rg_of_locally_product
  intro F
  have hC2 : T'.IsFixedOverSubfield L C.2 := ThetaProductFixedPoints.fx_snd_of_fx_prod T T' L C hC
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h' T' hT' L hL
  obtain ⟨E2, hE2f, hE2s, hyp139⟩ := c4 n C.2 F hn hC2
  have r1 := ThetaProductFreezeFirst.regular_quotient_of_fix_fst hS0a hp hU T T' hT hT' L L' hL hL' hLL n hn C hC G hG X1 hX1 E2 hE2f hE2s
  obtain ⟨c1', -, -, -⟩ := hS0a p K k Ω hp hU h' T' hT' L' hL'
  have hA' : T'.IsFixedOverSubfield L' C.2 := isRationalPoint_of_le T' hLL hC2
  have s1 : T'.ThetaTranslateProduct E2 ∈ T'.Sec L' n C.2 := by
    have := c1' n E2 hn (fun i => isRationalPoint_of_le T' hLL (hE2f i)); rwa [hE2s] at this
  have s2 : T'.ThetaTranslateProduct E ∈ T'.Sec L' n C.2 := by
    have := c1' n E hn hE; rwa [hEs] at this
  have r2 := (hS0b p K k Ω hp hU h' T' hT' L' hL' n C.2 (T'.ThetaTranslateProduct E2) hn hA' s1).2.2.2 (T'.ThetaTranslateProduct E) s2
  refine ⟨T'.ThetaTranslateProduct E2, fun X2 => G ((X1, X2) : T.M × T'.M) / T'.ThetaTranslateProduct E2 X2, T'.ThetaTranslateProduct E, T'.ThetaTranslateProduct E2 / T'.ThetaTranslateProduct E,
    r1, r2, fun X hX => ⟨fun h0 => ⟨hyp139 X hX, h0⟩, ?_⟩⟩
  show G ((X1, X) : T.M × T'.M) / T'.ThetaTranslateProduct E X = G ((X1, X) : T.M × T'.M) / T'.ThetaTranslateProduct E2 X * (T'.ThetaTranslateProduct E2 X / T'.ThetaTranslateProduct E X)
  exact div_eq3 _ _ _ (hyp139 X hX)

end ThetaSectionSlices

end PadicSections.G.ThetaVarieties
