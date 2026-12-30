import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FirstSliceRegular
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ProductSectionSlices

def NonzeroSectionNonzeroAtFixedPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → f ≠ 0 → ∃ X, T.IsFixedOverSubfield (k0 K k Ω) X ∧ f X ≠ 0

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem regular_quotient_of_fix_fst (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L') (hLL : L ≤ L')
    (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X1 : T.M) (hX1 : T.IsFixedOverSubfield L' X1)
    (E2 : Fin n → T'.M) (hE2 : ∀ i, T'.IsFixedOverSubfield L (E2 i)) (hE2s : ∑ i, E2 i = C.2) :
    T'.IsRationalPeriodicFunction L' (T'.ThetaTranslateProduct E2) (fun X2 => G ((X1, X2) : T.M × T'.M) / T'.ThetaTranslateProduct E2 X2) := by
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT L hL
  obtain ⟨E1, hE1f, hE1s, hyp135⟩ := c4 n C.1 {X1} hn (ThetaProductFixedPoints.fx_fst_of_fx_prod T T' L C hC)
  let B : Fin n → (ThetaVarietyData.prod T T').M := fun i => ((E1 i, E2 i) : T.M × T'.M)
  have hBf : ∀ i, (ThetaVarietyData.prod T T').IsFixedOverSubfield L (B i) := fun i => ThetaProductFixedPoints.isRationalPoint_prod_mk T T' L _ _ (hE1f i) (hE2 i)
  have hBs : ∑ i, B i = C := by
    refine Prod.ext ?_ ?_
    · exact (map_sum (AddMonoidHom.fst T.M T'.M) (fun i => (B i : T.M × T'.M)) Finset.univ).trans hE1s
    · exact (map_sum (AddMonoidHom.snd T.M T'.M) (fun i => (B i : T.M × T'.M)) Finset.univ).trans hE2s
  have r := hG B hBf hBs
  set c := T.ThetaTranslateProduct E1 X1 with hcdef
  have hc0 : c ≠ 0 := hyp135 X1 (by simp)
  have hcL : c ∈ L' := ThetaProductFreezeSecond.theta_mem T hT L' hL' hX1 E1 (fun i => ThetaProductFreezeSecond.isRationalPoint_of_le T hLL (hE1f i))
  have hdn : ∀ X2, (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M) = c * T'.ThetaTranslateProduct E2 X2 :=
    fun X2 => ThetaProductFreezeSecond.dn_prod T T' E1 E2 X1 X2
  have hfun : ∀ X2, c * (G ((X1, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M)) =
      G ((X1, X2) : T.M × T'.M) / T'.ThetaTranslateProduct E2 X2 := by
    intro X2
    rw [hdn, mul_div_assoc', mul_div_mul_left _ _ hc0]
  have fl1 : T.fl X1 ≤ L' := ThetaProductFreezeSecond.fl_le_of_fx_of_Cl hp hU T hT L' hL' X1 hX1
  have red1 : ∀ s : Sp Ω, s.IsSpecializationOver L' → T.red s X1 = X1 := fun s hs => (hT.o6a L' hL' X1 hX1).2 s hs
  have ef : (fun X2 => G ((X1, X2) : T.M × T'.M) / T'.ThetaTranslateProduct E2 X2) =
      fun X2 => c * (G ((X1, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M)) :=
    funext fun X2 => (hfun X2).symm
  rw [ef]
  refine ⟨fun X2 hX2 => ?_, fun s X2 hs hd => ?_⟩
  · have hd' : (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M) ≠ 0 := by
      rw [hdn]; exact mul_ne_zero hc0 hX2
    obtain ⟨r1, r2, r3⟩ := r.1 _ hd'
    simp only at r1 r2 r3
    refine ⟨?_, fun y hy => ?_, fun σ hσ => ?_⟩
    · have hle : L ⊔ (T.fl X1 ⊔ T'.fl X2) ≤ L' ⊔ T'.fl X2 :=
        sup_le (hLL.trans le_sup_left) (sup_le (fl1.trans le_sup_left) le_sup_right)
      exact IntermediateField.mul_mem _ ((le_sup_left : L' ≤ L' ⊔ T'.fl X2) hcL) (hle r1)
    · have hy' : ((0, y) : T.M × T'.M) ∈ (ThetaVarietyData.prod T T').Λ := AddSubgroup.mem_prod.2 ⟨T.Λ.zero_mem, hy⟩
      have e : ((X1, X2 + y) : T.M × T'.M) = ((X1, X2) : T.M × T'.M) + ((0, y) : T.M × T'.M) := by
        simp
      have := r2 _ hy'
      show c * (G ((X1, X2 + y) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2 + y) : T.M × T'.M)) = _
      rw [e]
      exact congrArg (c * ·) this
    · have e : ((X1, σ • X2) : T.M × T'.M) = σ • ((X1, X2) : T.M × T'.M) :=
        Prod.ext (hX1 σ hσ).symm rfl
      have := r3 σ (fun a ha => hσ a (hLL ha))
      show c * (G ((X1, σ • X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, σ • X2) : T.M × T'.M)) = _
      rw [map_mul, hσ c hcL, e]
      exact congrArg (c * ·) this
  · have hred : (ThetaVarietyData.prod T T').red s ((X1, X2) : T.M × T'.M) = ((X1, T'.red s X2) : T.M × T'.M) := by
      show ((T.red s X1, T'.red s X2) : T.M × T'.M) = _
      rw [red1 s hs]
    have hd' : (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((ThetaVarietyData.prod T T').red s ((X1, X2) : T.M × T'.M)) ≠ 0 := by
      rw [hred, hdn]; exact mul_ne_zero hc0 hd
    have t := r.2 s ((X1, X2) : T.M × T'.M) (fun a ha => hs a (hLL ha)) hd'
    rw [hred] at t
    exact SpecializationComposition.to_mul s (hs c hcL) t

theorem sec_snd (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X1 : T.M) (hX1 : T.IsFixedOverSubfield L X1) :
    (fun X2 => G ((X1, X2) : T.M × T'.M)) ∈ T'.Sec L n C.2 :=
  fun E2 hE2 hE2s => regular_quotient_of_fix_fst hS0a hp hU T T' hT hT' L L hL hL le_rfl n hn C hC G hG X1 hX1 E2 hE2 hE2s

theorem sec_fst (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X2 : T'.M) (hX2 : T'.IsFixedOverSubfield L X2) :
    (fun X1 => G ((X1, X2) : T.M × T'.M)) ∈ T.Sec L n C.1 :=
  fun E1 hE1 hE1s => ThetaProductFreezeSecond.regular_slice_div_thetaProd hS0a hp hU T T' hT hT' L L hL hL le_rfl n hn C hC G hG X2 hX2 E1 hE1 hE1s

end ProductSectionSlices

end PadicSections.G.Mv
