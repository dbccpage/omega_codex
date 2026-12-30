import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.RegularFunctions
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ThetaDivisorStabilizer
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductFreezeSecond

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem isRationalPoint_of_le (T : ThetaVarietyData K Ω) {L L' : IntermediateField K Ω} (hLL : L ≤ L') {X : T.M} (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L' X := fun σ hσ => hX σ (fun c hc => hσ c (hLL hc))

theorem isRationalPoint_add_of_both (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X + Y) := fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem fl_le_of_fx_of_Cl (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (X : T.M) (hX : T.IsFixedOverSubfield L X) : T.fl X ≤ L := by
  intro a ha
  refine ((c0_of p K k Ω hp hU).2.1 L hL).2 a (fun σ hσ => ?_)
  have : σ • X - X ∈ T.Λ := by rw [hX σ hσ, sub_self]; exact T.Λ.zero_mem
  exact hT.o5f X σ this a ha

theorem theta_mem (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    {X : T.M} (hX : T.IsFixedOverSubfield L X) {n : ℕ} (E : Fin n → T.M) (hE : ∀ i, T.IsFixedOverSubfield L (E i)) : T.ThetaTranslateProduct E X ∈ L :=
  prod_mem fun i _ => (hT.o6a L hL _ (isRationalPoint_add_of_both T hX (hE i))).1

theorem dn_prod (T T' : ThetaVarietyData K Ω) {n : ℕ} (E1 : Fin n → T.M) (E2 : Fin n → T'.M) (X1 : T.M) (X2 : T'.M) :
    (ThetaVarietyData.prod T T').ThetaTranslateProduct (fun i => ((E1 i, E2 i) : T.M × T'.M)) ((X1, X2) : T.M × T'.M) =
      T.ThetaTranslateProduct E1 X1 * T'.ThetaTranslateProduct E2 X2 := by
  show ∏ i, (T.ϑ (X1 + E1 i) * T'.ϑ (X2 + E2 i)) = _
  rw [Finset.prod_mul_distrib]
  rfl

theorem regular_slice_div_thetaProd (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L') (hLL : L ≤ L')
    (n : ℕ) (hn : 2 ≤ n) (C : (ThetaVarietyData.prod T T').M) (hC : (ThetaVarietyData.prod T T').IsFixedOverSubfield L C)
    (G : (ThetaVarietyData.prod T T').M → Ω) (hG : G ∈ (ThetaVarietyData.prod T T').Sec L n C) (X2 : T'.M) (hX2 : T'.IsFixedOverSubfield L' X2)
    (E1 : Fin n → T.M) (hE1 : ∀ i, T.IsFixedOverSubfield L (E1 i)) (hE1s : ∑ i, E1 i = C.1) :
    T.IsRationalPeriodicFunction L' (T.ThetaTranslateProduct E1) (fun X1 => G ((X1, X2) : T.M × T'.M) / T.ThetaTranslateProduct E1 X1) := by
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h' T' hT' L hL
  obtain ⟨E2, hE2f, hE2s, hyp139⟩ := c4 n C.2 {X2} hn (ThetaProductFixedPoints.fx_snd_of_fx_prod T T' L C hC)
  let B : Fin n → (ThetaVarietyData.prod T T').M := fun i => ((E1 i, E2 i) : T.M × T'.M)
  have hBf : ∀ i, (ThetaVarietyData.prod T T').IsFixedOverSubfield L (B i) := fun i => ThetaProductFixedPoints.isRationalPoint_prod_mk T T' L _ _ (hE1 i) (hE2f i)
  have hBs : ∑ i, B i = C := by
    refine Prod.ext ?_ ?_
    · exact (map_sum (AddMonoidHom.fst T.M T'.M) (fun i => (B i : T.M × T'.M)) Finset.univ).trans hE1s
    · exact (map_sum (AddMonoidHom.snd T.M T'.M) (fun i => (B i : T.M × T'.M)) Finset.univ).trans hE2s
  have r := hG B hBf hBs
  set c := T'.ThetaTranslateProduct E2 X2 with hcdef
  have hc0 : c ≠ 0 := hyp139 X2 (by simp)
  have hcL : c ∈ L' := theta_mem T' hT' L' hL' hX2 E2 (fun i => isRationalPoint_of_le T' hLL (hE2f i))
  have hdn : ∀ X1, (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M) = T.ThetaTranslateProduct E1 X1 * c :=
    fun X1 => dn_prod T T' E1 E2 X1 X2
  have hfun : ∀ X1, c * (G ((X1, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M)) =
      G ((X1, X2) : T.M × T'.M) / T.ThetaTranslateProduct E1 X1 := by
    intro X1
    rw [hdn, mul_comm (T.ThetaTranslateProduct E1 X1) c, mul_div_assoc', mul_div_mul_left _ _ hc0]
  have fl2 : T'.fl X2 ≤ L' := fl_le_of_fx_of_Cl hp hU T' hT' L' hL' X2 hX2
  have red2 : ∀ s : Sp Ω, s.IsSpecializationOver L' → T'.red s X2 = X2 := fun s hs => (hT'.o6a L' hL' X2 hX2).2 s hs
  have ef : (fun X1 => G ((X1, X2) : T.M × T'.M) / T.ThetaTranslateProduct E1 X1) =
      fun X1 => c * (G ((X1, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M)) :=
    funext fun X1 => (hfun X1).symm
  rw [ef]
  refine ⟨fun X1 hX1 => ?_, fun s X1 hs hd => ?_⟩
  · have hd' : (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1, X2) : T.M × T'.M) ≠ 0 := by
      rw [hdn]; exact mul_ne_zero hX1 hc0
    obtain ⟨r1, r2, r3⟩ := r.1 _ hd'
    simp only at r1 r2 r3
    refine ⟨?_, fun y hy => ?_, fun σ hσ => ?_⟩
    · have hle : L ⊔ (T.fl X1 ⊔ T'.fl X2) ≤ L' ⊔ T.fl X1 :=
        sup_le (hLL.trans le_sup_left) (sup_le le_sup_right (fl2.trans le_sup_left))
      exact IntermediateField.mul_mem _ ((le_sup_left : L' ≤ L' ⊔ T.fl X1) hcL) (hle r1)
    · have hy' : ((y, 0) : T.M × T'.M) ∈ (ThetaVarietyData.prod T T').Λ := AddSubgroup.mem_prod.2 ⟨hy, T'.Λ.zero_mem⟩
      have e : ((X1 + y, X2) : T.M × T'.M) = ((X1, X2) : T.M × T'.M) + ((y, 0) : T.M × T'.M) := by
        simp
      have := r2 _ hy'
      show c * (G ((X1 + y, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((X1 + y, X2) : T.M × T'.M)) = _
      rw [e]
      exact congrArg (c * ·) this
    · have e : ((σ • X1, X2) : T.M × T'.M) = σ • ((X1, X2) : T.M × T'.M) :=
        Prod.ext rfl (hX2 σ hσ).symm
      have := r3 σ (fun a ha => hσ a (hLL ha))
      show c * (G ((σ • X1, X2) : T.M × T'.M) / (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((σ • X1, X2) : T.M × T'.M)) = _
      rw [map_mul, hσ c hcL, e]
      exact congrArg (c * ·) this
  · have hred : (ThetaVarietyData.prod T T').red s ((X1, X2) : T.M × T'.M) = ((T.red s X1, X2) : T.M × T'.M) := by
      show ((T.red s X1, T'.red s X2) : T.M × T'.M) = _
      rw [red2 s hs]
    have hd' : (ThetaVarietyData.prod T T').ThetaTranslateProduct B ((ThetaVarietyData.prod T T').red s ((X1, X2) : T.M × T'.M)) ≠ 0 := by
      rw [hred, hdn]; exact mul_ne_zero hd hc0
    have t := r.2 s ((X1, X2) : T.M × T'.M) (fun a ha => hs a (hLL ha)) hd'
    rw [hred] at t
    exact SpecializationComposition.to_mul s (hs c hcL) t

end ThetaProductFreezeSecond

end PadicSections.G.ThetaVarieties
