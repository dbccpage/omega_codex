import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.IntegralNoPole

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem one_of_ne {W : HDiv k F} (hW : IsReducedEffectiveDivisor₂ W) {w : HPlace k F} (h : W w ≠ 0) :
    W w = 1 := by
  have h0 := (Finsupp.le_def.1 hW.1) w
  have h1 := hW.2 w
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
  omega

theorem linearIndependent_of_isGoodNetChoice {p : ℕ} {y g : F} {Z B0 W : HDiv k F} (H : NetChoiceHypotheses k F p y Z B0)
    (hG : IsGoodNetChoice y g B0 W) : LinearIndependent k ![(1 : F), y, g] := by
  obtain ⟨hFF, hk, -, -, -, hy, hZ, hZB, hB0, hB0ne⟩ := H
  obtain ⟨hW, hWne, hWB, -, ⟨Zg, hg, hZg, hZgW⟩, -, -⟩ := hG
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one] at hc
  obtain ⟨w, hw⟩ : ∃ w, W w ≠ 0 := by
    by_contra h
    push Not at h
    exact hWne (Finsupp.ext h)
  have hw1 := one_of_ne hW hw
  have hBw : B0 w = 0 := (hWB w).resolve_right hw
  have hZgw : Zg w = 0 := (hZgW w).resolve_right hw
  have c2 : c 2 = 0 := by
    by_contra h2
    obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hFF w
    have e : algebraMap k F (c 2) * g = -(algebraMap k F (c 0) + algebraMap k F (c 1) * y) := by
      linear_combination hc
    have hyv : w.1.valuation y ≤ 1 := by
      rw [hy w t ht, ← zpow_zero (w.1.valuation t), valuation_unif_zpow_le_iff₂ ht]
      have := (Finsupp.le_def.1 hZ) w
      simp only [Finsupp.coe_sub, Pi.sub_apply, hBw, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega
    apply valuation_ne_inv_uniformizer_of_le_one ht (h := algebraMap k F (c 2) * g)
    · rw [e, Valuation.map_neg]
      refine (w.1.valuation.map_add _ _).trans (max_le ((w.1.valuation_le_one_iff _).2 (w.2.1 _)) ?_)
      rw [map_mul]
      exact (mul_le_one' ((w.1.valuation_le_one_iff _).2 (w.2.1 _)) hyv)
    · rw [map_mul, place_valuation_algebraMap_eq_one₁₈ w h2, one_mul, hg w t ht]
      simp [hZgw, hw1]
  rw [c2] at hc
  simp only [map_zero, zero_mul, add_zero] at hc
  obtain ⟨b, hb⟩ : ∃ b, B0 b ≠ 0 := by
    by_contra h
    push Not at h
    exact hB0ne (Finsupp.ext h)
  have hb1 := one_of_ne hB0 hb
  have hZb : Z b = 0 := (hZB b).resolve_right hb
  have c1 : c 1 = 0 := by
    by_contra h1
    obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hFF b
    have e : algebraMap k F (c 1) * y = -(algebraMap k F (c 0)) := by linear_combination hc
    apply valuation_ne_inv_uniformizer_of_le_one ht (h := algebraMap k F (c 1) * y)
    · rw [e, Valuation.map_neg]; exact (b.1.valuation_le_one_iff _).2 (b.2.1 _)
    · rw [map_mul, place_valuation_algebraMap_eq_one₁₈ b h1, one_mul, hy b t ht]
      simp [hZb, hb1]
  rw [c1] at hc
  simp only [map_zero, zero_mul, add_zero] at hc
  have c0 : c 0 = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).1 hc
  intro i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem fst_mem_riemannRochSpace {p : ℕ} {y g : F} {Z B0 W : HDiv k F} (H : NetChoiceHypotheses k F p y Z B0)
    (hG : IsGoodNetChoice y g B0 W) : InL (B0 + W) y := by
  refine inL_of_neg_le_divisor H.2.2.2.2.2.1 ?_
  rw [Finsupp.le_def]
  intro V
  have h1 := (Finsupp.le_def.1 H.2.2.2.2.2.2.1) V
  have h2 := (Finsupp.le_def.1 hG.1.1) V
  simp only [Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_sub, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
  omega

theorem snd_mem_riemannRochSpace {p : ℕ} {y g : F} {Z B0 W : HDiv k F} (H : NetChoiceHypotheses k F p y Z B0)
    (hG : IsGoodNetChoice y g B0 W) : InL (B0 + W) g := by
  obtain ⟨Zg, hg, hZg, -⟩ := hG.2.2.2.2.1
  refine inL_of_neg_le_divisor hg ?_
  rw [Finsupp.le_def]
  intro V
  have h1 := (Finsupp.le_def.1 hZg) V
  have h2 := (Finsupp.le_def.1 H.2.2.2.2.2.2.2.2.1.1) V
  simp only [Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_sub, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
  omega

theorem netLinearIndependent_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : NetLinearIndependent k F p :=
  fun _ _ _ _ _ H hG => ⟨linearIndependent_of_isGoodNetChoice H hG, fst_mem_riemannRochSpace H hG, snd_mem_riemannRochSpace H hG⟩

theorem inL_one_of_nonneg₂ {D : HDiv k F} (hD : 0 ≤ D) : InL D (1 : F) := by
  refine inL_of_neg_le_divisor (E := 0) (fun V t ht => by simp) ?_
  rw [Finsupp.le_def]
  intro V
  have := (Finsupp.le_def.1 hD) V
  simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
  omega

theorem netFunction_ne_zero {p : ℕ} {y g : F} {Z B0 W : HDiv k F} (H : NetChoiceHypotheses k F p y Z B0)
    (hG : IsGoodNetChoice y g B0 W) {s : Fin 3 → k} (hs : s ≠ 0) :
    algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g ≠ 0 := by
  intro h0
  have hli : ∀ c : Fin 3 → k, ∑ i, c i • (![(1 : F), y, g] : Fin 3 → F) i = 0 → ∀ i, c i = 0 :=
    Fintype.linearIndependent_iff.1 (linearIndependent_of_isGoodNetChoice H hG)
  apply hs
  funext i
  refine hli s ?_ i
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one]
  exact h0

theorem netMemberExists_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : NetMemberExists k F p := by
  intro y g Z B0 W H hG s hs
  have hk : IsAlgClosed k := H.2.1
  obtain ⟨E, hE⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ H.1 (netFunction_ne_zero H hG hs)
  refine ⟨E + (B0 + W), by unfold IsNetMember; rw [add_sub_cancel_right]; exact hE, ?_⟩
  have h0 : 0 ≤ B0 + W := add_nonneg H.2.2.2.2.2.2.2.2.1.1 hG.1.1
  have hL : InL (B0 + W) (algebraMap k F (s 0) + algebraMap k F (s 1) * y +
      algebraMap k F (s 2) * g) := by
    refine inL_add_of_inL (inL_add_of_inL ?_ (inL_algebraMap_mul _ (fst_mem_riemannRochSpace H hG)))
      (inL_algebraMap_mul _ (snd_mem_riemannRochSpace H hG))
    simpa using inL_algebraMap_mul (s 0) (inL_one_of_nonneg₂ h0)
  have := neg_le_divisor_of_inL H.1 hE hL
  rw [Finsupp.le_def] at this ⊢
  intro V
  have := this V
  simp only [Finsupp.coe_neg, Finsupp.coe_add, Pi.neg_apply, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this ⊢
  omega

theorem netBasePointFree_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : NetBasePointFree k F p := by
  intro y g Z B0 W H hG x
  obtain ⟨-, -, -, -, -, hy, -, hZB, -, -⟩ := H
  obtain ⟨-, -, hWB, -, ⟨Zg, hg, -, hZgW⟩, -, -⟩ := hG
  by_cases hb : B0 x = 0
  · by_cases hw : W x = 0
    · refine ⟨![1, 0, 0], B0 + W, fun h => by simpa using congrFun h 0, ?_, by simp [hb, hw]⟩
      unfold IsNetMember
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_one, map_zero, zero_mul, add_zero, sub_self]
      intro V t ht
      simp
    · refine ⟨![0, 0, 1], Zg + B0, fun h => by simpa using congrFun h 2, ?_, ?_⟩
      · unfold IsNetMember
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, map_one, map_zero, zero_mul, zero_add, one_mul]
        have e : Zg + B0 - (B0 + W) = Zg - W := by abel
        rw [e]; exact hg
      · simp [hb, (hZgW x).resolve_right hw]
  · have hw : W x = 0 := (hWB x).resolve_left hb
    refine ⟨![0, 1, 0], Z + W, fun h => by simpa using congrFun h 1, ?_, ?_⟩
    · unfold IsNetMember
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_one, map_zero, zero_mul, zero_add, add_zero, one_mul]
      rw [add_sub_add_right_eq_sub]; exact hy
    · simp [hw, (hZB x).resolve_right hb]

end G
end PadicSections
