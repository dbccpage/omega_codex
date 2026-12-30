import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.CuttingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ReductionToMoving
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem wGa_hom_eq_add {n : ℕ} (mp : WGa k F n →+ Pic k' F') (a b c : WGa k F n)
    (h : a.1 = b.1 + c.1) : mp a = mp b + mp c := by
  have : a = b + c := Subtype.ext h
  rw [this, map_add]

theorem wGa_hom_eq_add_add {n : ℕ} (mp : WGa k F n →+ Pic k' F') (a b c d : WGa k F n)
    (h : a.1 = b.1 + c.1 + d.1) : mp a = mp b + mp c + mp d := by
  have : a = b + c + d := Subtype.ext h
  rw [this, map_add, map_add]

theorem wGa_hom_eq_sub_add {n : ℕ} (mp : WGa k F n →+ Pic k' F') (a b c d : WGa k F n)
    (h : a.1 = b.1 - c.1 + d.1) : mp a = mp b - mp c + mp d := by
  have : a = b - c + d := Subtype.ext h
  rw [this, map_add, map_sub]

theorem indexCondition_meets_or_not_good (p l n : ℕ) (hS : IsOddCharFunctionField p k F) (mp : WGa k F n →+ Pic k' F')
    (hT3 : ∀ (D : HDiv k F) (h : ((0 : HDiv k F), D) ∈ WGa k F n), D ∈ Prin k F → mp ⟨_, h⟩ = 0)
    (y₀ : HPlace k F) (c₀ : HDiv k' F') (X₀ : WGa k F n) (hX₀ : mp X₀ = QuotientAddGroup.mk c₀)
    (G yP M A B : HDiv k F) (hQ : (yP - Finsupp.single y₀ 1, M) ∈ WGa k F n)
    (Ph : Finset (HPlace k F)) :
    NoGoodPairCondition p l n mp (G + yP) G A B (X₀ + ⟨_, hQ⟩) Ph ↔
      ∀ Z ∈ ReducedPairIndices n mp y₀ c₀, SupportsOffSet (↑Ph : Set (HPlace k F)) Z →
        (∃ V, (Z.1 + Z.2.1) V ≠ 0 ∧ (A V ≠ 0 ∨ B V ≠ 0)) ∨ ¬ NoExactFormTriple p l n (A + Z.1) (B + Z.2.1) (Z.2.2 + M) := by
  classical
  have hW := exact_form_all_properties_holds p l n
  have hW5 := hW.2.1
  have hW8 := hW.2.2.2.2
  obtain ⟨g0, hg0⟩ := exists_isGenus_of_isOddCharFunctionField p k F hS
  have hdeg := deg_principal_eq_zero_of_isOddCharFunctionField p k F hS
  have hP0 : ∀ D ∈ Prin k F, D ∈ DegreeZeroDivisors k F := fun D hD => hdeg D hD
  constructor
  · rintro hC ⟨Za, Zb, DZ⟩ ⟨hrp, hzb, hZ0, hmp0⟩ hoff
    simp only at hrp hzb hZ0 hmp0 hoff ⊢
    by_cases hm : ∃ V, (Za + Zb) V ≠ 0 ∧ (A V ≠ 0 ∨ B V ≠ 0)
    · exact Or.inl hm
    right
    push_neg at hm
    obtain ⟨D', hD'p, hD'0⟩ := hW8 k F hS g0 hg0 (DZ + M) (A.support ∪ B.support ∪ Ph)
    have hD'deg : D' ∈ DegreeZeroDivisors k F := by
      have h1 : DZ + M ∈ DegreeZeroDivisors k F := (DegreeZeroDivisors k F).add_mem hZ0.1 hQ.1
      have := (DegreeZeroDivisors k F).sub_mem h1 (hP0 _ hD'p)
      simpa using this
    have hmem : (G + yP + Za - G - Zb, D') ∈ WGa k F n := by
      refine ⟨hD'deg, ?_⟩
      have := (Prin k F).sub_mem ((Prin k F).add_mem hZ0.2 hQ.2) ((Prin k F).zsmul_mem hD'p (n : ℤ))
      convert this using 1
      ext V
      simp
      ring
    have h0 : ((0 : HDiv k F), D' - (DZ + M)) ∈ WGa k F n := by
      refine ⟨(DegreeZeroDivisors k F).sub_mem hD'deg ((DegreeZeroDivisors k F).add_mem hZ0.1 hQ.1), ?_⟩
      rw [zero_add]
      have := (Prin k F).zsmul_mem ((Prin k F).neg_mem hD'p) (n : ℤ)
      convert this using 1
      abel
    have hpr : D' - (DZ + M) ∈ Prin k F := by
      have := (Prin k F).neg_mem hD'p
      rwa [neg_sub] at this
    have hmpe : mp ⟨_, hmem⟩ = mp (X₀ + ⟨_, hQ⟩) := by
      rw [wGa_hom_eq_add_add mp ⟨_, hmem⟩ ⟨_, hZ0⟩ ⟨_, hQ⟩ ⟨_, h0⟩ (by
        ext V <;> simp <;> ring), hT3 _ h0 hpr, map_add, hmp0, hX₀, add_zero]
    have hoff' : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0 ∨ D' V ≠ 0) → A V = 0 ∧ B V = 0 ∧ V ∉ Ph := by
      intro V hV
      rcases hV with hV | hV | hV
      · have hs : (Za + Zb) V ≠ 0 := by
          have h1 := hrp.1 V; have h2 := hrp.2.1 V
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
          omega
        obtain ⟨ha, hb⟩ := hm V hs
        exact ⟨ha, hb, fun h => hoff V (Or.inl hV) h⟩
      · have hs : (Za + Zb) V ≠ 0 := by
          have h1 := hrp.1 V; have h2 := hrp.2.1 V
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
          omega
        obtain ⟨ha, hb⟩ := hm V hs
        exact ⟨ha, hb, fun h => hoff V (Or.inr (Or.inl hV)) h⟩
      · have hn : V ∉ A.support ∪ B.support ∪ Ph := fun h => hV (hD'0 V h)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
        exact ⟨hn.1.1, hn.1.2, hn.2⟩
    have hng := hC Za Zb D' hmem hrp hzb hoff' hmpe
    rwa [(hW5 k F hS (A + Za) (B + Zb) (DZ + M) D' hD'p).1]
  · intro hI Za Zb DZ hZ hrp hzb hoff hmp
    obtain ⟨D₀, hD₀p, hD₀0⟩ := hW8 k F hS g0 hg0 (DZ - M) Ph
    have hD₀deg : D₀ ∈ DegreeZeroDivisors k F := by
      have h1 : DZ - M ∈ DegreeZeroDivisors k F := (DegreeZeroDivisors k F).sub_mem hZ.1 hQ.1
      have := (DegreeZeroDivisors k F).sub_mem h1 (hP0 _ hD₀p)
      simpa using this
    have hmem : (Finsupp.single y₀ 1 + Za - Zb, D₀) ∈ WGa k F n := by
      refine ⟨hD₀deg, ?_⟩
      have := (Prin k F).sub_mem ((Prin k F).sub_mem hZ.2 hQ.2) ((Prin k F).zsmul_mem hD₀p (n : ℤ))
      convert this using 1
      ext V
      simp
      ring
    have hpr : D₀ - (DZ - M) ∈ Prin k F := by
      have := (Prin k F).neg_mem hD₀p
      rwa [neg_sub] at this
    have h0 : ((0 : HDiv k F), D₀ - (DZ - M)) ∈ WGa k F n := by
      refine ⟨hP0 _ hpr, ?_⟩
      rw [zero_add]
      exact (Prin k F).zsmul_mem hpr (n : ℤ)
    have hmpe : mp ⟨_, hmem⟩ = QuotientAddGroup.mk c₀ := by
      rw [wGa_hom_eq_sub_add mp ⟨_, hmem⟩ ⟨_, hZ⟩ ⟨_, hQ⟩ ⟨_, h0⟩ (by
        ext V <;> simp <;> ring), hT3 _ h0 hpr, hmp, map_add, hX₀]
      abel
    have hoffZ : SupportsOffSet (↑Ph : Set (HPlace k F)) (Za, Zb, D₀) := by
      intro V hV
      simp only at hV
      rcases hV with hV | hV | hV
      · exact (hoff V (Or.inl hV)).2.2
      · exact (hoff V (Or.inr (Or.inl hV))).2.2
      · exact fun h => hV (hD₀0 V h)
    rcases hI (Za, Zb, D₀) ⟨hrp, hzb, hmem, hmpe⟩ hoffZ with ⟨V, hV, hAB⟩ | hng
    · exfalso
      simp only at hV
      have hV' : Za V ≠ 0 ∨ Zb V ≠ 0 := by
        by_contra h
        push_neg at h
        apply hV
        simp [h.1, h.2]
      obtain ⟨ha, hb, -⟩ := hoff V (hV'.elim Or.inl (fun h => Or.inr (Or.inl h)))
      rcases hAB with h | h
      · exact h ha
      · exact h hb
    · simp only at hng
      have hp2 : D₀ + M - DZ ∈ Prin k F := by
        convert hpr using 1
        abel
      rwa [(hW5 k F hS (A + Za) (B + Zb) (D₀ + M) DZ hp2).1] at hng

end G
end PadicSections

end
