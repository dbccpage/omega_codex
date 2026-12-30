import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem divisor_apply_le_deg (hdeg : ∀ P : HPlace K F, P.deg = 1) {D : HDiv K F}
    (hD : ∀ P, 0 ≤ D P) (P : HPlace K F) : D P ≤ D.deg := by
  classical
  have hle : ∀ W, (Finsupp.single P (D P) : HDiv K F) W ≤ D W := by
    intro W
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · exact hD W
  have h2 := divisor_deg_mono hle
  rw [divisor_deg_single₇, hdeg P] at h2
  simpa using h2

theorem sum_single_one_apply_nonneg₂ {n : ℕ} (Q : Fin n → HPlace K F) (P : HPlace K F) :
    0 ≤ (∑ j, Finsupp.single (Q j) (1 : ℤ)) P := by
  classical
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun j _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem exists_le_sum_single_of_deg_le (hdeg : ∀ P : HPlace K F, P.deg = 1) (P0 : HPlace K F) :
    ∀ (N : ℕ) (D : HDiv K F), (∀ P, 0 ≤ D P) → D.deg ≤ N →
      ∃ Q : Fin N → HPlace K F, ∀ P, D P ≤ (∑ j, Finsupp.single (Q j) (1 : ℤ)) P := by
  classical
  intro N
  induction N with
  | zero =>
    intro D hD hdg
    refine ⟨Fin.elim0, fun P => ?_⟩
    have := divisor_apply_le_deg hdeg hD P
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
    push_cast at hdg
    omega
  | succ n ih =>
    intro D hD hdg
    by_cases h0 : ∀ P, D P ≤ 0
    · exact ⟨fun _ => P0, fun P => (h0 P).trans (sum_single_one_apply_nonneg₂ _ P)⟩
    · push_neg at h0
      obtain ⟨V, hV⟩ := h0
      have hD' : ∀ P, 0 ≤ (D - Finsupp.single V (1 : ℤ) : HDiv K F) P := by
        intro P
        rw [Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs with h
        · rw [← h]; omega
        · simpa using hD P
      have hsub : HDiv.deg (D - Finsupp.single V (1 : ℤ) : HDiv K F) = HDiv.deg D - HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv K F) :=
        (degHom K F).map_sub _ _
      rw [divisor_deg_single₇, hdeg V] at hsub
      have hdg' : HDiv.deg (D - Finsupp.single V (1 : ℤ) : HDiv K F) ≤ (n : ℤ) := by
        rw [hsub]; push_cast at hdg ⊢; omega
      obtain ⟨Q, hQ⟩ := ih _ hD' hdg'
      refine ⟨Fin.cons V Q, fun P => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.add_apply]
      have h1 := hQ P
      rw [Finsupp.sub_apply] at h1
      omega
end

theorem boundedDegreeMemRiemannRochSpace_holds : BoundedDegreeMemRiemannRochSpace := by
  intro K F _ _ _ hK hF f N hN
  haveI := hK
  classical
  obtain ⟨⟨g, hg⟩, hunif, hdiv, hL0, hinf, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨P0⟩ : Nonempty (HPlace K F) := funFieldHasPlace_holds₂ K F hK hF
  by_cases halg : IsAlgebraic K f
  · obtain ⟨c, rfl⟩ := hF.2.2 f halg
    obtain ⟨Q, -⟩ := exists_le_sum_single_of_deg_le hdeg P0 N 0 (fun _ => le_rfl)
      (by rw [PadicSections.Y.deg_zero_divisor₂]; positivity)
    refine ⟨Q, (PadicSections.V.CPMove_mem _ _).2 (PadicSections.Y.inL_of_le_of_inL₂ (A := (0 : HDiv K F))
      (Finsupp.le_def.2 fun P => by simpa using sum_single_one_apply_nonneg₂ Q P) ?_)⟩
    intro V t _
    simpa using (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  · obtain ⟨E, hE⟩ := hdiv f (ne_zero_of_not_isAlgebraic halg)
    have hk := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F g) hK hF hg hunif hdeg hL0 halg hE
    obtain ⟨Q, hQ⟩ := exists_le_sum_single_of_deg_le hdeg P0 N (poleDiv E) (fun P => poleDiv_nonneg E P)
      (by rw [← hk]; exact_mod_cast hN)
    exact ⟨Q, (PadicSections.V.CPMove_mem _ _).2
      (PadicSections.Y.inL_of_le_of_inL₂ (Finsupp.le_def.2 hQ) (inL_poles ⟨E, hE, rfl⟩))⟩

end UltralimitFunctionField
end G
end PadicSections
