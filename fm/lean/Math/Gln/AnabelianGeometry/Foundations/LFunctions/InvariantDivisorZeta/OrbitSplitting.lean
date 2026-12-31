import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.TrivialZeta
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitAdmissible
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitInduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem grdOrb_support_properties (s : ConstantPreservingAut₃ k F) (S : HDiv k F) (hSs : ∀ P, S (HPlace.push s P) = S P)
    (P : HPlace k F) (n : ℕ) (horb : GrdIsOrb s S P n) :
    (∀ V, grdOrb s P n (HPlace.push s V) = grdOrb s P n V) ∧
    (∀ V, grdOrb s P n V ≠ 0 → S V = 0) ∧ grdOrb s P n P = 1 ∧
    (∀ E : HDiv k F, (∀ V, E (HPlace.push s V) = E V) → ∀ V, grdOrb s P n V ≠ 0 → E V = E P) ∧
    (∀ V, grdOrb s P n V = 0 ∨ grdOrb s P n V = 1) := by
  classical
  obtain ⟨hn, hper, hmin, hSP⟩ := horb
  have hval := grdOrb_apply_eq_ite s P n hmin
  refine ⟨fun V => ?_, fun V hV => ?_, ?_, fun E hE V hV => ?_, fun V => ?_⟩
  · rw [hval, hval]
    by_cases h : ∃ j, j < n ∧ (HPlace.push s)^[j] P = V
    · rw [if_pos ((exists_push_iterate_eq_push_iff s P n hn hper V).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((exists_push_iterate_eq_push_iff s P n hn hper V).1 h')), if_neg h]
  · rw [hval] at hV
    split_ifs at hV with h
    · obtain ⟨j, _, rfl⟩ := h
      rw [invariantDivisor_apply_push_iterate s S hSs, hSP]
    · exact absurd rfl hV
  · rw [hval, if_pos ⟨0, by omega, rfl⟩]
  · rw [hval] at hV
    split_ifs at hV with h
    · obtain ⟨j, _, rfl⟩ := h
      exact invariantDivisor_apply_push_iterate s E hE P j
    · exact absurd rfl hV
  · rw [hval]; split_ifs <;> simp

theorem deg_grdOrb (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (P : HPlace k F)
    (n : ℕ) : (grdOrb s P n).deg = n := by
  change degHom k F (grdOrb s P n) = n
  unfold grdOrb
  rw [map_sum]
  have : ∀ j ∈ Finset.range n,
      degHom k F (Finsupp.single ((HPlace.push s)^[j] P) (1 : ℤ)) = 1 := fun j _ => by
    change HDiv.deg _ = _
    rw [deg_eq_sum_support_of_deg_one h1, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same]
  rw [Finset.sum_congr rfl this]
  simp

theorem divisor_deg_nonneg_of_nonneg (h1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F)
    (hE : ∀ V, 0 ≤ E V) : 0 ≤ E.deg := by
  rw [deg_eq_sum_support_of_deg_one h1]; exact Finset.sum_nonneg fun V _ => hE V

section Split

variable (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
  (hSnn : ∀ V, 0 ≤ S V) (hSs : ∀ P, S (HPlace.push s P) = S P) (P : HPlace k F) (n : ℕ)
  (horb : GrdIsOrb s S P n)
include h1 hSnn hSs horb

theorem mem_grdEff_add_grdOrb_iff (N : ℕ) (E : HDiv k F) :
    E ∈ grdEff s (S + grdOrb s P n) N ↔ E ∈ grdEff s S N ∧ E P = 0 := by
  obtain ⟨hYs, hYS, hYP, hEo, hY01⟩ := grdOrb_support_properties s S hSs P n horb
  have hYnn := orb_nonneg s P n
  constructor
  · rintro ⟨hnn, hs, hoff, hdeg⟩
    refine ⟨⟨hnn, hs, fun V hV => hoff V ?_, hdeg⟩, hoff P ?_⟩
    · rw [Finsupp.add_apply]; have := hSnn V; have := hYnn V; omega
    · rw [Finsupp.add_apply, hYP]; have := hSnn P; omega
  · rintro ⟨⟨hnn, hs, hoff, hdeg⟩, hP⟩
    refine ⟨hnn, hs, fun V hV => ?_, hdeg⟩
    rw [Finsupp.add_apply] at hV
    by_cases hS : S V = 0
    · have hY : grdOrb s P n V ≠ 0 := by rw [hS, zero_add] at hV; exact hV
      rw [hEo E hs V hY, hP]
    · exact hoff V hS

theorem sub_grdOrb_mem_grdEff (N : ℕ) (E : HDiv k F) (hE : E ∈ grdEff s S N) (hP : E P ≠ 0) :
    n ≤ N ∧ E - grdOrb s P n ∈ grdEff s S (N - n) := by
  obtain ⟨hYs, hYS, hYP, hEo, hY01⟩ := grdOrb_support_properties s S hSs P n horb
  obtain ⟨hnn, hs, hoff, hdeg⟩ := hE
  have hnn' : ∀ V, 0 ≤ (E - grdOrb s P n) V := by
    intro V
    rw [Finsupp.sub_apply]
    rcases hY01 V with h | h
    · rw [h]; have := hnn V; omega
    · have e := hEo E hs V (by rw [h]; exact one_ne_zero)
      have := hnn P
      rw [h, e]; omega
  have hd : (E - grdOrb s P n).deg = (N : ℤ) - n := by
    change degHom k F (E - grdOrb s P n) = _
    rw [map_sub]
    change E.deg - (grdOrb s P n).deg = _
    rw [hdeg, deg_grdOrb h1]
  have h0 := divisor_deg_nonneg_of_nonneg h1 _ hnn'
  rw [hd] at h0
  have hnN : n ≤ N := by omega
  refine ⟨hnN, hnn', fun V => ?_, fun V hV => ?_, ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.sub_apply, hs, hYs]
  · rw [Finsupp.sub_apply, hoff V hV]
    rcases hY01 V with h | h
    · rw [h]; rfl
    · exact absurd (hYS V (by rw [h]; exact one_ne_zero)) hV
  · rw [hd]; push_cast [hnN]; ring

theorem add_grdOrb_mem_grdEff (N : ℕ) (hnN : n ≤ N) (E : HDiv k F) (hE : E ∈ grdEff s S (N - n)) :
    E + grdOrb s P n ∈ grdEff s S N ∧ (E + grdOrb s P n) P ≠ 0 := by
  obtain ⟨hYs, hYS, hYP, hEo, hY01⟩ := grdOrb_support_properties s S hSs P n horb
  have hYnn := orb_nonneg s P n
  obtain ⟨hnn, hs, hoff, hdeg⟩ := hE
  refine ⟨⟨fun V => ?_, fun V => ?_, fun V hV => ?_, ?_⟩, ?_⟩
  · rw [Finsupp.add_apply]; have := hnn V; have := hYnn V; omega
  · rw [Finsupp.add_apply, Finsupp.add_apply, hs, hYs]
  · rw [Finsupp.add_apply, hoff V hV]
    rcases hY01 V with h | h
    · rw [h]; rfl
    · exact absurd (hYS V (by rw [h]; exact one_ne_zero)) hV
  · change degHom k F (E + grdOrb s P n) = _
    rw [map_add]
    change E.deg + (grdOrb s P n).deg = _
    rw [hdeg, deg_grdOrb h1]; push_cast [hnN]; ring
  · rw [Finsupp.add_apply, hYP]; have := hnn P; omega

end Split

end G
end PadicSections
