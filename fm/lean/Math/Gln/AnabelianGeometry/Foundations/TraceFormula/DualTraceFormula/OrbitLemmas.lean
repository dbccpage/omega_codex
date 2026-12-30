import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem push_iterate_inj_of_lt_period (s : ConstantPreservingAut₃ k F) (P : HPlace k F) (n : ℕ)
    (hmin : ∀ j, 0 < j → j < n → (HPlace.push s)^[j] P ≠ P) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : (HPlace.push s)^[i] P = (HPlace.push s)^[j] P) : i = j := by
  have key : ∀ i j, i < j → j < n → (HPlace.push s)^[i] P = (HPlace.push s)^[j] P → False := by
    intro i j hij hjn h
    apply hmin (j - i) (by omega) (by omega)
    have e : (HPlace.push s)^[j] P = (HPlace.push s)^[i] ((HPlace.push s)^[j - i] P) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [e] at h
    exact ((HPlace.push_injective s).iterate i h).symm
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (key i j hij hj h).elim
  · exact hij
  · exact (key j i hij hi h.symm).elim

theorem grdOrb_apply_eq_ite (s : ConstantPreservingAut₃ k F) (P : HPlace k F) (n : ℕ)
    (hmin : ∀ j, 0 < j → j < n → (HPlace.push s)^[j] P ≠ P) (V : HPlace k F) :
    open Classical in grdOrb s P n V = if ∃ j, j < n ∧ (HPlace.push s)^[j] P = V then 1 else 0 := by
  classical
  unfold grdOrb
  rw [Finsupp.finsetSum_apply]
  split_ifs with hV
  · obtain ⟨j0, hj0, hjV⟩ := hV
    rw [Finset.sum_eq_single j0]
    · rw [hjV, Finsupp.single_eq_same]
    · intro b hb hbj
      rw [Finsupp.single_apply, if_neg]
      intro hb'
      exact hbj (push_iterate_inj_of_lt_period s P n hmin (Finset.mem_range.1 hb) hj0 (hb'.trans hjV.symm))
    · intro h; exact absurd (Finset.mem_range.2 hj0) h
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hV ⟨j, Finset.mem_range.1 hj, h⟩

theorem exists_push_iterate_eq_push_iff (s : ConstantPreservingAut₃ k F) (P : HPlace k F) (n : ℕ) (hn : 1 ≤ n)
    (hper : (HPlace.push s)^[n] P = P) (V : HPlace k F) :
    (∃ j, j < n ∧ (HPlace.push s)^[j] P = HPlace.push s V) ↔
      ∃ j, j < n ∧ (HPlace.push s)^[j] P = V := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨n - 1, by omega, HPlace.push_injective s ?_⟩
      rw [← Function.iterate_succ_apply' (HPlace.push s) (n - 1) P, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, hper]
      simpa using h
    · refine ⟨j - 1, by omega, HPlace.push_injective s ?_⟩
      rw [← Function.iterate_succ_apply' (HPlace.push s) (j - 1) P, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hj0, h]
  · rintro ⟨j, hj, h⟩
    by_cases hjn : j + 1 < n
    · exact ⟨j + 1, hjn, by rw [Function.iterate_succ_apply' (HPlace.push s) j P, h]⟩
    · refine ⟨0, by omega, ?_⟩
      have : j + 1 = n := by omega
      rw [Function.iterate_zero_apply, ← h, ← Function.iterate_succ_apply' (HPlace.push s) j P,
        Nat.succ_eq_add_one, this, hper]
