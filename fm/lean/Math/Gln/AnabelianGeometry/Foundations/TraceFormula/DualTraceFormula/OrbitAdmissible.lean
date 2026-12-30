import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem divisor_apply_push_iterate_of_invariant {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (S : HDiv k F) (hSs : ∀ P, S (HPlace.push s P) = S P) (P : HPlace k F) (j : ℕ) :
    S ((HPlace.push s)^[j] P) = S P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hSs, ih]

theorem addOrbitAdmissible_holds : AddOrbitPreservesAdmissible := by
  intro k F _ _ _ _ p a s C hset S D H hadm P n horb
  classical
  obtain ⟨hS1, hS0, hSD, hSs, hDs, hH, hHs⟩ := hadm
  obtain ⟨hn, hper, hmin, hSP⟩ := horb
  have hval := grdOrb_apply_eq_ite s P n hmin
  have hY01 : ∀ V, grdOrb s P n V = 0 ∨ grdOrb s P n V = 1 := fun V => by
    rw [hval]; split_ifs <;> simp
  have hYS : ∀ V, grdOrb s P n V = 1 → S V = 0 := by
    intro V hV
    rw [hval] at hV
    split_ifs at hV with h
    · obtain ⟨j, _, rfl⟩ := h
      rw [divisor_apply_push_iterate_of_invariant s S hSs, hSP]
    · omega
  have hYs : ∀ V, grdOrb s P n (HPlace.push s V) = grdOrb s P n V := fun V => by
    rw [hval, hval]
    by_cases h : ∃ j, j < n ∧ (HPlace.push s)^[j] P = V
    · rw [if_pos ((exists_push_iterate_eq_push_iff s P n hn hper V).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((exists_push_iterate_eq_push_iff s P n hn hper V).1 h')), if_neg h]
  have hSnn : ∀ V, 0 ≤ S V := fun V => by rcases hS1 V with h | h <;> omega
  have hYnn : ∀ V, 0 ≤ grdOrb s P n V := fun V => by rcases hY01 V with h | h <;> omega
  have hp2 : 2 ≤ p ^ a := by
    have := hset.1.two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) hset.2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hHs⟩, ?_⟩
  · intro V
    rw [Finsupp.add_apply]
    rcases hY01 V with h | h
    · rw [h, add_zero]; exact hS1 V
    · right; rw [hYS V h, h]; rfl
  · intro h
    apply hS0
    ext V
    have h1 := congrArg (fun E : HDiv k F => E V) h
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
    have := hSnn V; have := hYnn V
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · intro V hV
    rw [Finsupp.add_apply] at hV ⊢
    have := hSnn V; have := hYnn V
    have hSV : S V = 0 := by omega
    rw [hSD V hSV]; omega
  · intro V; rw [Finsupp.add_apply, Finsupp.add_apply, hSs, hYs]
  · intro V; rw [Finsupp.add_apply, Finsupp.add_apply, hDs, hYs]
  · refine riemannRochSpace_mono₄ ?_ hH
    intro V
    have := hYnn V
    have hq : (1 : ℤ) ≤ ((p ^ a - 1 : ℕ) : ℤ) := by
      have : 1 ≤ p ^ a - 1 := by omega
      exact_mod_cast this
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith
  · have hF := hset.2.2.2.1
    change degHom k F (D + grdOrb s P n) = degHom k F D + n
    rw [map_add]
    congr 1
    unfold grdOrb
    rw [map_sum]
    have : ∀ j ∈ Finset.range n,
        degHom k F (Finsupp.single ((HPlace.push s)^[j] P) (1 : ℤ)) = 1 := fun j _ =>
      deg_single_of_isFunField hF _ 1
    rw [Finset.sum_congr rfl this]
    simp

end G
end PadicSections
