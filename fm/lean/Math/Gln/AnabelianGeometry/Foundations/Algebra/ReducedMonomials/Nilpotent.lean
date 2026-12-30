import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Dimension

namespace PadicSections
namespace G

open Submodule

theorem hNil_holds : NilpotentIdealPowerVanishes := by
  intro k S _ _ _ p n c hp hnil hc
  classical
  set V : Submodule k S := Submodule.span k (Set.range c) with hV
  set P : Submodule k S := reducedMonomialSpan (k := k) p n c with hP
  set I : Ideal S := Ideal.span (Set.range c) with hIdef
  have hVP0 : V ≤ P := span_le_reducedMonomialSpan (k := k) p n c hp hc
  have hPP : P * P ≤ P := reducedMonomialSpan_mul_le (k := k) p n c hp hc
  have h1P : (1 : S) ∈ P := one_mem_reducedMonomialSpan (k := k) p n c hp
  have hVP : V * P ≤ P :=
    Submodule.mul_le.2 fun a ha b hb => hPP (Submodule.mul_mem_mul (hVP0 ha) hb)
  have hI : IsNilpotent I := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical ⟨Finset.univ.image c, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩).2 ?_
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hnil i
  obtain ⟨M, hM⟩ := hI
  have hVI1 : ∀ b ∈ V, b ∈ I := fun b hb =>
    (Submodule.span_le.2 (fun x hx => Ideal.subset_span hx) : V ≤ I.restrictScalars k) hb
  have hVI : ∀ m, ∀ x ∈ V ^ m, x ∈ I ^ m := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      rw [pow_succ] at hx ⊢
      exact Submodule.mul_induction_on hx
        (fun a ha b hb => Ideal.mul_mem_mul (ih a ha) (hVI1 b hb))
        (fun _ _ hx hy => add_mem hx hy)
  let N : ℕ → Submodule k S := fun m => V ^ m * P
  have hN0 : N 0 = P := by simp [N]
  have hNs : ∀ m, N (m + 1) = V * N m := fun m => by
    simp only [N]; rw [pow_succ', mul_assoc]
  have hanti1 : ∀ m, N (m + 1) ≤ N m := fun m => by
    simp only [N]
    rw [pow_succ, mul_assoc]
    exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (hVP hb)
  have hanti : Antitone N := antitone_nat_of_succ_le hanti1
  have hNM : N M = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have : a ∈ I ^ M := hVI M a ha
    rw [hM] at this
    have ha0 : a = 0 := by simpa using this
    simp [ha0]
  have hNP : ∀ m, N m ≤ P := fun m => hN0 ▸ hanti (Nat.zero_le m)
  have hstab : ∀ m, N (m + 1) = N m → N m = ⊥ := by
    intro m h
    have hj : ∀ j, N (m + j) = N m := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj => rw [← add_assoc, hNs, ihj, ← hNs, h]
    rw [← hj M, eq_bot_iff, ← hNM]
    exact hanti (by omega)
  have hchain : ∀ m, N m = ⊥ ∨ m + Module.finrank k (N m) ≤ Module.finrank k P := by
    intro m
    induction m with
    | zero => right; rw [hN0]; omega
    | succ m ih =>
      rcases ih with h | h
      · left; exact eq_bot_iff.2 (h ▸ hanti1 m)
      · by_cases he : N (m + 1) = N m
        · left; rw [he]; exact hstab m he
        · right
          have : FiniteDimensional k (N m) := Submodule.finiteDimensional_of_le (hNP m)
          have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hanti1 m) he)
          omega
  have hNbot : N (p ^ n) = ⊥ := by
    rcases hchain (p ^ n) with h | h
    · exact h
    · have hfr : Module.finrank k P ≤ p ^ n := finrank_reducedMonomialSpan (k := k) p n c
      have : FiniteDimensional k (N (p ^ n)) := Submodule.finiteDimensional_of_le (hNP _)
      have h0 : Module.finrank k (N (p ^ n)) = 0 := by omega
      exact Submodule.finrank_eq_zero.1 h0
  have hVbot : V ^ (p ^ n) = ⊥ := by
    rw [eq_bot_iff, ← hNbot]
    intro x hx
    have := Submodule.mul_mem_mul hx h1P
    rwa [mul_one] at this
  have hIV : ∀ m, I ^ m ≤ Ideal.span ((V ^ m : Submodule k S) : Set S) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      refine Ideal.subset_span ?_
      exact ⟨1, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [hIdef, Ideal.span_mul_span']
      refine Ideal.span_mono ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [pow_succ]
      exact Submodule.mul_mem_mul ha (Submodule.subset_span hb)
  rw [eq_bot_iff]
  refine (hIV (p ^ n)).trans ?_
  rw [hVbot]
  simp

end G
end PadicSections
