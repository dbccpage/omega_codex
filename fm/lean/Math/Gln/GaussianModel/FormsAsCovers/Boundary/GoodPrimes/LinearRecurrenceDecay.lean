import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Defs

namespace FormsAsCovers.Boundary.Good.Norms
open Polynomial Finset Filter
variable {P : Type} {E : Type*} [AddCommGroup E] [Module ℝ E] (ν : Norms P E) {D : P → ℝ} {t : E}

theorem sub_sum {ι : Type*} {s : Finset ι} {x : ι → E} {r : ι → ℝ} {a δ : ℝ} (h : ν.le D t a) (k : ∀ i ∈ s, ν.le D (x i) δ) :
    ν.le D (t - ∑ i ∈ s, r i • x i) (a + (∑ i ∈ s, |r i|) * δ) := by
  induction s using cons_induction with
  | empty => simpa
  | cons i s m ih =>
    rw [forall_mem_cons] at k
    convert ν.add (ih k.2) (ν.smul (-r i) k.1) using 1 <;> rw [sum_cons]
    · module
    · rw [abs_neg]; ring

theorem exists_growth {h : ℝ[X]} (ne : h ≠ 0) : ∃ A ≥ (1 : ℝ), ∀ D (x : ℤ → E), (∀ j : ℤ, ν.le D (∑ e ∈ h.support, h.coeff e • x (j + e)) 0) →
    ∀ (j : ℤ), ∀ δ ≥ 0, (∀ i ∈ Set.Icc j (j + h.natDegree), ν.le D (x i) δ) → ∀ l : ℕ, ∀ i ∈ Set.Icc (j - l) (j + h.natDegree + l), ν.le D (x i) (A ^ l * δ) := by
  obtain ⟨A, one, hA⟩ := ((eventually_ge_atTop 1).and (h.support.eventually_all.2 fun e _ =>
    eventually_ge_atTop (|(h.coeff e)⁻¹| * ∑ e ∈ h.support.erase e, |h.coeff e|))).exists
  refine ⟨A, one, fun D x r j δ hδ b l => ?_⟩
  induction l with
  | zero => simpa using b
  | succ l ih => ?_
  have step (i : ℤ) (e) (m : e ∈ h.support) (rest : ∀ e' ∈ h.support, e' ≠ e → i - e + e' ∈ Set.Icc (j - l) (j + h.natDegree + l)) :
      ν.le D (x i) (A ^ (l + 1) * δ) := by
    have := ν.smul (h.coeff e)⁻¹ (ν.sub_sum (r := h.coeff) (r (i - e)) fun e' m => ih _ (rest e' (mem_of_mem_erase m) (ne_of_mem_erase m)))
    rw [← add_sum_erase _ _ m, sub_add_cancel, add_sub_cancel_right, inv_smul_smul₀ (mem_support_iff.1 m)] at this
    exact ν.mono this le_rfl (by grw [zero_add, ← mul_assoc, hA e m, pow_succ', mul_assoc])
  intro i ⟨a, b⟩
  by_cases m : i ∈ Set.Icc (j - l) (j + h.natDegree + l)
  · exact ν.mono (ih i m) le_rfl (by gcongr; omega)
  obtain e | e : i = j - l - 1 ∨ i = j + h.natDegree + l + 1 := by grind
  · exact step i _ (natTrailingDegree_mem_support_of_nonzero ne) fun e m _ => by
      have := natTrailingDegree_le_of_mem_supp e m; have := le_natDegree_of_mem_supp e m; grind
  · exact step i _ (natDegree_mem_support_of_nonzero ne) fun e m _ => by have := le_natDegree_of_mem_supp e m; grind

theorem _root_.FormsAsCovers.Boundary.Good.exists_absorb {b : ℝ} (hb : 1 < b) {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∃ l : ℕ, ∀ C, ∀ᶠ J : ℕ in atTop, C * A ^ J * ((b ^ J) ^ (l + 1))⁻¹ ≤ ((b ^ J) ^ k)⁻¹ := by
  obtain ⟨l, lt⟩ := pow_unbounded_of_one_lt A hb
  refine ⟨l + k, fun C => ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop C).mono fun J le => ?_⟩
  grw [le, lt.le]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Boundary.Good.Norms
