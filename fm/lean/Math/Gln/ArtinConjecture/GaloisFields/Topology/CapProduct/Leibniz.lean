import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapProductCycle

def sk (k j : ℕ) : ℕ := if j < k then j else j + 1

theorem sk_val {p : ℕ} (i : Fin (p + 1)) (b : Fin p) : (i.succAbove b).val = sk i.val b.val := by
  unfold sk Fin.succAbove
  by_cases h : b.castSucc < i
  · have h' : b.val < i.val := h
    simp [h, h']
  · have h' : ¬ b.val < i.val := h
    simp [h, h']

theorem leibniz {H ι : Type} [Fintype ι] (u : ℕ → H) (n m : ℕ) (T : (Fin m → H) → ι → ℂ)
    (F : (Fin (n + 1) → H) → ι → ℂ)
    (hF : ∑ k ∈ Finset.range (n + 2), ((-1 : ℂ) ^ k) • F (fun a => u (sk k a.val)) = 0) :
    ∑ k ∈ Finset.range (n + m + 1), (-1 : ℂ) ^ k * (T (fun b => u (sk k (n + b.val))) ⬝ᵥ F (fun a => u (sk k a.val))) =
    (-1 : ℂ) ^ n * ∑ i ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ i * (T (fun b => u (n + sk i b.val)) ⬝ᵥ F (fun a => u a.val)) := by
  rw [show n + m + 1 = n + 1 + m from by omega, Finset.sum_range_add, Finset.sum_range_succ' _ m, mul_add,
    Finset.mul_sum, add_comm ((∑ i ∈ Finset.range m, _ : ℂ))]
  congr 1
  · have hT : ∀ k ∈ Finset.range (n + 1), (fun b : Fin m => u (sk k (n + b.val))) = fun b => u (n + sk 0 b.val) := by
      intro k hk
      funext b
      have := Finset.mem_range.1 hk
      simp only [sk]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
    rw [Finset.sum_congr rfl fun k hk => by rw [hT k hk]]
    rw [Finset.sum_range_succ] at hF
    have hl : (fun a : Fin (n + 1) => u (sk (n + 1) a.val)) = fun a => u a.val := by
      funext a
      simp only [sk]
      rw [if_pos a.isLt]
    rw [hl, add_eq_zero_iff_eq_neg] at hF
    have h := congrArg (fun w => T (fun b => u (n + sk 0 b.val)) ⬝ᵥ w) hF
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_neg] at h
    rw [h]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (fun a : Fin (n + 1) => u (sk (n + 1 + j) a.val)) = fun a => u a.val := by
      funext a
      have := a.isLt
      simp only [sk]
      rw [if_pos (by omega)]
    have e2 : (fun b : Fin m => u (sk (n + 1 + j) (n + b.val))) = fun b => u (n + sk (j + 1) b.val) := by
      funext b
      simp only [sk]
      split_ifs <;> first | rfl | omega
    rw [e1, e2]
    ring

theorem int_to_complex {ι Y : Type} (s : Finset ι) (c : ι → ℤ) (t : ι → Y) (f : Y → ℂ)
    (h : ∀ φ : ℂ → ℤ, φ 0 = 0 → ∑ i ∈ s, c i * φ (f (t i)) = 0) : ∑ i ∈ s, (c i : ℂ) * f (t i) = 0 := by
  let M : Submodule ℤ ℂ := Submodule.span ℤ (s.image fun i => f (t i) : Set ℂ)
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Finset.finite_toSet _)
  let b := Module.Free.chooseBasis ℤ M
  have hm : ∀ i : s, f (t i) ∈ M := fun i => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, i.2, rfl⟩))
  have hz : ∑ i : s, c i • (⟨f (t i), hm i⟩ : M) = 0 := by
    refine b.ext_elem fun j => ?_
    have hj := h (fun x => if hx : x ∈ M then b.repr ⟨x, hx⟩ j else 0) (by
      rw [dif_pos M.zero_mem]
      exact congrArg (fun w => w j) (map_zero b.repr))
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero,
      Finsupp.zero_apply]
    rw [← Finset.sum_coe_sort] at hj
    refine Eq.trans ?_ hj
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos (hm i)]
  have h2 := congrArg (Subtype.val : M → ℂ) hz
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, zsmul_eq_mul] at h2
  rw [← Finset.sum_coe_sort]
  exact h2

end ArtinGaloisProofs.CapProductCycle
