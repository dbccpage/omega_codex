import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniDiagonalConjugation

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShintaniRecursionProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem mem_integralGL_iff_valuation_le {g : GL (Fin n) (v.adicCompletion k)} : g ∈ KO v n ↔ ∀ a b, Valued.v (g.val a b) ≤ 1 ∧ Valued.v (g.inv a b) ≤ 1 :=
  ⟨by rintro ⟨h, rfl⟩ a b; exact ⟨(h.val a b).2, (h.inv a b).2⟩, fun h =>
    have i := Matrix.map_injective (m := Fin n) (n := Fin n) (v.adicCompletionIntegers k).subtype_injective
    ⟨⟨of fun a b => ⟨_, (h a b).1⟩, of fun a b => ⟨_, (h a b).2⟩, i (Matrix.map_mul.trans (g.val_inv.trans (by simp))),
      i (Matrix.map_mul.trans (g.inv_val.trans (by simp)))⟩, rfl⟩⟩

theorem unipotent_mem_integralGL_of_valuation_le {N : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (h) (i : ∀ a b, Valued.v (N a b) ≤ 1) : un N h ∈ KO v n :=
  mem_integralGL_iff_valuation_le.2 fun a b =>
    have : Valued.v ((1 : Matrix _ _ (v.adicCompletion k)) a b) ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    ⟨Valuation.map_add_le _ this (i a b), Valuation.map_sub_le _ this (i a b)⟩

theorem v_zpow {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (l : ℤ) : Valued.v (ϖ ^ l).val = WithZero.exp (-l) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]; simp

theorem v_zpow_le {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) {l : ℤ} (hl : 0 ≤ l) : Valued.v (ϖ ^ l).val ≤ 1 := by
  rw [v_zpow h, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem sup_single {R : Type} [CommRing R] (y : GL (Fin n) R) (i i' : Fin n) (hii : i.val + 1 = i'.val)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → a ≠ i → y.val a b = 0) : sup 0 y = y.val i i' := by
  unfold sup
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i', if_pos ⟨Nat.zero_le _, hii⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨_, e⟩
    exact hb (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · exact h a b e.2 ha
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sup_int (y : GL (Fin n) (v.adicCompletion k))
    (h : ∀ a b : Fin n, a.val + 1 = b.val → y.val a b ∈ v.adicCompletionIntegers k) :
    sup 0 y ∈ v.adicCompletionIntegers k := by
  unfold sup
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  split_ifs with e
  · exact h a b e.2
  · exact zero_mem _

variable (ψ : AddChar (v.adicCompletion k) ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ)

theorem whittaker_diagonal_mul_unipotent (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (t : Fin n → (v.adicCompletion k)ˣ)
    {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) (g) :
    W (dg t * u * g) = ψ (sup 0 (dg t * u * (dg t)⁻¹)) * W (dg t * g) := by
  rw [← hW _ _ (unipotent_diagonal_conj₄ t hu)]
  congr 1
  group

theorem zero_part {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (hψ : ∃ x ∈ v.adicCompletionIntegers k, ψ (x / ϖ) ≠ 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (hK : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g)
    (l : Fin n → ℤ) (h : ¬ Antitone l) : W (dg fun j => ϖ ^ l j) = 0 := by
  obtain ⟨i, i', hii, hl⟩ := adj h
  obtain ⟨x, hx, hx1⟩ := hψ
  have hne : i' ≠ i := fun e => by rw [e] at hii; omega
  set c : v.adicCompletion k := x * (ϖ ^ (l i' - l i - 1)).val with hc
  have hcv : Valued.v c ≤ 1 := by
    rw [hc, map_mul]
    exact mul_le_one' hx (v_zpow_le hϖ (by omega))
  have hNN : Matrix.single i i' c * Matrix.single i i' c = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hne _
  set u := un (Matrix.single i i' c) hNN with hu
  have huv : ∀ a b, u.val a b = (1 : Matrix _ _ (v.adicCompletion k)) a b + Matrix.single i i' c a b := fun a b => rfl
  have huK : u ∈ KO v n := unipotent_mem_integralGL_of_valuation_le _ fun a b => by
    rw [Matrix.single_apply]; split_ifs
    · exact hcv
    · simp
  have huU : Uni u := by
    intro a b hab
    rw [huv, Matrix.single_apply, if_neg, add_zero, Matrix.one_apply]
    rintro ⟨rfl, rfl⟩
    have : i'.val ≤ i.val := hab
    omega
  have e0 : (ϖ ^ l i * (ϖ ^ l i')⁻¹ * ϖ ^ (l i' - l i - 1) : (v.adicCompletion k)ˣ) = ϖ⁻¹ := by
    rw [← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add, ← _root_.zpow_neg_one]
    congr 1
    ring
  have e1 : sup 0 (dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹) = x / ϖ := by
    rw [sup_single _ i i' hii, diagonal_conj_apply₅, huv, Matrix.one_apply, if_neg hne.symm, zero_add, Matrix.single_apply,
      if_pos ⟨rfl, rfl⟩, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← e0, hc]
    · push_cast; ring
    · intro a b hab ha
      have hab' : a ≠ b := fun e => by rw [e] at hab; omega
      rw [diagonal_conj_apply₅, huv, Matrix.one_apply, if_neg hab', Matrix.single_apply, if_neg (fun e => ha e.1.symm), add_zero, mul_zero]
  have e2 := whittaker_diagonal_mul_unipotent ψ W hW (fun j => ϖ ^ l j) huU 1
  rw [mul_one, mul_one, hK u huK, e1] at e2
  by_contra h0
  exact hx1 (mul_right_cancel₀ h0 (by rw [one_mul]; exact e2.symm))

theorem W_int {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ : ∀ x ∈ v.adicCompletionIntegers k, ψ x = 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (l : Fin n → ℤ) (h : Antitone l)
    {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) (huK : u ∈ KO v n) (g) :
    W ((dg fun j => ϖ ^ l j) * (u * g)) = W ((dg fun j => ϖ ^ l j) * g) := by
  rw [← mul_assoc, whittaker_diagonal_mul_unipotent ψ W hW _ hu, hψ, one_mul]
  refine sup_int _ fun a b hab => ?_
  rw [diagonal_conj_apply₅]
  have hab' : a ≤ b := by
    have : a.val ≤ b.val := by omega
    exact this
  have e : (ϖ ^ l a * (ϖ ^ l b)⁻¹ : (v.adicCompletion k)ˣ) = ϖ ^ (l a - l b) := (_root_.zpow_sub _ _ _).symm
  rw [e]
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
  exact mul_le_one' (v_zpow_le hϖ (by have := h hab'; omega)) (mem_integralGL_iff_valuation_le.1 huK a b).1

end GeneralLinearForms.Proofs₂.ShintaniRecursionProof
