import Gln.ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.NoSmallSubgroups

set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator

namespace ArtinGaloisProofs.e_jordan

variable {n : ℕ}

theorem norm_commutator_sub_one_eq (c x y : GL (Fin n) ℂ) (hxy : c * (y * x) = x * y)
    (hu : ((y * x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖(c : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
      ‖(x : Matrix (Fin n) (Fin n) ℂ) * y - y * x‖ := by
  rw [← norm_mul_unitary_matrix _ _ hu, Matrix.sub_mul, Matrix.one_mul, ← Units.val_mul, hxy, Units.val_mul,
    Units.val_mul]

theorem comm_le (a b : Matrix (Fin n) (Fin n) ℂ) :
    ‖a * b - b * a‖ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := by
  have e : a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by noncomm_ring
  rw [e]
  calc _ ≤ ‖(a - 1) * (b - 1)‖ + ‖(b - 1) * (a - 1)‖ := norm_sub_le _ _
    _ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖b - 1‖ * ‖a - 1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem comm_le_u (a u : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖a * u - u * a‖ ≤ 2 * ‖a - 1‖ := by
  have e : a * u - u * a = (a - 1) * u - u * (a - 1) := by noncomm_ring
  rw [e]
  calc _ ≤ ‖(a - 1) * u‖ + ‖u * (a - 1)‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul_unitary_matrix _ _ hu, norm_unitary_mul_matrix _ _ hu]; ring

theorem small_comm (H : Subgroup (GL (Fin n) ℂ)) [Finite H]
    (hU : ∀ h ∈ H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ a ∈ H, ∀ b ∈ H, ‖(a : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 →
      ‖(b : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 → a * b = b * a := by
  let d : GL (Fin n) ℂ → ℝ := fun g => ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖
  have wf : WellFounded (fun x y : H => d x < d y) := by
    have : IsTrans H (fun x y : H => d x < d y) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun x y : H => d x < d y) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ x : H, ∀ b ∈ H, d x < 1 / 2 → d b < 1 / 2 → (x : GL (Fin n) ℂ) * b = b * x := by
    intro x
    refine wf.induction (C := fun x : H => ∀ b ∈ H, d x < 1 / 2 → d b < 1 / 2 →
      (x : GL (Fin n) ℂ) * b = b * x) x ?_
    intro x ih b hb hx hbd
    rcases (norm_nonneg (((x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)).eq_or_lt with h0 | hpos
    · have : (x : GL (Fin n) ℂ) = 1 := by
        apply Units.ext
        rw [Units.val_one]
        exact sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      rw [this, one_mul, mul_one]
    set c : GL (Fin n) ℂ := x * b * (x : GL (Fin n) ℂ)⁻¹ * b⁻¹ with hc
    have hcH : c ∈ H := H.mul_mem (H.mul_mem (H.mul_mem x.2 hb) (H.inv_mem x.2)) (H.inv_mem hb)
    have hdc : d c < d x := by
      have e1 := norm_commutator_sub_one_eq c x b (by rw [hc]; group) (hU _ (H.mul_mem hb x.2))
      have e2 := comm_le ((x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (b : Matrix (Fin n) (Fin n) ℂ)
      show ‖(c : Matrix (Fin n) (Fin n) ℂ) - 1‖ < _
      rw [e1]
      have : 2 * d x * d b < d x := by nlinarith
      exact lt_of_le_of_lt e2 this
    have hcb : c * b = b * c := ih ⟨c, hcH⟩ hdc b hb (hdc.trans hx) hbd
    have hpow : ∀ j : ℤ, c ^ j * (b ^ j * x) = x * b ^ j := by
      intro j
      have e1 : (x : GL (Fin n) ℂ) * b * (x : GL (Fin n) ℂ)⁻¹ = c * b := by rw [hc]; group
      have e2 : (x : GL (Fin n) ℂ) * b ^ j * (x : GL (Fin n) ℂ)⁻¹ = c ^ j * b ^ j := by
        rw [← conj_zpow, e1, (Commute.mul_zpow hcb j)]
      calc c ^ j * (b ^ j * x) = (c ^ j * b ^ j) * x := by group
        _ = _ := by rw [← e2]; group
    let K : Subgroup (GL (Fin n) ℂ) := Subgroup.zpowers c
    have hKH : K ≤ H := (Subgroup.zpowers_le).2 hcH
    have : Finite K := Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
    have hK : ∀ k ∈ K, ‖((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 := by
      intro k hk
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hbj : b ^ j ∈ H := H.zpow_mem hb j
      rw [norm_commutator_sub_one_eq (c ^ j) x (b ^ j) (hpow j) (hU _ (H.mul_mem hbj x.2))]
      calc _ ≤ 2 * d x := comm_le_u _ _ (hU _ hbj)
        _ < 1 := by linarith
    have hc1 : c = 1 := nss K hK c (Subgroup.mem_zpowers c)
    calc (x : GL (Fin n) ℂ) * b = c * (b * x) := by rw [hc]; group
      _ = b * x := by rw [hc1, one_mul]
  intro a ha b hb hab hbb
  exact key ⟨a, ha⟩ b hb hab hbb

end ArtinGaloisProofs.e_jordan
