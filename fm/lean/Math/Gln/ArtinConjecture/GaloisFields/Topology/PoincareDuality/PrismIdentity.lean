import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
import Mathlib
set_option autoImplicit false
open ArtinGaloisProofs.CapProductCycle
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality

variable {α : Type}

def gl (c i : ℕ) (u x : ℕ → α) : ℕ → α := fun k => if k ≤ i then u (c + k) else x k

def prism (J : ℕ → ℕ → (ℕ → α) → (ℕ → α) → ℂ) (P : (ℕ → α) → ℂ) (d i : ℕ) (u w : ℕ → α) : ℂ :=
  J (d - i) (i + 1) u w * P (gl (d - 1 - i) i u fun k => w (k - 1))

def diag (J : ℕ → ℕ → (ℕ → α) → (ℕ → α) → ℂ) (P : (ℕ → α) → ℂ) (d i : ℕ) (u x : ℕ → α) : ℂ :=
  J (d - i) (i + 1) u x * P (gl (d - 1 - i) i u x)

def side (J : ℕ → ℕ → (ℕ → α) → (ℕ → α) → ℂ) (P : (ℕ → α) → ℂ) (d i : ℕ) (x u : ℕ → α) : ℂ :=
  J (d - 1 - i) (i + 2) u x * P (gl (d - 2 - i) i u x)

variable (S : α → Prop) (J : ℕ → ℕ → (ℕ → α) → (ℕ → α) → ℂ) (P : (ℕ → α) → ℂ) (d m : ℕ)

theorem side_bdry (hmd : m < d)
    (hJc : ∀ r b u u' x x', (∀ l < r, u l = u' l) → (∀ l < b, x l = x' l) → J r b u x = J r b u' x')
    (hJb : ∀ r b u x, r + (b + 1) = d + 2 → (∀ l < r, S (u l)) → (∀ l < b + 1, S (x l)) →
      ∑ l ∈ Finset.range r, (-1 : ℂ) ^ l * J (r - 1) (b + 1) (fun k => u (sk l k)) x =
        ∑ j ∈ Finset.range (b + 1), (-1 : ℂ) ^ (r + j) * J r b u fun k => x (sk j k))
    (hPc : ∀ f f' : ℕ → α, (∀ l < m + 1, f l = f' l) → P f = P f')
    (hP : ∀ f : ℕ → α, (∀ l < m + 2, S (f l)) → ∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ k * P (fun l => f (sk k l)) = 0)
    (u x : ℕ → α) (hu : ∀ l < d, S (u l)) (hx : ∀ l < m + 1, S (x l)) (i : ℕ) (hi : i < m) :
    (-1 : ℂ) ^ (d + i) * ∑ k ∈ Finset.range d, (-1 : ℂ) ^ k * side J P d i x (fun l => u (sk k l)) =
      -((-1 : ℂ) ^ i * diag J P d i u x) + (-1 : ℂ) ^ (i + 1) * diag J P d (i + 1) u x +
      (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j * prism J P d i u (fun k => x (sk j k)) +
       ∑ j ∈ Finset.Ico (i + 2) (m + 1), (-1 : ℂ) ^ j * prism J P d (i + 1) u (fun k => x (sk j k))) := by
  obtain ⟨c, hc⟩ : ∃ c, d = c + i + 2 := ⟨d - 2 - i, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, m = i + 1 + e := ⟨m - 1 - i, by omega⟩
  subst hc he
  have n1 : c + i + 2 - 1 - i = c + 1 := by omega
  have n2 : c + i + 2 - 2 - i = c := by omega
  have n3 : c + i + 2 - i = c + 2 := by omega
  have n4 : c + i + 2 - (i + 1) = c + 1 := by omega
  have n5 : c + i + 2 - 1 - (i + 1) = c := by omega
  simp only [side, diag, prism, n1, n2, n3, n4, n5]
  set f : ℕ → α := fun k => if k ≤ i + 1 then u (c + k) else x (k - 1) with hf
  have hP0 := hP f fun l hl => by
    simp only [f]; split_ifs
    · exact hu _ (by omega)
    · exact hx _ (by omega)
  have hB := hJb (c + 2) (i + 1) u x (by omega) (fun l hl => hu _ (by omega)) (fun l hl => hx _ (by omega))
  rw [show c + 2 - 1 = c + 1 from rfl] at hB
  set P0 := P (fun l => f (sk 0 l)) with hP0d
  set Jx := J (c + 1) (i + 2) u x with hJx
  have low : ∀ k ∈ Finset.range (c + 1), (-1 : ℂ) ^ k * (J (c + 1) (i + 2) (fun l => u (sk k l)) x *
      P (gl c i (fun l => u (sk k l)) x)) = (-1 : ℂ) ^ k * J (c + 1) (i + 2) (fun l => u (sk k l)) x * P0 := by
    intro k hk
    rw [mul_assoc]
    congr 2
    refine hPc _ _ fun l _ => ?_
    have := Finset.mem_range.1 hk
    simp only [gl, f, sk, Nat.not_lt_zero, if_false]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  have high : ∀ t ∈ Finset.range (i + 1), (-1 : ℂ) ^ (c + 1 + t) * (J (c + 1) (i + 2) (fun l => u (sk (c + 1 + t) l)) x *
      P (gl c i (fun l => u (sk (c + 1 + t) l)) x)) =
      (-1 : ℂ) ^ c * Jx * ((-1 : ℂ) ^ (t + 1) * P fun l => f (sk (t + 1) l)) := by
    intro t ht
    have := Finset.mem_range.1 ht
    rw [hJc _ _ (fun l => u (sk (c + 1 + t) l)) u x x
      (fun l hl => by simp only [sk]; rw [if_pos (by omega)]) (fun _ _ => rfl),
      hPc (gl c i (fun l => u (sk (c + 1 + t) l)) x) (fun l => f (sk (t + 1) l)) fun l _ => by
        simp only [gl, f, sk]
        split_ifs <;> first | rfl | (congr 1; omega) | omega]
    rw [show c + 1 + t = c + (t + 1) by omega, pow_add]
    ring
  have hlast : J (c + 1) (i + 2) (fun l => u (sk (c + 1) l)) x = Jx :=
    hJc _ _ _ _ _ _ (fun l hl => by simp only [sk]; rw [if_pos hl]) (fun _ _ => rfl)
  rw [show c + i + 2 = c + 1 + (i + 1) by omega, Finset.sum_range_add _ (c + 1) (i + 1), Finset.sum_congr rfl low,
    Finset.sum_congr rfl high, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_range_succ _ (c + 1), hlast] at hB
  rw [show i + 1 + e + 2 = i + 2 + (e + 1) by omega, Finset.sum_range_add _ (i + 2) (e + 1),
    Finset.sum_range_succ' _ (i + 1), pow_zero, one_mul, ← hP0d, Finset.sum_range_succ' _ e, add_zero] at hP0
  rw [Finset.sum_range_succ _ (i + 1)] at hB
  have eM : P (fun l => f (sk (i + 2) l)) = P (gl c (i + 1) u x) := hPc _ _ fun l _ => by
    simp only [gl, f, sk]; split_ifs <;> first | rfl | (congr 1; omega) | omega
  have e0 : P (gl (c + 1) i u x) = P0 := hPc _ _ fun l _ => by
    simp only [gl, f, sk, Nat.not_lt_zero, if_false]; split_ifs <;> first | rfl | (congr 1; omega) | omega
  have eJ : J (c + 2) (i + 1) u (fun k => x (sk (i + 1) k)) = J (c + 2) (i + 1) u x :=
    hJc _ _ _ _ _ _ (fun _ _ => rfl) fun l hl => by simp only [sk]; rw [if_pos hl]
  have eA : ∀ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j * (J (c + 2) (i + 1) u (fun k => x (sk j k)) *
      P (gl (c + 1) i u fun k => x (sk j (k - 1)))) =
      (-1 : ℂ) ^ j * J (c + 2) (i + 1) u (fun k => x (sk j k)) * P0 := fun j hj => by
    rw [mul_assoc, hPc (gl (c + 1) i u fun k => x (sk j (k - 1))) (fun l => f (sk 0 l)) fun l _ => by
      have := Finset.mem_range.1 hj
      simp only [gl, f, sk, Nat.not_lt_zero, if_false]; split_ifs <;> first | rfl | (congr 1; omega) | omega]
  have eB : ∀ s ∈ Finset.range e, (-1 : ℂ) ^ (i + 2 + s) * (J (c + 1) (i + 1 + 1) u (fun k => x (sk (i + 2 + s) k)) *
      P (gl c (i + 1) u fun k => x (sk (i + 2 + s) (k - 1)))) =
      (-1 : ℂ) ^ (i + 1) * Jx * ((-1 : ℂ) ^ (s + 1) * P fun l => f (sk (i + 2 + (s + 1)) l)) := fun s hs => by
    rw [hJc _ _ u u (fun k => x (sk (i + 2 + s) k)) x (fun _ _ => rfl)
      (fun l hl => by simp only [sk]; rw [if_pos (by omega)]),
      hPc (gl c (i + 1) u fun k => x (sk (i + 2 + s) (k - 1))) (fun l => f (sk (i + 2 + (s + 1)) l)) fun l _ => by
        simp only [gl, f, sk]; split_ifs <;> first | rfl | (congr 1; omega) | omega,
      show i + 2 + s = i + 1 + (s + 1) by omega, pow_add _ (i + 1)]
    simp only [Jx]
    ring
  rw [Finset.sum_congr rfl eA, Finset.sum_Ico_eq_sum_range, show i + 1 + e + 1 - (i + 2) = e by omega,
    Finset.sum_congr rfl eB, ← Finset.sum_mul, ← Finset.mul_sum, e0, ← eM]
  simp only [pow_add, pow_two, neg_mul_neg, one_mul, mul_one, mul_neg, neg_neg, pow_one, neg_mul, mul_assoc,
    ← Finset.mul_sum, Finset.sum_neg_distrib] at hP0 hB ⊢
  rw [eJ] at hB
  rcases neg_one_pow_eq_or (R := ℂ) c with ha | ha <;> rcases neg_one_pow_eq_or (R := ℂ) i with hb | hb <;>
    simp only [ha, hb] at hP0 hB ⊢ <;>
    first | linear_combination P0 * hB + Jx * hP0 | linear_combination (-P0) * hB + Jx * hP0

theorem prism_id (hmd : m < d)
    (hJc : ∀ r b u u' x x', (∀ l < r, u l = u' l) → (∀ l < b, x l = x' l) → J r b u x = J r b u' x')
    (hJb : ∀ r b u x, r + (b + 1) = d + 2 → (∀ l < r, S (u l)) → (∀ l < b + 1, S (x l)) →
      ∑ l ∈ Finset.range r, (-1 : ℂ) ^ l * J (r - 1) (b + 1) (fun k => u (sk l k)) x =
        ∑ j ∈ Finset.range (b + 1), (-1 : ℂ) ^ (r + j) * J r b u fun k => x (sk j k))
    (hPc : ∀ f f' : ℕ → α, (∀ l < m + 1, f l = f' l) → P f = P f')
    (hP : ∀ f : ℕ → α, (∀ l < m + 2, S (f l)) → ∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ k * P (fun l => f (sk k l)) = 0)
    (u x : ℕ → α) (hu : ∀ l < d, S (u l)) (hx : ∀ l < m + 1, S (x l)) :
    ∑ i ∈ Finset.range m, (-1 : ℂ) ^ (d + i) * ∑ k ∈ Finset.range d, (-1 : ℂ) ^ k * side J P d i x (fun l => u (sk k l)) =
      -(J d 1 u x * P x) + (-1 : ℂ) ^ m * diag J P d m u x +
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * prism J P d i u (fun k => x (sk j k)) := by
  rw [Finset.sum_congr rfl fun i hi => side_bdry S J P d m hmd hJc hJb hPc hP u x hu hx i (Finset.mem_range.1 hi)]
  have h0 := hP (fun k => if k = 0 then u (d - 1) else x (k - 1)) fun l hl => by
    split_ifs
    · exact hu _ (by omega)
    · exact hx _ (by omega)
  rw [Finset.sum_range_succ'] at h0
  let K0 : ℕ → ℂ := fun j => (-1 : ℂ) ^ j * prism J P d 0 u fun k => x (sk j k)
  have hM : diag J P d 0 u x = J d 1 u x * P x - ∑ j ∈ Finset.Ico 1 (m + 1), K0 j := by
    have e1 : P (fun l => (if sk 0 l = 0 then u (d - 1) else x (sk 0 l - 1))) = P x := hPc _ _ fun l _ => by simp [sk]
    have e2 : ∀ j, K0 (1 + j) = -(J d 1 u x * ((-1 : ℂ) ^ (1 + j + 1) *
        P fun l => if sk (1 + j + 1) l = 0 then u (d - 1) else x (sk (1 + j + 1) l - 1))) := fun j => by
      simp only [K0, prism, Nat.sub_zero]
      rw [hJc _ _ u u (fun k => x (sk (1 + j) k)) x (fun _ _ => rfl) (fun l hl => by simp only [sk]; rw [if_pos (by omega)]),
        hPc (gl (d - 1) 0 u fun k => x (sk (1 + j) (k - 1)))
          (fun l => if sk (1 + j + 1) l = 0 then u (d - 1) else x (sk (1 + j + 1) l - 1)) fun l _ => by
          simp only [gl, sk]; split_ifs <;> first | rfl | contradiction | (congr 1; omega) | omega, pow_succ _ (1 + j)]
      ring
    rw [Finset.sum_range_succ'] at h0
    simp only [zero_add, pow_zero, one_mul, pow_one, e1] at h0
    rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m from rfl, Finset.sum_congr rfl fun j _ => e2 j]
    simp only [diag, Nat.sub_zero, zero_add]
    have e3 : P (gl (d - 1) 0 u x) = P fun l => if sk 1 l = 0 then u (d - 1) else x (sk 1 l - 1) := hPc _ _ fun l _ => by
      simp only [gl, sk]; split_ifs <;> first | rfl | contradiction | (congr 1; omega) | omega
    rw [e3, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have e4 : ∀ j, 1 + j + 1 = j + 1 + 1 := fun j => by omega
    simp only [e4]
    linear_combination (-(J d 1 u x)) * h0
  let A : ℕ → ℂ := fun i => ∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j * prism J P d i u fun k => x (sk j k)
  let B : ℕ → ℂ := fun i => ∑ j ∈ Finset.Ico (i + 1) (m + 1), (-1 : ℂ) ^ j * prism J P d i u fun k => x (sk j k)
  have split : ∀ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * prism J P d i u (fun k => x (sk j k)) =
      A i + B i := fun i hi => (Finset.sum_range_add_sum_Ico _ (by have := Finset.mem_range.1 hi; omega)).symm
  rw [Finset.sum_congr rfl split]
  show ∑ i ∈ Finset.range m, (-((-1 : ℂ) ^ i * diag J P d i u x) + (-1 : ℂ) ^ (i + 1) * diag J P d (i + 1) u x +
    (A i + B (i + 1))) = _
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 := Finset.sum_range_succ' (fun i => (-1 : ℂ) ^ i * diag J P d i u x) m
  rw [Finset.sum_range_succ] at h1
  have h2 := Finset.sum_range_succ' B m
  rw [Finset.sum_range_succ, show B m = 0 from by simp [B]] at h2
  simp only [pow_zero, one_mul] at h1
  have hB0 : B 0 = ∑ j ∈ Finset.Ico 1 (m + 1), K0 j := rfl
  linear_combination h1.symm - h2 - hM + hB0

end ArtinGaloisProofs.IntersectionSignPoincareDuality
