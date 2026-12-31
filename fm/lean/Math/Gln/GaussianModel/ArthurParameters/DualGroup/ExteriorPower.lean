import Gln.GaussianModel.ArthurParameters.DualGroup.TensorPower

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.DualLieAlgebra
open Matrix Function Equiv Finset
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m J : Type} [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J] (X : Matrix m m ℂ) (Y : Matrix (J → m) (J → m) ℂ)

variable (J m) in
def alt : Matrix (J → m) (J → m) ℂ := of fun a b => ∑ π : Perm J, if a ∘ π = b then (π.sign : ℂ) / Fintype.card (Perm J) else 0

theorem alt_mul_apply (a b) : (alt m J * Y) a b = ∑ π : Perm J, (π.sign : ℂ) / Fintype.card (Perm J) * Y (a ∘ π) b := by
  simp only [Matrix.mul_apply, alt, of_apply, Finset.sum_mul]
  rw [sum_comm]
  simp

theorem alt_transpose : (alt m J)ᵀ = alt m J := by
  ext a b
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
  simp [Equiv.eq_comp_symm, eq_comm (b := b)]

theorem alt_comp (π : Perm J) (a b) : (alt m J * Y) (a ∘ π) b = π.sign * (alt m J * Y) a b := by
  simp only [alt_mul_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  obtain e | e := Int.units_eq_one_or π.sign <;> simp [e, comp_assoc, neg_div]

theorem alt_idem : alt m J * alt m J = alt m J := by
  ext a b
  have (π : Perm J) : (π.sign : ℂ) / Fintype.card (Perm J) * alt m J (a ∘ π) b = alt m J a b / Fintype.card (Perm J) := by
    have := alt_comp 1 π a b
    obtain e | e := Int.units_eq_one_or π.sign <;> simp_all [div_eq_inv_mul]
  simp [alt_mul_apply, this, mul_div_cancel₀]

variable {Y} in
theorem injective_of_alt {a b} (ne : (alt m J * Y) a b ≠ 0) : Injective a := fun i j e => by
  by_contra h
  have := alt_comp Y (Equiv.swap i j) a b
  rw [show a ∘ Equiv.swap i j = a from funext (apply_swap_eq_self e), Perm.sign_swap h] at this
  exact ne (by simpa [CharZero.eq_neg_self_iff] using this)

theorem alt_self (a) : alt m J a a = if Injective a then (Fintype.card (Perm J) : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · have (π : Perm J) : a ∘ π = a ↔ π = 1 := by simp [funext_iff, h.eq_iff, Equiv.ext_iff]
    simp [alt, this]
  · by_contra ne
    exact h (injective_of_alt (Y := 1) (b := a) (by simpa))

theorem commute_alt : Commute (alt m J) (spread J X) := by
  ext a b
  rw [← transpose_apply (spread J X * _), transpose_mul, alt_transpose, alt_mul_apply, alt_mul_apply]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
  simp only [Equiv.inv_apply, Perm.sign_inv, transpose_apply, spread_def, Matrix.sum_apply, slot_def, tens_apply]
  congr 1
  exact Fintype.sum_equiv π _ _ fun j => Fintype.prod_equiv π _ _ fun i => by simp [Pi.mulSingle_apply]

def top (w : m → ℝ) (c : ℝ) : Finset m := {t | c ≤ w t}

variable {w : m → ℝ} {c : ℝ} (card : Fintype.card J = #(top w c))
include card

theorem image_eq_top {a : J → m} (inj : Injective a) (le : ∑ t ∈ top w c, w t ≤ ∑ j, w (a j)) : univ.image a = top w c := by
  have e : #(univ.image a) = #(top w c) := (card_image_of_injective _ inj).trans card
  refine eq_of_subset_of_card_le (by_contra fun h => ?_) e.ge
  have p := sum_lt_sum_of_nonempty (sdiff_nonempty.2 h) (f := w) (g := fun _ => c) fun t h => by simpa [top] using (mem_sdiff.1 h).2
  have q := sum_le_sum (s := top w c \ univ.image a) (g := w) (f := fun _ => c) fun t h => by simpa [top] using (mem_sdiff.1 h).1
  have r := sum_sdiff_sub_sum_sdiff (s₁ := univ.image a) (s₂ := top w c) (f := w)
  rw [sum_const] at p q
  rw [card_sdiff_comm e] at p
  rw [sum_image inj.injOn] at r
  linarith

theorem spread_top {a b} (h : ∀ a, Y a b ≠ 0 → Injective a ∧ ∑ t ∈ top w c, w t ≤ ∑ j, w (a j)) (ne : Y a b ≠ 0) :
    (spread J X * Y) a b = (∑ t ∈ top w c, X t t) * Y a b := by
  have im (a) (ne : Y a b ≠ 0) := image_eq_top card (h a ne).1 (h a ne).2
  rw [spread_def, Finset.sum_mul, Matrix.sum_apply, ← im a ne, sum_image (h a ne).1.injOn, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [slot_mul_apply, Fintype.sum_eq_single (a j) fun t tne => ?_, update_eq_self]
  refine mul_eq_zero_of_right _ (by_contra fun ne' => ?_)
  obtain ⟨i, -, e⟩ := mem_image.1 ((im a ne).trans (im _ ne').symm ▸ mem_image_of_mem a (mem_univ j))
  by_cases ij : i = j <;> simp [ij, tne, (h a ne).1.eq_iff] at e

omit card in
theorem sum_top_neg {M : Type} [AddCommMonoid M] {σ : Perm m} (dual : ∀ t, w (σ t) = -w t) (F : m → M) :
    ∑ t ∈ top (-w) c, F t = ∑ t ∈ top w c, F (σ t) := (sum_equiv σ (by simp [top, dual]) (by simp)).symm

theorem trace_top {σ : Perm m} (dual : ∀ t, w (σ t) = -w t) {e : Matrix m m ℂ} (deg : ∀ s t, e s t ≠ 0 → w s = w t + 2) {k : ℕ}
    (long : ∑ t ∈ top w c, w t ≤ k) (ne : spread J e ^ k * alt m J ≠ 0) (comm : Commute X e) :
    ∑ t ∈ top w c, X t t = ∑ t ∈ top w c, X (σ t) (σ t) := by
  have card' : Fintype.card J = #(top (-w) c) := by rw [card, card_eq_sum_ones, card_eq_sum_ones, sum_top_neg dual]
  have same : ∑ t ∈ top (-w) c, (-w) t = ∑ t ∈ top w c, w t := by rw [sum_top_neg dual]; simp [dual]
  have raise (k : ℕ) (a b) (ne : (spread J e ^ k) a b ≠ 0) : ∑ j, w (a j) = ∑ j, w (b j) + 2 * k := by
    induction k generalizing a with
    | zero => obtain rfl : a = b := by simpa [one_apply] using ne
              simp
    | succ k ih =>
      rw [pow_succ'] at ne
      obtain ⟨c, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
      rw [spread_ne deg a c (left_ne_zero_of_mul ne), ih c (right_ne_zero_of_mul ne)]
      push_cast; ring
  set Y := spread J e ^ k * alt m J with hY
  have left : Y = alt m J * spread J e ^ k := ((commute_alt e).pow_right k).eq.symm
  have both (a b) (ne : Y a b ≠ 0) : (Injective a ∧ ∑ t ∈ top w c, w t ≤ ∑ j, w (a j)) ∧ Injective b ∧ ∑ t ∈ top (-w) c, (-w) t ≤ ∑ j, (-w) (b j) := by
    have ia := injective_of_alt (left ▸ ne)
    have ib : Injective b := injective_of_alt (Y := (spread J e ^ k)ᵀ) (b := a) (by rwa [← alt_transpose, ← transpose_mul])
    rw [left, alt_mul_apply] at ne
    obtain ⟨π, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    have r := (Equiv.sum_comp π fun j => w (a j)).symm.trans (raise _ _ _ (right_ne_zero_of_mul ne))
    have le {w : m → ℝ} (card : Fintype.card J = #(top w c)) {a : J → m} (i : Injective a) : ∑ j, w (a j) ≤ ∑ t ∈ top w c, w t :=
      (le_total _ _).elim id fun h => by rw [← image_eq_top card i h, sum_image i.injOn]
    have p := le card ia
    have q := le card' ib
    rw [same] at q ⊢
    simp only [Pi.neg_apply, sum_neg_distrib] at q ⊢
    exact ⟨⟨ia, by linarith⟩, ib, by linarith⟩
  obtain ⟨a, b, ne⟩ : ∃ a b, Y a b ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  have p := spread_top X Y card (fun a h => (both a b h).1) ne
  have q := spread_top Xᵀ Yᵀ card' (b := a) (fun b h => (both a b h).2) ne
  have : Commute (spread J X) (spread J e) := commute_iff_lie_eq.2 (by rw [← LieHom.map_lie, comm.lie_eq, map_zero])
  rw [spread_transpose, ← transpose_mul, ← ((this.pow_right k).mul_right (commute_alt X).symm).eq, sum_top_neg dual] at q
  exact mul_right_cancel₀ ne (p.symm.trans q)

omit card in
theorem sum_mul_eq_zero {D : m → ℂ} (h : ∀ s, ∑ t ∈ top w (w s), D t = 0) : ∑ t, w t * D t = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := w) (t := univ.image w) (by simp)]
  refine sum_eq_zero (forall_mem_image.2 fun s _ => ?_)
  have : ∑ t with w s < w t, D t = 0 := by
    obtain e | ne := eq_empty_or_nonempty ({t | w s < w t} : Finset m)
    · simp [e]
    obtain ⟨r, mem, min⟩ := exists_min_image _ w ne
    simp only [mem_filter, mem_univ, true_and] at mem min
    exact (sum_congr (filter_congr fun t _ => ⟨min t, mem.trans_le⟩) fun _ _ => rfl).trans (h r)
  calc _ = w s * (∑ t ∈ top w (w s), D t - ∑ t with w s < w t, D t) := by
        simp only [top, sum_filter, ← sum_sub_distrib, Finset.mul_sum]
        exact sum_congr rfl fun t _ => by grind
    _ = 0 := by simp [this, h]

end ArthurParameters.DualLieAlgebra
