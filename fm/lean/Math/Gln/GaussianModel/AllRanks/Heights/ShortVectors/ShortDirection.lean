import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortVectorHyperplanes
import Mathlib.Algebra.Module.Submodule.Union

namespace Grand.Pencil
open Finset Matrix
variable {K : Type} [Field K] {n : ℕ}

structure Steady (ν ε : ℝ) (f : (Fin n → K) → ℝ) : Prop where
  smul {c : K} (a) : c ≠ 0 → f (c • a) = f a
  card_le (a b) {s : Finset K} : (∀ c ∈ s, f a + ε < f (a + c • b)) → #s ≤ ν

def Spreads (ν : ℝ) (G G' : (Fin n → K) → Prop) : Prop := ∀ a, G a → ∀ (b) (s : Finset K), (∀ c ∈ s, ¬G' (a + c • b)) → #s ≤ ν

variable [CharZero K] {ν : ℝ}

theorem Spreads.imp {G G' : (Fin n → K) → Prop} (h : Spreads ν G G') {a} (g : G a) : G' a := by_contra fun z => by
  obtain ⟨k, l⟩ := exists_nat_gt ν
  obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq K k
  exact l.not_ge (h a g 0 s fun _ _ => by simpa)

theorem Spreads.exists_plane {G G' : (Fin (n + 1) → K) → Prop} (h : Spreads ν G G') {a} (g : G a) {Y : Finset (Fin n → K)} (l : ν < #Y) :
    ∃ y ∈ Y, ∃ v, G' (vecCons (v ⬝ᵥ y) v) := by
  classical
  by_contra! no
  let f (y : Fin n → K) : Module.Dual K (Fin (n + 1) → K) := dotProductBilin K K (vecCons 1 (-y))
  have bad (y) (m : y ∈ Y) (v) (g : G' v) : f y v ≠ 0 := fun e => no y m (vecTail v) <| by
    rwa [← show vecHead v = vecTail v ⬝ᵥ y by simpa [f, add_neg_eq_zero, dotProduct_comm y] using e, cons_head_tail]
  have z (y) (m : y ∈ Y) := bad y m a (h.imp g)
  obtain ⟨b, k⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun u : Y × Y => if u.1.1 = u.2 then f u.1 else f u.1 a • f u.2 - f u.2 a • f u.1) fun ⟨⟨y, m⟩, ⟨y', _⟩⟩ => by
      split_ifs with e
      · exact ⟨vecCons 1 0, by simp [f]⟩
      contrapose! e
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at e
      have q : f y a = f y' a := by simpa [f] using e (vecCons 1 0)
      simp only [← q, mul_right_inj' (z y m)] at e
      exact funext fun i => by simpa [f] using (e (vecCons 0 (Pi.single i 1))).symm
  have z' (y) (m : y ∈ Y) : f y b ≠ 0 := by simpa using k (⟨y, m⟩, ⟨y, m⟩)
  refine l.not_ge (card_image_of_injOn (f := fun y => -f y a / f y b) (s := Y) ?_ ▸ h a g b _ (forall_mem_image.2 fun y m g => bad y m _ g ?_))
  · refine fun y m y' m' e => by_contra fun n => k (⟨y, m⟩, ⟨y', m'⟩) ?_
    simpa [n, sub_eq_zero, div_eq_div_iff (z' y m) (z' y' m')] using e
  · simp [z' y m]

theorem exists_short_mem (m : ℕ) : ∃ C : ℝ, ∀ {K : Type} [Field K] [CharZero K] {G : ℕ → (Fin (m + 1) → K) → Prop} {ν : ℝ}, 1 ≤ ν →
    (∀ j, Spreads ν (G j) (G (j + 1))) → (∀ j a, ∀ c ≠ (0 : K), G j a → G j (c • a)) → ∀ a, G 0 a →
      ∃ α : Fin (m + 1) → ℤ, G m (α ·) ∧ ∀ i, |(α i : ℝ)| ≤ C * ν ^ (m / (m + 1) : ℝ) := by
  induction m with
  | zero =>
    refine ⟨1, fun _ _ s a g => ?_⟩
    by_cases z : a 0 = 0
    · exact ⟨0, by convert g with i; simp [Fin.eq_zero i, z], by simp⟩
    · exact ⟨1, by convert s 0 a _ (inv_ne_zero z) g with i; simp [Fin.eq_zero i, z], by simp⟩
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    obtain ⟨B, planes⟩ := exists_planes m.succ_pos
    refine ⟨(m + 1) * C * B, fun {K _ _ G ν} one h s a g => ?_⟩
    obtain ⟨Y, l, sp⟩ := planes K (ν ^ (((m + 1 + 1) * (m + 1) : ℕ) : ℝ)⁻¹) (Real.one_le_rpow one (by positivity))
    rw [Real.rpow_inv_natCast_pow (by positivity) (by positivity)] at l
    obtain ⟨y, mem, v, g⟩ := (h 0).exists_plane g l
    obtain ⟨A, b, d, la, lb, e⟩ := sp y mem
    obtain ⟨z, rfl⟩ := (vecMul_surjective_iff_isUnit (A := A.map ((↑) : ℤ → K))).2
      ((isUnit_iff_isUnit_det _).2 (Int.cast_det (R := K) A ▸ .mk0 _ (Int.cast_ne_zero.2 d))) v
    let E : Matrix (Fin (m + 1)) (Fin (m + 2)) ℤ := of fun i => vecCons (b i) (A i)
    obtain ⟨α, g, l⟩ := ih (G := fun j z => G (j + 1) (z ᵥ* E.map (↑))) one
      (fun j a g b s n => h _ _ g (b ᵥ* E.map (↑)) s (by simpa only [add_vecMul, smul_vecMul] using n))
      (fun j a c n g => by simpa only [smul_vecMul] using s _ _ c n g) z (by
        convert g using 1
        rw [← dotProduct_mulVec, e]
        exact funext (Fin.cases rfl fun _ => rfl))
    refine ⟨α ᵥ* E, by convert g; simp [vecMul, dotProduct], fun j => ?_⟩
    have le (i) : |(E i j : ℝ)| ≤ _ := Fin.cases (lb i) (la i) j
    simp only [vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    refine (abs_sum_le_sum_abs ..).trans <| (sum_le_card_nsmul _ _ _ fun i _ =>
      (abs_mul ..).trans_le (mul_le_mul (l i) (le i) (abs_nonneg _) ((abs_nonneg _).trans (l i)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), card_fin, nsmul_eq_mul]
    push_cast
    rw [show (m / (m + 1) + ((m + 1 + 1) * (m + 1) : ℝ)⁻¹ : ℝ) = (m + 1) / (m + 1 + 1) by field_simp; ring]; ring

theorem exists_short (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [CharZero K] {f : (Fin n → K) → ℝ} {ν ε : ℝ}, 1 ≤ ν → Steady ν ε f →
    ∀ (a : Fin n → K) (T : Finset (Fin n → ℤ)), #T ≤ ν → (∀ t ∈ T, a ⬝ᵥ (t ·) ≠ 0) →
      ∃ α : Fin n → ℤ, f (α ·) ≤ f a + n * ε ∧ (∀ t ∈ T, α ⬝ᵥ t ≠ 0) ∧ ∀ i, |(α i : ℝ)| ^ n ≤ C * ν ^ (n - 1) := by
  obtain _ | m := n
  · exact ⟨1, le_rfl, fun _ _ a T _ z => ⟨0, by simp [Subsingleton.elim _ a], fun t m => absurd (by simp) (z t m), nofun⟩⟩
  obtain ⟨C, h⟩ := exists_short_mem m
  refine ⟨max 1 (C ^ (m + 1) * 2 ^ m), le_sup_left, fun {K _ _ f ν ε} one st a T card z => ?_⟩
  classical
  let G (j : ℕ) (v) := f v ≤ f a + j * ε ∧ ∀ t ∈ T, v ⬝ᵥ (t ·) ≠ 0
  have sp (j) : Spreads (2 * ν) (G j) (G (j + 1)) := fun v g b s bad => by
    have : s ⊆ {c ∈ s | f v + ε < f (v + c • b)} ∪ T.image fun t => -(v ⬝ᵥ (t ·)) / b ⬝ᵥ (t ·) := fun c m => by
      have := bad c m
      simp only [G, not_and_or] at this
      push Not at this
      obtain l | ⟨t, n, e⟩ := this
      · exact mem_union_left _ (mem_filter.2 ⟨m, by push_cast at l; linarith [g.1]⟩)
      · have := g.2 t n
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at e
        exact mem_union_right _ (mem_image.2 ⟨t, n, by grind⟩)
    grw [card_le_card this, card_union_le, card_image_le, Nat.cast_add, card, st.card_le v b fun _ m => (mem_filter.1 m).2, two_mul]
  obtain ⟨α, g, l⟩ := h (by linarith) sp (fun j v c n g => by simpa [G, st.smul v n, n] using g) a ⟨by simp, z⟩
  refine ⟨α, ((sp m).imp g).1, fun t n e => g.2 t n (by simpa [dotProduct] using congrArg (Int.cast (R := K)) e), fun i => ?_⟩
  grw [l i, ← le_max_right, mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]
  simp [mul_pow, mul_assoc]

end Grand.Pencil
