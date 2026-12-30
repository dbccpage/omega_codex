import Gln.GaussianModel.AllRanks.HodgeSign.BlowUp
import Gln.GaussianModel.AllRanks.HodgeSign.NegativeSignClass

namespace Grand.Sign
open Pointwise Submodule Finset Filter Topology
variable {A A₀ : Type*} [CommRing A] [Algebra ℝ A] [CommRing A₀] [Algebra ℝ A₀] {S : Set A} {y z pt : A} {k : ℕ} {J : Type} [Fintype J]

def widen (S : Set A) (y : A) : Set A := {w | ∃ v ∈ S, ∃ a : ℝ, |a| ≤ 1 ∧ w = v + a • y}

theorem subset_widen : S ⊆ widen S y := fun v m => ⟨v, m, 0, by simp⟩

theorem add_mem_widen {v} (m : v ∈ S) : v + y ∈ widen S y := ⟨v, m, 1, by simp⟩

theorem widen_comm : widen (widen S y) z = widen (widen S z) y := by
  ext
  constructor <;> rintro ⟨_, ⟨v, m, a, p, rfl⟩, b, q, rfl⟩ <;> exact ⟨_, ⟨v, m, b, q, rfl⟩, a, p, add_right_comm ..⟩

theorem span_widen (m : 0 ∈ S) : span ℝ (widen S y) = span ℝ S ⊔ ℝ ∙ y :=
  le_antisymm (span_le.2 fun _ ⟨_, m, a, _, e⟩ => e ▸ add_mem_sup (subset_span m) (smul_mem _ a (mem_span_singleton_self y)))
    (sup_le (span_mono subset_widen) (span_mono (by simpa using add_mem_widen m)))

theorem widen_pow (sq : y ^ 2 = 0) (j : ℕ) : ∀ m ∈ widen S y ^ (j + 1), ∃ a ∈ S ^ (j + 1), ∃ b, Within (S ^ j) (j + 1) b ∧ m = a + y * b := by
  induction j with
  | zero =>
    rw [zero_add, pow_one, pow_one]
    rintro _ ⟨v, m, a, l, rfl⟩
    exact ⟨v, m, a • 1, ((Within.of_mem (by simp)).smul a).mono (by simpa), by simp⟩
  | succ j ih =>
    rw [_root_.pow_succ _ (j + 1)]
    rintro _ ⟨w, m, _, ⟨v, n, r, l, rfl⟩, rfl⟩
    obtain ⟨a, ma, b, h, rfl⟩ := ih w m
    refine ⟨_, mul_mem_succ ma n, _, ((_root_.pow_succ S j ▸ h.mul (.of_mem n)).add ((Within.of_mem ma).smul r)).mono (by simpa), ?_⟩
    simp only [Algebra.smul_def]
    linear_combination b * algebraMap ℝ A r * sq

theorem Exceptional.of_lines {e C : A} {δ r : ℝ} {L : Fin (k + 2) → A} (y2 : y ^ 2 = 0) (z2 : z ^ 2 = 0) (pδ : 0 ≤ δ) (pr : 0 ≤ r) (mem : ∀ i, L i ∈ S)
    (rel : e * ∏ i, (L i - e) = r • (y * C)) (apart : e * y = 0) (kills : ∀ m ∈ S ^ (k + 1), e * m = 0) (above : ∀ m ∈ S ^ (k + 1), C * m = 0)
    (deg : ∀ m ∈ S ^ k, Within {pt} δ (C * m)) : Exceptional (widen (widen S z) y) (k + 1) (pt * z * y) (r * ((k + 1) * δ)) e (r • (y * C)) where
  nonneg := by positivity
  rel := ⟨L, fun i => subset_widen (subset_widen (mem i)), rel⟩
  kills w m := by
    obtain ⟨w', m', b, -, rfl⟩ := widen_pow y2 _ w m
    obtain ⟨a, ma, c, h, rfl⟩ := widen_pow z2 _ w' m'
    linear_combination kills_of_le kills (k + 1).le_succ a ma + z * kills_span kills h.mem_span + b * apart
  self := by rw [Algebra.smul_def]; linear_combination algebraMap ℝ A r * C * apart
  degree w m := by
    obtain ⟨w', m', b, -, rfl⟩ := widen_pow y2 _ w m
    obtain ⟨a, ma, c, h, rfl⟩ := widen_pow z2 _ w' m'
    obtain ⟨s, l, q⟩ := (h.bind pδ deg).exists_smul
    refine ((Within.of_smul l).smul r).congr (by rw [abs_of_nonneg pr]) ?_
    simp only [Algebra.smul_def] at q ⊢
    linear_combination -algebraMap ℝ A r * (y * z * q + y * above a ma + C * b * y2)

structure Problem (num : A₀ →ₗ[ℝ] ℝ) (k : ℕ) (J : Type) [Fintype J] where
  S : Set A₀
  H : A₀
  x : A₀
  α : J → ℝ
  δ : J → ℝ
  L : J → Fin (k + 2) → A₀
  zero_mem : 0 ∈ S
  mem : H ∈ S
  factor_mem (j i) : L j i ∈ S
  mem_span : x ∈ span ℝ S ^ (k + 1)
  eq : H * x = ∑ j, α j • ∏ i, L j i
  degree (j) : ∀ m ∈ S ^ k, |num ((∏ i, L j i) * m)| ≤ δ j
  le (j) : δ j ≤ num (H ^ (2 * k + 2))
  pos : 0 < num (H ^ (2 * k + 2))

variable {num : A₀ →ₗ[ℝ] ℝ}

structure Copy (P : Problem num k J) (F : Cone A) (f : A₀ →ₐ[ℝ] A) (pt : A) (y : Bool → A) (e : Bool × J → A) : Prop where
  top : ∀ m ∈ P.S ^ (2 * k + 2), f m = num m • pt
  above : ∀ v ∈ P.S, pt * f v = 0
  free : ∀ v ∈ P.S, f P.H + f v ∈ F ∧ f P.H - f v ∈ F
  line (s) : y s ∈ F
  sq (s) : y s ^ 2 = 0
  orth : Pairwise fun a b => e a * e b = 0
  apart (b) : e b * y b.1 = 0
  kills (b) : ∀ m ∈ P.S ^ (k + 1), e b * f m = 0
  rel (b) : e b * ∏ i, (f (P.L b.2 i) - e b) = y b.1 * f (∏ i, P.L b.2 i)
  room (s) (t : Finset J) : f P.H + ∑ j ∈ t, (y s - e (s, j)) ∈ F

namespace Copy
variable {P : Problem num k J} {F : Cone A} {f : A₀ →ₐ[ℝ] A} {y : Bool → A} {e : Bool × J → A} (c : Copy P F f pt y e)
include c

theorem top_span {m} (h : m ∈ span ℝ P.S ^ (2 * k + 2)) : f m = num m • pt :=
  LinearMap.eqOn_span (f := f.toLinearMap) (g := num.smulRight pt) c.top (span_pow (R := ℝ) P.S _ ▸ h)

theorem piece : Piece F (2 * k + 2) (span ℝ (f '' P.S)) (f P.H) pt where
  mem := subset_span ⟨_, P.mem, rfl⟩
  free := by simpa using c.free 0 P.zero_mem
  top := by
    rw [span_pow, ← Set.image_pow, span_le]
    exact Set.forall_mem_image.2 fun m h => mem_span_singleton.2 ⟨_, (c.top m h).symm⟩
  above _ := kills_span (Set.forall_mem_image.2 c.above)
  ample := span_mono (Set.forall_mem_image.2 fun v m => ⟨subset_span ⟨v, m, rfl⟩, 1, by simpa using c.free v m⟩)
  pos := ⟨_, P.pos, by simpa using c.top _ (Set.pow_mem_pow P.mem)⟩

theorem exceptional {N : ℝ} (p : 0 < N) (s t : Bool) (j : J) : Exceptional (widen (widen (f '' P.S) (N • y t)) (N • y s)) (k + 1)
    (pt * N • y t * N • y s) (N⁻¹ * ((k + 1) * P.δ j)) (e (s, j)) (N⁻¹ • (N • y s * f (∏ i, P.L j i))) := by
  have top {m} (h : m ∈ P.S ^ k) := c.top ((∏ i, P.L j i) * m) (by convert mul_mem_pow (prod_mem_pow (P.factor_mem j)) h using 2; ring)
  refine .of_lines (L := fun i => f (P.L j i)) (by simp [smul_pow, c.sq]) (by simp [smul_pow, c.sq])
    ((abs_nonneg _).trans (P.degree j _ (Set.pow_mem_pow P.mem))) (by positivity) (fun i => ⟨_, P.factor_mem j i, rfl⟩)
    (by rw [c.rel (s, j), smul_mul_assoc, inv_smul_smul₀ p.ne']) (by simp [c.apart (s, j)]) ?_ ?_ ?_ <;>
    rw [← Set.image_pow, Set.forall_mem_image]
  · exact c.kills _
  · rw [_root_.pow_succ]
    rintro _ ⟨m, h, v, n, rfl⟩
    rw [← map_mul, ← mul_assoc, map_mul, top h, smul_mul_assoc, c.above v n, smul_zero]
  · intro m h
    rw [← map_mul, top h]
    exact .of_smul (P.degree j m h)

theorem hasSeed {N : ℕ} (card : Fintype.card J < N) {w z : A} (w2 : w ^ 2 = 0) (free : w ∈ F) (z2 : z ^ 2 = 0) (real : ∀ t ≥ (0 : ℝ), t • z ∈ F)
    (bad : (-1) ^ (k + 1) * num (P.x ^ 2) < -(cost (k + 1) * (k + 1)) * (N * ∑ j, P.α j ^ 2 * P.δ j)) :
    ∃ s ≠ (0 : ℝ), ∀ᶠ ρ in 𝓝[>] 0, ∃ ξ, HasSeed F ρ ξ ∧ ξ ^ 2 = s • (pt * y false * y true * w * z) := by
  classical
  have pN : (0 : ℝ) < N := mod_cast card.pos
  have sq (s) : ((N : ℝ) • y s) ^ 2 = 0 := by simp [smul_pow, c.sq]
  have fr (s) : (N : ℝ) • y s ∈ F := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (c.line s) N
  have P₁ := c.piece.line (fr false) (sq _)
  have P₂ := P₁.line (fr true) (sq _)
  have vol := P₁.line_pow (sq true) (c.piece.line_pow (sq false) ((map_pow ..).symm.trans (c.top _ (Set.pow_mem_pow P.mem))))
  have mξ : f P.x * ((N : ℝ) • y true - (N : ℝ) • y false) ∈ ((span ℝ (f '' P.S) ⊔ ℝ ∙ (N : ℝ) • y false) ⊔ ℝ ∙ (N : ℝ) • y true) ^ (k + 1 + 1) := by
    rw [_root_.pow_succ]
    refine mul_mem_mul (pow_le_pow_left' (le_sup_of_le_left (le_sup_left (a := span ℝ (f '' P.S)))) _ ?_)
      (sub_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left (mem_sup_right (mem_span_singleton_self _))))
    rw [span_pow, ← Set.image_pow]
    exact apply_mem_span_image_of_mem_span f.toLinearMap (span_pow (R := ℝ) P.S _ ▸ P.mem_span)
  have zero : 0 ∈ f '' P.S := ⟨0, P.zero_mem, map_zero f⟩
  rw [← span_widen zero, ← span_widen (subset_widen zero)] at P₂ mξ
  have mem := add_mem_widen (y := (N : ℝ) • y true) (add_mem_widen (y := (N : ℝ) • y false) (Set.mem_image_of_mem f P.mem))
  have ex : ∀ b : Bool × J, Exceptional (widen (widen (f '' P.S) ((N : ℝ) • y false)) ((N : ℝ) • y true)) (k + 1)
      (pt * (N : ℝ) • y false * (N : ℝ) • y true) ((N : ℝ)⁻¹ * ((k + 1) * P.δ b.2)) (e b) ((N : ℝ)⁻¹ • ((N : ℝ) • y b.1 * f (∏ i, P.L b.2 i))) := by
    rintro ⟨_ | _, j⟩
    · rw [widen_comm, mul_right_comm]
      exact c.exceptional pN ..
    · exact c.exceptional pN ..
  have P₃ := Piece.blow (k := k + 1) c.orth ex mem P₂ (by have := P.pos; positivity) vol (by
    have := P.pos
    calc _ ≤ ∑ _ : Bool × J, (N : ℝ)⁻¹ * ((k + 1) * num (P.H ^ (2 * k + 2))) := by gcongr; exact P.le _
      _ ≤ 2 * N * ((N : ℝ)⁻¹ * ((k + 1) * num (P.H ^ (2 * k + 2)))) := by rw [sum_const, nsmul_eq_mul]; gcongr; simpa using card.le
      _ ≤ _ := by rw [mul_assoc, mul_inv_cancel_left₀ pN.ne']; gcongr <;> norm_cast <;> omega) fun t => by
    have part (s) : f P.H + (2 * N) • y s - ∑ j with (s, j) ∈ t, e (s, j) ∈ F := by
      obtain ⟨n, q⟩ := Nat.exists_eq_add_of_le (show #{j | (s, j) ∈ t} ≤ 2 * N from (card_le_univ _).trans (by omega))
      convert add_mem (c.room s {j | (s, j) ∈ t}) (nsmul_mem (c.line s) n) using 1
      rw [q, sum_sub_distrib, sum_const]
      module
    convert add_mem (part true) (part false) using 1
    rw [sum_finset_product t univ (fun s => {j | (s, j) ∈ t}) (by simp), Fintype.sum_bool]
    module
  obtain ⟨ξ, m, prim, near⟩ := exists_correction (α := fun b => (if b.1 then N else -N : ℝ) * P.α b.2) c.orth ex mem mξ (by
    trans f (P.H * P.x) * ((N : ℝ) • y true - (N : ℝ) • y false)
    · rw [map_mul]
      linear_combination f P.x * (sq true - sq false)
    · rw [P.eq, map_sum, sum_mul, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, map_smul, smul_mul_assoc, inv_smul_smul₀ pN.ne', mul_sub, mul_smul_comm, mul_comm (y _), reduceIte, Bool.false_eq_true]
      module)
  obtain ⟨r, l, q⟩ := near.exists_smul
  replace l : |r| ≤ 2 * (cost (k + 1) * (k + 1) * (N * ∑ j, P.α j ^ 2 * P.δ j)) := l.trans_eq (by
    simp only [Fintype.sum_prod_type_right, Fintype.sum_bool, reduceIte, Bool.false_eq_true, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp; ring)
  have neg : (-1) ^ (k + 1 + 1) * (r - 2 * num (P.x ^ 2)) < 0 := by
    rw [_root_.pow_succ]
    obtain e | e := neg_one_pow_eq_or ℝ (k + 1) <;> rw [e] at bad ⊢ <;> linarith [abs_le.1 l]
  have x2 := c.top_span (m := P.x ^ 2) (by convert mul_mem_mul P.mem_span P.mem_span using 1 <;> ring)
  refine ⟨-2 * (r - 2 * num (P.x ^ 2)) * (N * N), by simpa [card.pos.ne'] using right_ne_zero_of_mul neg.ne, ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc, smul_smul] using Piece.hasSeed_even (k := k + 1 + 1) P₃ m prim (by
    rw [sub_smul, ← q, mul_smul, ← smul_mul_assoc (num _), ← smul_mul_assoc (num _), ← x2, two_smul, map_pow]
    linear_combination f P.x ^ 2 * (sq true + sq false)) neg w2 free z2 real

end Copy
end Grand.Sign
