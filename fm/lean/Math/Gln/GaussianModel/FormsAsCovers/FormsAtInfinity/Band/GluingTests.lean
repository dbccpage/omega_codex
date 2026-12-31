import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing
import Gln.GaussianModel.Ramanujan.Stability.FiniteSize

namespace FormsAsCovers.Infinity

open CategoryTheory Limits RamanujanBound Tests Pretriangulated
open scoped ZeroObject

variable (D : Type*) [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

structure DivisorPair where
  μ : D → ℝ
  norm : IsNorm μ
  Q : D → Prop
  left : IsTriClass Q
  Z : ℕ → D → Prop
  zero {A} (n) : IsZero A → Z n A
  shift {n A} : Z n A → Z n (A⟦(1 : ℤ)⟧)
  ext {a c A B C} : IsExt A B C → Z a A → Z c C → Z (a + c) B
  K : ℕ → ℝ
  one_le (n) : 1 ≤ K n
  factor {n X Y} (u : X ⟶ Y) : Q X → Z n Y →
    ∃ (X' O : D) (i : X' ⟶ X) (p : X ⟶ O), IsTri i p ∧ i ≫ u = 0 ∧ Q X' ∧ Z (n + n) O ∧ μ X' ≤ K n * μ X

variable {D}

namespace DivisorPair

variable (S : DivisorPair D) {t t' : D → ℝ} {δ a b c u v w : ℝ} {m n k : ℕ} {A B C M X Y : D}

structure Agree (t t' : D → ℝ) (δ : ℝ) : Prop where
  left ⦃A B C : D⦄ : IsExt A B C → S.Q A → S.Q C → t B = t A + t C
  right ⦃a c : ℕ⦄ ⦃A B C : D⦄ : IsExt A B C → S.Z a A → S.Z c C → t' B = t' A + t' C
  nonneg : 0 ≤ δ
  le {n : ℕ} {M : D} : S.Q M → S.Z n M → |t M - t' M| ≤ δ * S.μ M

def Value (t t' : D → ℝ) (δ : ℝ) (n : ℕ) (c v : ℝ) (M : D) : Prop :=
  ∃ X Y, IsExt X M Y ∧ S.Q X ∧ S.Z n Y ∧ S.μ X + S.μ Y ≤ c ∧ |t X + t' Y - v| ≤ δ * c

def Cuts (n : ℕ) (c : ℝ) (M : D) : Prop := ∃ X Y, IsExt X M Y ∧ S.Q X ∧ S.Z n Y ∧ S.μ X + S.μ Y ≤ c

theorem ext_shift (A : D) : IsExt A 0 (A⟦(1 : ℤ)⟧) := (IsExt.id_zero A (isZero_zero D)).rot

theorem nonneg (A : D) : 0 ≤ S.μ A := by
  have := S.norm.le_add (ext_shift A)
  rw [S.norm.shift_one, S.norm.eq_zero.2 (isZero_zero D)] at this
  linarith

variable {S}

theorem z_mono (h : S.Z m A) (l : m ≤ n) : S.Z n A := by
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  exact S.ext (.id_zero A (isZero_zero D)) h (S.zero _ (isZero_zero D))

theorem agree_zero : S.Agree 0 0 0 := ⟨by simp, by simp, le_rfl, by simp⟩

theorem cuts_iff : S.Cuts n c M ↔ S.Value 0 0 0 n c 0 M := by simp [Cuts, Value]

theorem Cuts.value (h : S.Cuts n c M) (t t' : D → ℝ) (p : 0 ≤ δ) : ∃ v, S.Value t t' δ n c v M := by
  obtain ⟨X, Y, e, x, y, l⟩ := h
  exact ⟨_, X, Y, e, x, y, l, by rw [sub_self, abs_zero]; exact mul_nonneg p (by linarith [S.nonneg X, S.nonneg Y])⟩

theorem Value.nonneg (h : S.Value t t' δ n c v M) : 0 ≤ c := by
  obtain ⟨X, Y, -, -, -, l, -⟩ := h
  linarith [S.nonneg X, S.nonneg Y]

theorem Value.mono (h : S.Value t t' δ m a v M) (p : 0 ≤ δ) (l : m ≤ n) (k : a ≤ c) : S.Value t t' δ n c v M :=
  let ⟨X, Y, e, x, y, s, d⟩ := h; ⟨X, Y, e, x, z_mono y l, s.trans k, d.trans (by gcongr)⟩

theorem Cuts.mono (h : S.Cuts m a M) (l : m ≤ n) (k : a ≤ c) : S.Cuts n c M := cuts_iff.2 ((cuts_iff.1 h).mono le_rfl l k)

namespace Agree

variable (h : S.Agree t t' δ)
include h

theorem left_zero (z : IsZero A) : t A = 0 := by
  linarith [h.left (.id_zero A z) (S.left.zero z) (S.left.zero z)]

theorem right_zero (z : IsZero A) : t' A = 0 := by
  linarith [h.right (.id_zero A z) (S.zero 0 z) (S.zero 0 z)]

theorem of_left (q : S.Q M) (n) : S.Value t t' δ n (S.μ M) (t M) M :=
  have z := isZero_zero D
  ⟨M, 0, .id_zero M z, q, S.zero _ z, by simp [S.norm.eq_zero.2 z], by simpa [h.right_zero z] using mul_nonneg h.nonneg (S.nonneg M)⟩

theorem of_right (q : S.Z n M) : S.Value t t' δ n (S.μ M) (t' M) M :=
  have z := isZero_zero D
  ⟨0, M, .zero_id z M, S.left.zero z, q, by simp [S.norm.eq_zero.2 z], by simpa [h.left_zero z] using mul_nonneg h.nonneg (S.nonneg M)⟩

theorem shift (k : S.Value t t' δ n c v M) : S.Value t t' δ n c (-v) (M⟦(1 : ℤ)⟧) := by
  obtain ⟨X, Y, e, x, y, s, d⟩ := k
  refine ⟨_, _, e.shift 1, S.left.shift 1 x, S.shift y, by rwa [S.norm.shift_one, S.norm.shift_one], ?_⟩
  have a := h.left (ext_shift X) x (S.left.shift 1 x)
  have b := h.right (ext_shift Y) y (S.shift y)
  rw [h.left_zero (isZero_zero D)] at a
  rw [h.right_zero (isZero_zero D)] at b
  rw [abs_le] at d ⊢
  constructor <;> linarith [d.1, d.2]

theorem of_isZero (k : S.Value t t' δ n c v M) (z : IsZero M) : |v| ≤ 2 * δ * c := by
  obtain ⟨X, Y, e, x, y, s, d⟩ := k
  have q := S.left.ext₃ e x (S.left.zero z)
  have a := h.left e x q
  have b := (h.le q y).trans (mul_le_mul_of_nonneg_left (show S.μ Y ≤ c by linarith [S.nonneg X]) h.nonneg)
  rw [h.left_zero z] at a
  rw [abs_le] at b d ⊢
  constructor <;> linarith [d.1, d.2, b.1, b.2]

variable [IsTriangulated D]

theorem ext (e : IsExt A B C) (x : S.Value t t' δ m a u A) (y : S.Value t t' δ n c v C) :
    S.Value t t' δ (3 * m + n) (a + 3 * S.K m * c) (u + v) B := by
  have c0 := y.nonneg
  obtain ⟨X₁, Y₁, e₁, x₁, y₁, s₁, d₁⟩ := x
  obtain ⟨X₂, Y₂, e₂, x₂, y₂, s₂, d₂⟩ := y
  obtain ⟨W, w₁, w₂⟩ := e₁.assoc e
  obtain ⟨V, ⟨f, g, tri⟩, v₂⟩ := w₂.assoc' e₂
  obtain ⟨o, rot⟩ := tri.rot
  obtain ⟨X', O, i, p, ip, zero, x', z, l⟩ := S.factor o x₂ (S.shift y₁)
  obtain ⟨j, rfl⟩ := rot.lift i zero
  obtain ⟨Y', q, jq⟩ := IsTri.cone j
  obtain ⟨_, _, oct, -⟩ := jq.exists_octahedron rot ip
  have y' := oct.isExt.of_rot
  obtain ⟨Y, a₁, a₂⟩ := jq.isExt.assoc v₂
  obtain ⟨X, b₁, b₂⟩ := w₁.assoc' a₁
  have qO := S.left.ext₃ ip.isExt x' x₂
  have zY := S.ext y' y₁ z
  have mO := S.norm.le_add ip.isExt.rot
  rw [S.norm.shift_one] at mO
  have k₁ : S.K m * S.μ X₂ ≤ S.K m * c := mul_le_mul_of_nonneg_left (by linarith [S.nonneg Y₂]) (zero_le_one.trans (S.one_le m))
  have k₂ : c ≤ S.K m * c := le_mul_of_one_le_left c0 (S.one_le m)
  refine ⟨X, Y, b₂, S.left.ext₂ b₁ x₁ x', z_mono (S.ext a₂ zY y₂) (by omega), ?_, ?_⟩
  · linarith [S.norm.le_add b₁, S.norm.le_add a₂, S.norm.le_add y']
  have d := (h.le qO z).trans (mul_le_mul_of_nonneg_left (show S.μ O ≤ 3 * S.K m * c - c by linarith [S.nonneg Y₂]) h.nonneg)
  have := h.left ip.isExt x' qO
  rw [h.left b₁ x₁ x', h.right a₂ zY y₂, h.right y' y₁ z]
  rw [abs_le] at d d₁ d₂ ⊢
  constructor <;> linarith [d.1, d.2, d₁.1, d₁.2, d₂.1, d₂.2]

theorem unique (x : S.Value t t' δ m a u M) (y : S.Value t t' δ n c v M) : |u - v| ≤ 2 * δ * (a + 3 * S.K m * c) :=
  h.of_isZero (h.ext (ext_shift M) x (h.shift y)) (isZero_zero D)

theorem defect (e : IsExt A B C) (x : S.Value t t' δ n a u A) (y : S.Value t t' δ n b v B) (z : S.Value t t' δ k c w C) :
    |v - (u + w)| ≤ 18 * S.K n ^ 2 * δ * (a + b + c) := by
  refine (h.unique y (h.ext e x z)).trans ?_
  have k := S.one_le n
  have : b + 3 * S.K n * (a + 3 * S.K n * c) ≤ 9 * S.K n ^ 2 * (a + b + c) := by
    linarith [mul_nonneg (show 0 ≤ 9 * S.K n ^ 2 - 1 by nlinarith) y.nonneg, mul_nonneg (show 0 ≤ 9 * S.K n ^ 2 - 3 * S.K n by nlinarith) x.nonneg]
  linarith [mul_le_mul_of_nonneg_left this h.nonneg]

end Agree

theorem Cuts.ext [IsTriangulated D] (e : IsExt A B C) (x : S.Cuts m a A) (y : S.Cuts n c C) : S.Cuts (3 * m + n) (a + 3 * S.K m * c) B :=
  cuts_iff.2 (by simpa using agree_zero.ext e (cuts_iff.1 x) (cuts_iff.1 y))

end DivisorPair

end FormsAsCovers.Infinity
