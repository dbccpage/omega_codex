import Gln.GaussianModel.FormsAsCovers.Bounds.BandSheaves.Defs
import Gln.GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Bound.Layers
open CategoryTheory Limits Real RamanujanBound
open RamanujanBound.Descent (cone toCone tri_cone)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (σ : Stability D) {A B C E I : D} {a b κ θ : ℝ} {k : ℕ} {L : ℕ → D}

theorem exists_gauge (l : a ≤ b) (w : b ≤ a + 2 * π / 3) : ∃ c ∈ Set.Icc (0 : ℝ) 2, ∃ θ, (∀ E, σ.Between a b E → σ.mass E ≤ c * σ.proj θ E) ∧
    ∀ κ ∈ Set.Icc 0 π, ∀ E, σ.Between a (a + κ) E ∨ σ.Between (b - κ) b E → c * σ.proj θ E ≤ (1 + 2 * κ) * σ.mass E := by
  have c : 1 / 2 ≤ cos ((b - a) / 2) := cos_pi_div_three ▸ cos_le_cos_of_nonneg_of_le_pi (by angles) (by angles) (by angles)
  have p : 0 < cos ((b - a) / 2) := by linarith
  refine ⟨(cos ((b - a) / 2))⁻¹, ⟨by positivity, by rw [inv_le_iff_one_le_mul₀ p]; linarith⟩, (a + b) / 2, fun E h => ?_, fun κ ⟨k0, k1⟩ E h => ?_⟩
  · rw [le_inv_mul_iff₀' p]
    exact σ.mass_mul_cos_le' h.mono (by angles) (by angles)
  by_cases z : IsZero E
  · simp [(σ.proj_additive _).zero z, σ.mass_zero z]
  have : ∃ t, cos t ≤ cos ((b - a) / 2) + κ ∧ σ.proj ((a + b) / 2) E = ‖σ.Z E‖ * cos t := by
    rcases h with h | h <;> obtain ⟨-, t, ⟨_, _⟩, e⟩ := σ.proj_sector h z <;> refine ⟨_, ?_, e _⟩
    · have := abs_cos_sub_cos_le (t - (a + b) / 2) (-((b - a) / 2))
      rw [cos_neg] at this; grind
    · have := abs_cos_sub_cos_le (t - (a + b) / 2) ((b - a) / 2)
      grind
  obtain ⟨t, l, e⟩ := this
  rw [inv_mul_le_iff₀ p, e]
  calc _ ≤ ‖σ.Z E‖ * (cos ((b - a) / 2) * (1 + 2 * κ)) := by gcongr; nlinarith
    _ ≤ σ.mass E * (cos ((b - a) / 2) * (1 + 2 * κ)) := by gcongr; exact σ.norm_Z_le E
    _ = _ := by ring

theorem mass_add_le (t : IsExt A E C) (x : σ.Between a b A) (y : σ.Between a b C) (h : σ.Between a (a + κ) E ∨ σ.Between (b - κ) b E)
    (k0 : 0 ≤ κ := by angles) (k1 : κ ≤ π := by angles) (l : a ≤ b := by angles) (w : b ≤ a + 2 * π / 3 := by angles) :
    σ.mass A + σ.mass C ≤ (1 + 2 * κ) * σ.mass E := by
  obtain ⟨c, -, θ, lo, hi⟩ := exists_gauge σ l w
  have := hi κ ⟨k0, k1⟩ E h
  rw [σ.proj_additive θ t] at this
  linarith [lo A x, lo C y]

omit [IsTriangulated D] in
theorem chain_sum {φ : D → ℝ} (h : TriAdditive φ) {X : ℕ → D} (t : ∀ j < k, IsExt (L j) (X j) (X (j + 1))) :
    φ (X 0) = ∑ j ∈ .range k, φ (L j) + φ (X k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ih fun j l => t j (by omega), Finset.sum_range_succ, h (t k (by omega)), add_assoc]

theorem sum_mass_le {X : ℕ → D} (t : ∀ j < k, IsExt (L j) (X j) (X (j + 1))) (x : ∀ j < k, σ.Between a (a + π / 2) (L j))
    (y : σ.Between a (a + π / 2) (X k)) (h : σ.Between a (a + κ) (X 0)) (k0 : 0 ≤ κ := by angles) (k1 : κ ≤ π := by angles) :
    ∑ j ∈ .range k, σ.mass (L j) + σ.mass (X k) ≤ (1 + 2 * κ) * σ.mass (X 0) := by
  obtain ⟨c, -, θ, lo, hi⟩ := exists_gauge σ (a := a) (b := a + π / 2) (by angles) (by angles)
  refine le_trans ?_ (hi κ ⟨k0, k1⟩ _ (.inl h))
  rw [chain_sum ((σ.proj_additive θ).const_mul c) t]
  exact add_le_add (Finset.sum_le_sum fun j m => lo _ (x j (by simpa using m))) (lo _ y)

variable {σ} in
theorem Graded.sum_mass_le (g : Graded E k L) (x : ∀ j < k, σ.Between a (a + π / 2) (L j)) (h : σ.Between a (a + κ) E) (k0 : 0 ≤ κ := by angles)
    (k1 : κ ≤ π := by angles) : ∑ j ∈ .range k, σ.mass (L j) ≤ (1 + 2 * κ) * σ.mass E := by
  obtain ⟨X, rfl, z, t⟩ := g
  simpa [σ.mass_zero z] using Layers.sum_mass_le σ t x (.zero z) h k0 k1

def IsImage (θ : ℝ) (f : A ⟶ B) (I : D) : Prop :=
  ∃ (k : Ker σ θ f ⟶ A) (p : A ⟶ I) (i : I ⟶ B) (q : B ⟶ σ.hi θ (cone f)), p ≫ i = f ∧ IsTri k p ∧ IsTri i q

theorem exists_isImage (f : A ⟶ B) (x : σ.below (θ + π) A) (y : σ.above θ B) : ∃ I, IsImage σ θ f I := by
  obtain ⟨I, p, i, e, -, t, q, t'⟩ := Slicing.exists_image (tri_cone f) x y
  obtain ⟨k, t'⟩ := t'.inv
  exact ⟨I, k, p, i, _, e, t', t⟩

omit [IsTriangulated D] in
theorem below_ker (θ : ℝ) (f : A ⟶ B) : σ.below (θ + π) (Ker σ θ f) := (σ.below_lo ..).shift _

theorem mass_cone_eq (θ : ℝ) (f : A ⟶ B) : σ.mass (cone f) = σ.mass (Ker σ θ f) + σ.mass (σ.hi θ (cone f)) := by
  rw [Ker, σ.isNorm.shift, σ.mass_lo_add_hi]

namespace IsImage
variable {σ} {f : A ⟶ B} (h : IsImage σ θ f I)
include h

section
omit [IsTriangulated D]
theorem left : IsExt (Ker σ θ f) A I := let ⟨_, _, _, _, _, t, _⟩ := h; t.isExt
theorem right : IsExt I B (σ.hi θ (cone f)) := let ⟨_, _, _, _, _, _, t⟩ := h; t.isExt
theorem below (x : σ.below b A) (l : θ ≤ b := by angles) : σ.below b I := h.left.below₃ (below_ker ..) x
theorem above (y : σ.above a B) (l : a ≤ θ + π := by angles) : σ.above a I := h.right.above₁ y (σ.above_hi ..)

theorem between_ker (x : σ.above a A) (y : σ.above a B) (l : a ≤ θ + π := by angles) : σ.Between a (θ + π) (Ker σ θ f) :=
  ⟨h.left.above₁ x (h.above y), below_ker ..⟩

theorem between_coker (x : σ.below b A) (y : σ.below b B) (l : θ ≤ b := by angles) : σ.Between θ b (σ.hi θ (cone f)) :=
  ⟨σ.above_hi .., h.right.below₃ (h.below x) y⟩
end

theorem mass_cone_le (x : σ.below b A) (y : σ.below b B) (l : θ ≤ b := by angles) (w : b ≤ θ + 2 * π / 3 := by angles) :
    σ.mass (cone f) ≤ 3 * σ.mass (Ker σ θ f) + 2 * ‖σ.Z B - σ.Z A‖ := by
  obtain ⟨c, ⟨c0, c2⟩, φ, lo, -⟩ := exists_gauge σ l w
  have a := (lo _ (h.between_coker x y)).trans ((mul_le_mul_of_nonneg_left (σ.proj_le ..) c0).trans (mul_le_mul_of_nonneg_right c2 (norm_nonneg _)))
  have : σ.Z (σ.hi θ (cone f)) = σ.Z (Ker σ θ f) + (σ.Z B - σ.Z A) := by rw [σ.additive h.left, σ.additive h.right]; ring
  rw [this] at a
  linarith [mass_cone_eq σ θ f, norm_add_le (σ.Z (Ker σ θ f)) (σ.Z B - σ.Z A), σ.norm_Z_le (Ker σ θ f)]

end IsImage
end FormsAsCovers.Bound.Layers
