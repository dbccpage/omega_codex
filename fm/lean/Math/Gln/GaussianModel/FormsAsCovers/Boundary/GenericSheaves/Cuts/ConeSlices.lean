import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.ConeSlices

noncomputable section

namespace FormsAsCovers.Boundary.Long.Cuts

open CategoryTheory Limits Real RamanujanBound FormsAsCovers.Boundary.Flat

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {p q f : D → ℝ} {A B C X : D} {θ κ : ℝ}

def SliceAngleBound (σ : Stability D) (κ : ℝ) (f : D → ℝ) (X : D) (c : ℝ) : Prop :=
  ∃ Ψ : ℝ → ℝ, (∀ θ, Ψ θ ∈ Set.Icc 0 c) ∧ ∀ θ, f (σ.slice θ (θ + κ) X) ≤ Ψ (θ + κ) - Ψ θ

omit [IsTriangulated D] in
theorem SliceAngleBound.add {a b} : SliceAngleBound σ κ p X a → SliceAngleBound σ κ q X b → SliceAngleBound σ κ (fun N => p N + q N) X (a + b)
  | ⟨Φ, m, l⟩, ⟨Ψ, n, k⟩ => ⟨fun θ => Φ θ + Ψ θ, fun θ => ⟨add_nonneg (m θ).1 (n θ).1, add_le_add (m θ).2 (n θ).2⟩, fun θ => by linarith [l θ, k θ]⟩

omit [IsTriangulated D] in
theorem SliceAngleBound.mul {a} (c : ℝ) (h : SliceAngleBound σ κ p X a) (o : 0 ≤ c := by positivity) : SliceAngleBound σ κ (fun N => c * p N) X (c * a) :=
  have ⟨Φ, m, l⟩ := h
  ⟨fun θ => c * Φ θ, fun θ => ⟨mul_nonneg o (m θ).1, mul_le_mul_of_nonneg_left (m θ).2 o⟩, fun θ => (mul_le_mul_of_nonneg_left (l θ) o).trans_eq (mul_sub ..)⟩

theorem bounds_mass_self (o : 0 ≤ κ) (X) : SliceAngleBound σ κ σ.mass X (σ.mass X) := ⟨fun θ => σ.mass (σ.lo θ X), fun θ => by simp [σ.mass_cuts (σ.cuts θ X)],
  fun θ => by linarith [σ.mass_cuts (σ.cuts_lo (le_add_of_nonneg_right (a := θ) o) X)]⟩

theorem SliceAngleBound.le {c} {Q : D → Prop} (h : SliceAngleBound σ κ p X c) (o : 0 < κ) (x : Q X) (cut : ∀ {θ A X B}, σ.Cuts θ A X B → Q X → Q A ∧ Q B ∧ f X ≤ f A + f B)
    (zero : ∀ X, Q X → IsZero X → f X = 0) (thin : ∀ θ, Q (σ.slice θ (θ + κ) X) → f (σ.slice θ (θ + κ) X) ≤ p (σ.slice θ (θ + κ) X)) :
    f X ≤ c ∧ ∀ θ, f (σ.lo θ X) ≤ c := by
  obtain ⟨Φ, m, l⟩ := h
  obtain ⟨⟨u, hu⟩, v, hv⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
  have z {θ} {Y : D} (x : σ.below θ Y) (y : σ.above θ Y) : IsZero Y := (IsZero.iff_id_eq_zero _).2 (x.perp y le_rfl _)
  have key (j : ℕ) : ∀ θ ≤ u + j * κ, f (σ.lo θ X) ≤ Φ θ := by
    induction j with
    | zero => exact fun θ e => (zero _ (cut (σ.cuts ..) x).1 (z (σ.below_lo θ X) ((hu.lo _).mono (by simpa using e)))).trans_le (m θ).1
    | succ j ih =>
      intro θ e
      obtain ⟨θ, rfl⟩ := add_right_surjective κ θ
      obtain ⟨-, q, le⟩ := cut (σ.cuts_lo (le_add_of_nonneg_right (a := θ) o.le) X) (cut (σ.cuts ..) x).1
      push_cast at e
      linarith [ih θ (by linarith), thin θ q, l θ]
  have all (θ) : f (σ.lo θ X) ≤ c :=
    have ⟨j, e⟩ := exists_nat_ge ((θ - u) / κ); (key j θ (by linarith [(div_le_iff₀ o).1 e])).trans (m θ).2
  obtain ⟨-, q, le⟩ := cut (σ.cuts v X) x
  exact ⟨by linarith [all v, zero _ q (z (hv.hi v) (σ.above_hi ..))], all⟩

variable (σ p) in
structure IsConeMassCost : Prop where
  zero {X : D} : IsZero X → p X = 0
  le {A B C : D} : IsExt A B C → p A ≤ p B + p C ∧ p B ≤ p A + p C ∧ p C ≤ p A + p B
  sliceAngleBound₂ {κ : ℝ} : 0 < κ → κ ≤ π / 2 → ∀ X, SliceAngleBound σ κ p X (8 * π / (κ * sin κ) * p X)

theorem isConeMassCost_mass {cn} (h : IsCone σ cn) : IsConeMassCost σ fun X => σ.mass (cn X) where
  zero z := σ.mass_zero ((IsZero.iff_id_eq_zero _).2 ((h.below (θ := 0) (.zero z)).perp (h.above (θ := π) (.zero z)) (by simp) _))
  le t := by refine ⟨?_, ?_, ?_⟩ <;> linarith [σ.isNorm.le₁ (h.ext t), σ.isNorm.le_add (h.ext t), σ.isNorm.le₃ (h.ext t)]
  sliceAngleBound₂ := h.exists_potential

namespace IsConeMassCost

variable (h : IsConeMassCost σ p)
include h

omit [IsTriangulated D] in
theorem add (k : IsConeMassCost σ q) : IsConeMassCost σ fun X => p X + q X where
  zero z := by simp [h.zero z, k.zero z]
  le t := by have := h.le t; have := k.le t; grind
  sliceAngleBound₂ a b X := by rw [mul_add]; exact (h.sliceAngleBound₂ a b X).add (k.sliceAngleBound₂ a b X)

open ZeroObject in
omit [IsTriangulated D] in
theorem shift (X : D) : p (X⟦(-1 : ℤ)⟧) ≤ p X := by
  obtain ⟨_, _, t⟩ := (IsExt.id_zero (X⟦(-1 : ℤ)⟧) (isZero_zero D)).rot.iso₃ (shiftNegShift X (1 : ℤ))
  linarith [(h.le t.isExt).1, h.zero (isZero_zero D)]

omit [IsTriangulated D] in
theorem nonneg (X) : 0 ≤ p X := by
  obtain ⟨Ψ, m, -⟩ := h.sliceAngleBound₂ pi_div_two_pos le_rfl X
  exact nonneg_of_mul_nonneg_right ((m 0).1.trans (m 0).2) (by rw [sin_pi_div_two]; positivity)

theorem lo (θ X) : p (σ.lo θ X) ≤ 16 * p X :=
  (((h.sliceAngleBound₂ pi_div_two_pos le_rfl X).le (f := p) (Q := fun _ => True) pi_div_two_pos trivial (fun c _ => ⟨trivial, trivial, (h.le c.1).2.1⟩)
    (fun _ _ => h.zero) fun _ _ => le_rfl).2 θ).trans_eq (by rw [sin_pi_div_two]; field)

theorem kernel (t : IsExt A B C) (θ) : p ((σ.lo θ C)⟦(-1 : ℤ)⟧) ≤ 16 * (p A + p B) := by grw [h.shift, h.lo, (h.le t).2.2]

end IsConeMassCost

end FormsAsCovers.Boundary.Long.Cuts
