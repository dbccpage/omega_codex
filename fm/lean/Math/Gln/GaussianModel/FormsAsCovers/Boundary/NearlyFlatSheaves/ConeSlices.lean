import Gln.GaussianModel.FormsAsCovers.Bounds.BandSheaves.KernelsAndImages

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound MeasureTheory
open Stability (arch)
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {cn : D → D} {A B C N X : D} {θ κ : ℝ}

variable (σ cn) in
structure IsCone : Prop where
  ext {A B C : D} : IsExt A B C → IsExt (cn A) (cn B) (cn C)
  below {θ : ℝ} {X : D} : σ.below θ X → σ.below θ (cn X)
  above {θ : ℝ} {X : D} : σ.above θ X → σ.above (θ - π) (cn X)
  proj (θ : ℝ) (X : D) : σ.proj θ (cn X) = 0

theorem abs_cos_eq {x : ℝ} (h : |x| ≤ π) : |cos x| = 2 * arch x - cos x := by
  obtain l | l := le_total |x| (π / 2)
  · rw [Stability.arch_of_le l, abs_of_nonneg (cos_nonneg_of_mem_Icc (abs_le.1 l))]; ring
  · rw [Stability.arch_of_ge l, abs_of_nonpos (cos_abs x ▸ cos_nonpos_of_pi_div_two_le_of_le l (by linarith [pi_pos]))]; ring

variable [IsTriangulated D]

theorem IsCone.mass_le (h : IsCone σ cn) (p : 0 ≤ κ) (l : κ ≤ π / 2) (a : σ.above θ N) (t : σ.Cuts (θ + κ) N B C) :
    σ.mass (cn N) * sin κ ≤ 2 * (σ.rk (θ - π / 2) (cn B) + σ.rk (θ + κ - π / 2) (cn B)) := by
  have rk (φ) (m : φ ≤ θ + κ - π / 2) : ∫ x, (2 * arch (x - φ) - cos (x - φ)) ∂σ.meas (cn N) ≤ 2 * σ.rk φ (cn B) := by
    rw [integral_sub (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _), ← σ.proj_eq_integral, h.proj, integral_const_mul, sub_zero]
    simpa [σ.rk_of_above (θ := φ - π) (h.above t.above)] using! σ.rk_le₁ (h.ext t.1) φ
  grw [mul_add, ← rk _ le_rfl, ← rk _ (by linarith), ← integral_add (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _)]
  refine σ.mass_mul_le_integral (σ.integrable (by fun_prop) _) ((σ.ae_of_between ⟨h.above a, h.below t.below⟩).mono fun x ⟨_, _⟩ => ?_)
  rw [← abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩), ← abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
  nth_rw 1 [show κ = x - (θ - π / 2) - (x - (θ + κ - π / 2)) by ring, sin_sub]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  grw [abs_mul, abs_mul, abs_sin_le_one, abs_sin_le_one]; linarith

theorem IsCone.exists_potential (h : IsCone σ cn) (p : 0 < κ) (l : κ ≤ π / 2) (X) : ∃ Ψ : ℝ → ℝ,
    (∀ θ, Ψ θ ∈ Set.Icc 0 (8 * π / (κ * sin κ) * σ.mass (cn X))) ∧ ∀ θ, σ.mass (cn (σ.slice θ (θ + κ) X)) ≤ Ψ (θ + κ) - Ψ θ := by
  have s := sin_pos_of_pos_of_lt_pi p (by linarith)
  let f (θ x : ℝ) := min (max (θ + π / 2 - x) 0) (2 * π)
  have i (θ) := σ.integrable (f := f θ) (by fun_prop) (cn X)
  refine ⟨fun θ => 4 / (κ * sin κ) * ∫ x, f θ x ∂σ.meas (cn X), fun θ => ⟨by positivity, ?_⟩, fun θ => ?_⟩
  · dsimp only; grw [integral_mono (i θ) (integrable_const (2 * π)) fun _ => min_le_right ..]; simp; apply le_of_eq; ring
  have rk (φ) (a : θ - π / 2 ≤ φ) (b : φ ≤ θ) : κ * σ.rk φ (cn (σ.hi θ X)) ≤ ∫ x, (f (θ + κ) x - f θ x) ∂σ.meas (cn X) := by
    grw [σ.rk_le₃ (h.ext (σ.isExt θ X)), σ.rk_of_below (h.below (σ.below_lo θ X)), zero_add, Stability.rk, ← integral_const_mul]
    refine integral_mono (σ.integrable (by fun_prop) _) ((i _).sub (i _)) fun x => ?_
    obtain m | m := le_total |x - φ| (π / 2)
    · have ⟨_, _⟩ := abs_le.1 m
      simp only [f]
      grw [Stability.arch_le_one, max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; linarith
    · simp only [Stability.arch_of_ge m, mul_zero, sub_nonneg, f]; gcongr; linarith
  have m := h.mass_le p.le l (σ.between_slice θ (θ + κ) X).1 (σ.cuts_hi (by linarith) X)
  rw [← mul_sub, ← integral_sub (i _) (i _), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [rk _ le_rfl (by linarith), rk (θ + κ - π / 2) (by linarith) (by linarith)]

theorem abs_le_of_slices {cn' : D → D} (h : IsCone σ cn) (k : IsCone σ cn') (p : 0 < κ) (l : κ ≤ π / 2) {Q : D → Prop} {t : D → ℝ} {ε a b : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (cut : ∀ {θ A X B}, σ.Cuts θ A X B → Q X → Q A ∧ Q B ∧ t X = t A + t B) (zero : ∀ X, IsZero X → t X = 0)
    (thin : ∀ θ N, σ.Between θ (θ + κ) N → Q N → |t N| ≤ ε * σ.mass N + a * σ.mass (cn N) + b * σ.mass (cn' N)) (q : Q X) :
    |t X| ≤ ε * σ.mass X + 8 * π / (κ * sin κ) * (a * σ.mass (cn X) + b * σ.mass (cn' X)) := by
  obtain ⟨Φ, mΦ, lΦ⟩ := h.exists_potential p l X
  obtain ⟨Ψ, mΨ, lΨ⟩ := k.exists_potential p l X
  obtain ⟨⟨u, hu⟩, v, hv⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
  have z {θ} {Y : D} (x : σ.below θ Y) (y : σ.above θ Y) : IsZero Y := (IsZero.iff_id_eq_zero _).2 (x.perp y le_rfl _)
  have (j : ℕ) : |t (σ.lo (u + j * κ) X)| ≤ ε * σ.mass (σ.lo (u + j * κ) X) + a * Φ (u + j * κ) + b * Ψ (u + j * κ) := by
    induction j with
    | zero =>
      have z := z (σ.below_lo u X) (hu.lo _)
      simpa [zero _ z, σ.mass_zero z] using add_nonneg (mul_nonneg pa (mΦ u).1) (mul_nonneg pb (mΨ u).1)
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      have c := σ.cuts_lo (le_add_of_nonneg_right (a := u + j * κ) p.le) X
      obtain ⟨-, q, e⟩ := cut c (cut (σ.cuts ..) q).1
      grw [e, σ.mass_cuts c, abs_add_le, ih, thin _ _ (σ.between_slice ..) q, lΦ, lΨ]; linarith
  obtain ⟨j, lj⟩ := exists_nat_ge ((v - u) / κ)
  rw [div_le_iff₀ p] at lj
  have z := z ((hv.hi (u + j * κ)).mono (by linarith)) (σ.above_hi ..)
  grw [(cut (σ.cuts (u + j * κ) X) q).2.2, σ.mass_cuts (σ.cuts (u + j * κ) X), zero _ z, σ.mass_zero z, add_zero, this, (mΦ _).2, (mΨ _).2]; linarith

end FormsAsCovers.Boundary.Flat
