module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.SymplecticSymmetry
public import Gln.AbcConjecture.NumberFields.Preliminaries.Matrix.JacobiReduction
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex AbcNumberFields.Preliminaries₃

private theorem map_im_intCongr {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = intCongr U (τ.map Complex.im) := by
  ext i j
  simp [intCongr, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_intCongr {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (intCongr U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [intCongr, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem map_im_add_single {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem reducesTo_succ {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, JacobiReduced Y →
      (∀ x : Fin (g + 1) → ℝ, cJ * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → cJ * Y i i ≤ Y j j) ∧ ∀ i j, cJ * |Y i j| ≤ Y i i) :
    ReducesTo (g + 1) M (cJ / 2) := by
  intro τ hτ
  have hbdd := TrackedSymmetry.bddAbove_det_im (M := M) hτ
  have hne : (Set.range fun Γ : TrackedSymmetry (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, TrackedSymmetry.refl (g + 1) M, rfl⟩
  have hpos : 0 < (((TrackedSymmetry.refl (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup hne (half_lt_self hs)
  have hτ₀ : Siegel (Γ₀.act τ) := Γ₀.siegel_act hτ
  obtain ⟨U, hU, hUJ⟩ := exists_jacobiReduced hτ₀.2
  obtain ⟨Γ₁', hΓ₁'⟩ := exists_trackedSymmetry_unimodular hM h4 hU
  have hτ₁ : Siegel ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).siegel_act hτ
  have hY₁ : ((Γ₁'.comp Γ₀).act τ).map Complex.im = intCongr U ((Γ₀.act τ).map Complex.im) := by
    rw [TrackedSymmetry.comp_act, hΓ₁' _ hτ₀, map_im_intCongr]
  obtain ⟨Γ₂', hΓ₂'⟩ := exists_trackedSymmetry_translation (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have hact₂ : ((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [TrackedSymmetry.comp_act, hΓ₂' _ hτ₁]
  have hτ₂ : Siegel ((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) := (Γ₂'.comp (Γ₁'.comp Γ₀)).siegel_act hτ
  have hY₂ : ((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = intCongr U ((Γ₀.act τ).map Complex.im) := by
    rw [hact₂, map_im_add_single, hY₁]
  have hdet₂ : sSup (Set.range fun Γ : TrackedSymmetry (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [hY₂, det_intCongr hU]
    exact h₀
  have hre : |(((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [hact₂]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := hJ _ (hY₂ ▸ hUJ)
  by_cases hhalf : 1 / 2 ≤ (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(Γ₂'.comp (Γ₁'.comp Γ₀)).toThetaSymmetry, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self hcJ.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at hhalf
    obtain ⟨Γ₃, hΓ₃⟩ := exists_trackedSymmetry_partialInversion (g := g) hM h4
    have h3 := (hΓ₃ _ hτ₂).2
    have hle : ((Γ₃.act ((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : TrackedSymmetry (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨Γ₃.comp (Γ₂'.comp (Γ₁'.comp Γ₀)), rfl⟩
    have him : 0 < (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre2 := abs_le.mp hre
    have hlt : ‖((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((Γ₃.act ((Γ₂'.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem reducesTo_siegelDenom (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : ReducesTo g M (1 / siegelDenom g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨ThetaSymmetry.refl 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (siegelDenom (g + 1) : ℝ) = 2 * jacobiDenom (g + 1) := by
      have h : siegelDenom (g + 1) = 2 * jacobiDenom (g + 1) := by
        simp only [siegelDenom, jacobiDenom]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / siegelDenom (g + 1) = 1 / jacobiDenom (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact reducesTo_succ hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (jacobiDenom_pos _)))
      fun _ hJ => hJ.bounds_of_jacobiDenom

theorem exactReduction : ExactReduction := fun g =>
  ⟨1 / siegelDenom g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold siegelDenom; positivity)),
    fun _ hM h4 => reducesTo_siegelDenom g hM h4⟩

end AbcNumberFields.ThetaHeights
