import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.CongruenceIndex
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def finitePlaceCellIndex (R : ℕ) (y : RamanujanSelberg.G k r) : Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4) :=
  fun i j => kap R (y.val i j).2

omit [IsCMField k] in
theorem cell_fin (R : ℕ) (hR : 0 < R) (y y' : RamanujanSelberg.G k r) (hy : y ∈ SliceBoundedDenominatorSet R) (hy' : y' ∈ SliceBoundedDenominatorSet R)
    (h : finitePlaceCellIndex R y = finitePlaceCellIndex R y') (v : RamanujanSelberg.Pl k) (i j : Fin r) : Valued.v (finitePlaceComponentHom v ((y'⁻¹ * y).val i j)) ≤ 1 := by
  have hid : (y'⁻¹ * y).val = 1 + (y'⁻¹).val * (y.val - y'.val) := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
  rw [hid, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Matrix.one_apply]; split_ifs
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]; exact zero_le
  · refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul, Matrix.sub_apply, map_sub]
    have h1 : Valued.v (R : v.adicCompletion k) * Valued.v (finitePlaceComponentHom v ((y'⁻¹).val i l)) ≤ 1 := by
      rw [← map_mul]; exact (hy' v i l).2
    have hz : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * (y.val l j).2 v) ≤ 1 := fun v => (hy v l j).1
    have hz' : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * (y'.val l j).2 v) ≤ 1 := fun v => (hy' v l j).1
    have h2 : Valued.v (finitePlaceComponentHom v (y.val l j) - finitePlaceComponentHom v (y'.val l j)) ≤ Valued.v (R : v.adicCompletion k) ^ 3 :=
      kap_eq R hR _ _ hz hz' (congrFun (congrFun h l) j) v
    have hR1 : Valued.v (R : v.adicCompletion k) ≤ 1 := by
      have := valued_algebraMap_natCast_le_one v R; rwa [map_natCast] at this
    calc Valued.v (finitePlaceComponentHom v ((y'⁻¹).val i l)) * Valued.v (finitePlaceComponentHom v (y.val l j) - finitePlaceComponentHom v (y'.val l j))
        ≤ Valued.v (finitePlaceComponentHom v ((y'⁻¹).val i l)) * Valued.v (R : v.adicCompletion k) ^ 3 := by gcongr
      _ = (Valued.v (R : v.adicCompletion k) * Valued.v (finitePlaceComponentHom v ((y'⁻¹).val i l))) *
            Valued.v (R : v.adicCompletion k) ^ 2 := by rw [pow_succ]; ac_rfl
      _ ≤ 1 * 1 := by
          gcongr
          exact pow_le_one₀ zero_le hR1
      _ = 1 := one_mul 1

def infinitePlaceCellIndex (M : ℝ) (y : RamanujanSelberg.G k r) : InfinitePlace k → Fin r → Fin r → ℤ × ℤ :=
  fun w i j => (⌊(cI w y i j).re * M⌋, ⌊(cI w y i j).im * M⌋)

omit [NumberField k] [IsCMField k] in
theorem close_of_floor (M : ℝ) (hM : 0 < M) (a b : ℂ) (h1 : ⌊a.re * M⌋ = ⌊b.re * M⌋)
    (h2 : ⌊a.im * M⌋ = ⌊b.im * M⌋) : ‖a - b‖ ≤ 2 / M := by
  have e1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have e2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_mul, abs_mul, abs_of_pos hM] at e1 e2
  have f1 : |(a - b).re| ≤ 1 / M := by rw [Complex.sub_re, le_div_iff₀ hM]; exact e1.le
  have f2 : |(a - b).im| ≤ 1 / M := by rw [Complex.sub_im, le_div_iff₀ hM]; exact e2.le
  calc ‖a - b‖ ≤ |(a - b).re| + |(a - b).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / M + 1 / M := add_le_add f1 f2
    _ = 2 / M := by ring

theorem row_le_mnorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) : ∑ l, ‖A i l‖ ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact Finset.single_le_sum (f := fun i => ∑ l, ‖A i l‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

theorem cell_inf (hr : 1 ≤ r) (T : ℝ) (hT : 0 < T) (y y' : RamanujanSelberg.G k r) (hy' : ∀ w, bs w y' ≤ T)
    (h : infinitePlaceCellIndex (2 * r * r * T) y = infinitePlaceCellIndex (2 * r * r * T) y') (w : InfinitePlace k) (i j : Fin r) :
    ‖infinitePlaceComponentHom w ((y'⁻¹ * y).val i j)‖ ≤ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set M : ℝ := 2 * r * r * T with hMdef
  have hM : 0 < M := by positivity
  have hP : cI w (y'⁻¹ * y) = 1 + cI w y'⁻¹ * (cI w y - cI w y') := by
    rw [mul_sub, complexComponent_mul_distrib, ← complexComponent_mul_distrib w y'⁻¹ y', inv_mul_cancel, complexComponent_map_one]; abel
  show ‖cI w (y'⁻¹ * y) i j‖ ≤ 2
  rw [hP, Matrix.add_apply, Matrix.mul_apply]
  have hd : ∀ l, ‖(cI w y - cI w y') l j‖ ≤ 2 / M := by
    intro l
    have := congrFun (congrFun (congrFun h w) l) j
    simp only [infinitePlaceCellIndex, Prod.mk.injEq] at this
    exact close_of_floor M hM _ _ this.1 this.2
  have hinv : ArtinGalois.KA.entrywiseNorm (cI w y'⁻¹) ≤ T := (le_add_of_nonneg_left (mnorm_nonneg _)).trans (hy' w)
  calc ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j + ∑ l, cI w y'⁻¹ i l * (cI w y - cI w y') l j‖
      ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j‖ + ∑ l, ‖cI w y'⁻¹ i l‖ * (2 / M) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        exact Finset.sum_le_sum fun l _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hd l) (norm_nonneg _)
    _ ≤ 1 + T * (2 / M) := by
        gcongr
        · rw [Matrix.one_apply]; split_ifs <;> simp
        · rw [← Finset.sum_mul]; gcongr; exact (row_le_mnorm _ i).trans hinv
    _ ≤ 2 := by
        rw [hMdef]
        have : T * (2 / (2 * r * r * T)) = 1 / (r * r) := by field_simp
        rw [this]
        have : (1 : ℝ) / (r * r) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
end ArtinGaloisProofs.SliceL2Bound
