import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.UnitaryConjugationNorm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ka3
open ArtinGalois.KA
variable {N : ℕ}

def MinorPowerFactor (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ j : Fin N, if hj : 0 < j.val then
    (((dMin (h * h.conjTranspose) j.val j.isLt.le).re ^ (-1 - ((l j : ℝ) - l ⟨j.val - 1, by omega⟩)) : ℝ) : ℂ)
    else 1

theorem vec_eq (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) : vec l h = qq l h * MinorPowerFactor l h := rfl

theorem minorPowerFactor_congr (l : Fin N → ℤ) (h h' : Matrix (Fin N) (Fin N) ℂ) (e : h * hᴴ = h' * h'ᴴ) :
    MinorPowerFactor l h = MinorPowerFactor l h' := by
  unfold MinorPowerFactor; rw [e]

theorem norm_Rf_le_Dp_rpow_neg (l : Fin N → ℤ) (κ : ℕ) (hgap : ∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i)
    (h : Matrix (Fin N) (Fin N) ℂ) (hp : (h * hᴴ).PosDef)
    (hq : (h * hᴴ) * (h * hᴴ).map (starRingEnd ℂ) = 1) (hd : (h * hᴴ).det = 1) :
    ‖MinorPowerFactor l h‖ ≤ PrincipalMinorProduct (h * hᴴ) ^ (-(κ:ℝ)) := by
  set p := h * hᴴ
  have hf : ∀ j : Fin N, 1 ≤ (pm p (fun k : Fin N => j.val ≤ k.val)).re :=
    fun j => one_le_f p hp hq hd _
  unfold MinorPowerFactor PrincipalMinorProduct
  rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun j _ => by linarith [hf j])]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  by_cases hj : 0 < j.val
  · rw [dif_pos hj, Complex.norm_real, Real.norm_eq_abs, dMin_eq,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hf j]) _)]
    apply Real.rpow_le_rpow_of_exponent_le (hf j)
    have := hgap ⟨j.val - 1, by omega⟩ j (by rw [Fin.lt_def]; simp only; omega)
    have h2 : ((κ:ℤ):ℝ) ≤ ((l j - l ⟨j.val - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  · rw [dif_neg hj, norm_one]
    have h0 : pm p (fun k : Fin N => j.val ≤ k.val) = 1 := by
      rw [principalMinor_congr p _ (fun k : Fin N => 0 ≤ k.val) (fun k => by omega)]
      exact principalMinor_univ_eq_one p hp hq hd
    rw [h0, Complex.one_re, Real.one_rpow]

theorem entry_le_mnorm (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ entrywiseNorm A := by
  unfold entrywiseNorm
  calc ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)

theorem det_cont {X m : Type*} [TopologicalSpace X] [Fintype m] [DecidableEq m] (P : X → Matrix m m ℂ)
    (hP : ∀ i j, Continuous (fun t => P t i j)) : Continuous (fun t => (P t).det) := by
  simp only [det_apply']
  exact continuous_finsetSum _ (fun σ _ => continuous_const.mul
    (continuous_finsetProd _ (fun i _ => hP _ _)))

theorem continuous_minorProduct {X : Type*} [TopologicalSpace X] (l : Fin N → ℤ)
    (hgap : ∀ i j : Fin N, i < j → (1:ℤ) ≤ l j - l i)
    (P : X → Matrix (Fin N) (Fin N) ℂ) (hP : ∀ i j, Continuous (fun t => P t i j))
    (hdet : ∀ t, (P t).det ≠ 0) : Continuous (fun t => qq l (P t)) := by
  simp only [minorProduct_eq_prod_lowLeft]
  refine continuous_finsetProd _ (fun j _ => ?_)
  have hd : Continuous (fun t => lowLeft (P t) (j.val + 1) j.isLt) := by
    unfold lowLeft
    exact det_cont _ (fun a b => hP _ _)
  apply hd.zpow₀
  intro t
  by_cases hj : j.val + 1 < N
  · exact Or.inr (ee_nonneg_of_gap l hgap j hj)
  · left; rw [lowLeft_top _ _ _ (by omega)]; exact hdet t

theorem continuous_minorPowerFactor {X : Type*} [TopologicalSpace X] (l : Fin N → ℤ) (P : X → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i j, Continuous (fun t => P t i j))
    (hpos : ∀ t (j : Fin N), 0 < (dMin (P t * (P t)ᴴ) j.val j.isLt.le).re) :
    Continuous (fun t => MinorPowerFactor l (P t)) := by
  unfold MinorPowerFactor
  refine continuous_finsetProd _ (fun j _ => ?_)
  by_cases hj : 0 < j.val
  · simp only [dif_pos hj]
    refine Complex.continuous_ofReal.comp (Continuous.rpow_const ?_ (fun t => Or.inl (hpos t j).ne'))
    refine Complex.continuous_re.comp ?_
    unfold dMin
    refine det_cont _ (fun a b => ?_)
    simp only [of_apply, mul_apply, conjTranspose_apply]
    exact continuous_finsetSum _ (fun k _ => (hP _ _).mul (continuous_star.comp (hP _ _)))
  · simp only [dif_neg hj]; exact continuous_const

end ArtinGaloisProofs.ka3
