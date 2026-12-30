import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.PositivityInjectivity
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.TranslationInvariance
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5_l2p
open ArtinGaloisProofs.a5_l2a (O)
variable {N : ℕ}

def rl (o : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (hr : r ≤ N) : ℝ :=
  (Matrix.of fun a b : Fin r => o ⟨N - r + a.val, by omega⟩ ⟨b.val, by omega⟩).det

theorem lowLeft_map (o : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (hr : r ≤ N) :
    ArtinGalois.KA.lowLeft (o.map (algebraMap ℝ ℂ)) r hr = ((rl o r hr : ℝ) : ℂ) := by
  unfold ArtinGalois.KA.lowLeft rl
  exact ((algebraMap ℝ ℂ).map_det _).symm

def ex (l : Fin N → ℤ) (j : Fin N) : ℤ :=
  if hj : j.val + 1 < N then l ⟨N - j.val - 1, by omega⟩ - l ⟨N - j.val - 2, by omega⟩
  else l ⟨0, by omega⟩

def ff (l : Fin N → ℤ) (o : O N) : ℝ :=
  ∏ j : Fin N, (rl (o : Matrix (Fin N) (Fin N) ℝ) (j.val + 1) j.isLt ^ ex l j) ^ 2

theorem vec_eq (l : Fin N → ℤ) (o : O N) :
    ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) = ((ff l o : ℝ) : ℂ) := by
  have h1 : ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) *
      ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ))ᴴ = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
    have : ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ))ᴴ =
        ((o : Matrix (Fin N) (Fin N) ℝ)ᵀ).map (algebraMap ℝ ℂ) := by
      ext i j; simp [conjTranspose_apply]
    rw [this, ← Matrix.map_mul]
    simp_all
  have h2 : ∀ j : Fin N, ArtinGalois.KA.dMin (1 : Matrix (Fin N) (Fin N) ℂ) j.val j.isLt.le = 1 := by
    intro j
    unfold ArtinGalois.KA.dMin
    refine (congrArg Matrix.det ?_).trans Matrix.det_one
    ext a b
    simp [Matrix.one_apply, Fin.ext_iff]
  unfold ArtinGalois.KA.vec
  rw [h1]
  simp only [h2, Complex.one_re, Real.one_rpow, Complex.ofReal_one, dite_eq_ite, ite_self,
    Finset.prod_const_one, mul_one]
  unfold ArtinGalois.KA.qq ff
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lowLeft_map]
  push_cast
  rw [← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  unfold ex
  split_ifs <;> push_cast <;> ring

theorem continuous_realMinor (r : ℕ) (hr : r ≤ N) : Continuous fun o : O N => rl (o : Matrix (Fin N) (Fin N) ℝ) r hr :=
  Continuous.matrix_det (continuous_matrix fun a b =>
    (continuous_apply (⟨b.val, by omega⟩ : Fin N)).comp
      ((continuous_apply (⟨N - r + a.val, by omega⟩ : Fin N)).comp continuous_subtype_val))

theorem realMinor_top_ne_zero (o : O N) (r : ℕ) (hr : r ≤ N) (h : r = N) : rl (o : Matrix (Fin N) (Fin N) ℝ) r hr ≠ 0 := by
  subst h
  have e : rl (o : Matrix (Fin r) (Fin r) ℝ) r hr = (o : Matrix (Fin r) (Fin r) ℝ).det := by
    unfold rl; congr 1; ext a b; simp
  rw [e]
  intro h0
  have hd := congrArg det ((Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).1 o.2)
  simp [h0] at hd

theorem continuous_orthogonalIntegrand (l : Fin N → ℤ) (hl : StrictMono l) : Continuous (ff l) := by
  refine continuous_finsetProd _ fun j _ => ((continuous_realMinor _ j.isLt).zpow₀ _ fun o => ?_).pow 2
  by_cases hj : j.val + 1 < N
  · right
    rw [ex, dif_pos hj]
    exact sub_nonneg.2 (hl.monotone (Fin.le_def.2 (show N - j.val - 2 ≤ N - j.val - 1 by omega)))
  · exact Or.inl (realMinor_top_ne_zero o _ _ (by omega))

def rv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = Fin.rev i then 1 else 0

theorem reversal_mul_transpose (n : ℕ) : rv n * (rv n)ᵀ = 1 := by
  ext i j
  simp [rv, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj, eq_comm]

theorem reversal_mem_orthogonalGroup (n : ℕ) : rv n ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).2 (by simpa [Matrix.star_eq_conjTranspose] using reversal_mul_transpose n)

theorem rl_rv_ne_zero (r : ℕ) (hr : r ≤ N) : rl (rv N) r hr ≠ 0 := by
  have e : rl (rv N) r hr = (rv r).det := by
    unfold rl; congr 1; ext a b
    have h : ((⟨b.val, by omega⟩ : Fin N) = Fin.rev ⟨N - r + a.val, by omega⟩) ↔ b = Fin.rev a := by
      simp only [Fin.ext_iff, Fin.val_rev]
      constructor <;> intro h <;> omega
    simp only [rv, Matrix.of_apply, h]
  rw [e]
  intro h0
  have hd := congrArg det (reversal_mul_transpose r)
  simp [h0] at hd

theorem main : ArtinGalois.EllipticWhittakerLocal.OrthogonalPeriodAtOnePos := by
  intro N l _ hl μ hμ _ hU I
  have : μ.IsOpenPosMeasure := ⟨fun U h h' => (hU U h h').ne'⟩
  have hI : I = ((∫ o, ff l o ∂μ : ℝ) : ℂ) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun o => vec_eq l o)).trans integral_complex_ofReal
  have h0 : ∀ o, 0 ≤ ff l o := fun o => Finset.prod_nonneg fun j _ => sq_nonneg _
  have hne : ff l ⟨rv N, reversal_mem_orthogonalGroup N⟩ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (zpow_ne_zero _ (rl_rv_ne_zero _ j.isLt))
  rw [hI]
  exact ⟨Complex.ofReal_im _, (continuous_orthogonalIntegrand l hl).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) h0 hne⟩

end ArtinGaloisProofs.a5_l2p

theorem ArtinGalois.EllipticWhittakerLocal.orthogonalIntegral_pos_holds : ArtinGalois.EllipticWhittakerLocal.L2P := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2P
  exact ArtinGaloisProofs.a5_l2p.main
