import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShellFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.RowColumnUnfolding
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.UnipotentCoordinates
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.ZetaIntegral
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerShellTorusReduction
variable {x : LF} {m : ℕ}

def Gam (D : Ms x) (W : x.G (m + 1) → ℂ) (Φ : Fn x (m + 1)) (s : ℂ) (a : Fin (m + 1) → ℤ) (t : x.K)
    (φ : ℂ → ℝ≥0∞) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) : ℝ≥0∞ :=
  ∫⁻ r : Fin (m + 1 - 1) → x.K, φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * M)) ∂Measure.pi fun _ => D.dx

theorem continuous_uR : Continuous (fun r : Fin m → x.K => (uR (n := m + 1) r : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
  ((Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp ArtinGaloisProofs.z6swap.uRg_cont).congr
    fun r => ArtinGaloisProofs.z6swap.uRg_val r

theorem measurable_ft_of_continuous (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (X : α → Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (hX : Continuous X) :
    Measurable (fun p => ShellFunction D W Φ s a t (X p)) :=
  (ArtinGaloisProofs.UnipotentIntegralSwap.measurable_Ft D hΦ hK s a ht).comp
    (continuous_pi fun i => continuous_pi fun j => hX.matrix_elem i j).measurable

theorem gam_meas (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (fun M : Fin (m + 1) → Fin (m + 1) → x.K => Gam D W Φ s a t φ (Matrix.of M)) := by
  have := D.haar
  have h := hφ.comp (measurable_ft_of_continuous D hΦ hK s a ht
    (fun p : (Fin (m + 1) → Fin (m + 1) → x.K) × (Fin m → x.K) =>
      (C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * Matrix.of p.1)
    ((continuous_const.matrix_mul (continuous_uR.comp continuous_snd)).matrix_mul continuous_fst))
  exact h.lintegral_prod_right'

theorem gam_sing (D : Ms x) (W : x.G (m + 1) → ℂ) (Φ : Fn x (m + 1)) (s : ℂ) (a : Fin (m + 1) → ℤ) (t : x.K)
    {φ : ℂ → ℝ≥0∞} (hφ0 : φ 0 = 0) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (hM : M.det = 0) :
    Gam D W Φ s a t φ M = 0 := by
  unfold Gam
  have : ∀ r : Fin (m + 1 - 1) → x.K, ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * M) = 0 := by
    intro r; unfold ShellFunction; rw [if_neg]; intro h
    apply ArtinGaloisProofs.UnipotentIntegralSwap.det_ne_of_inSh h
    rw [det_mul, hM, mul_zero]
  simp [this, hφ0]

theorem gam_right (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) (φ : ℂ → ℝ≥0∞) (g j : x.G (m + 1)) (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) mm) :
    Gam D W Φ s a t φ (g.val * j.val) = Gam D W Φ s a t φ g.val := by
  unfold Gam
  refine lintegral_congr fun r => ?_
  have e : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K, (C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) r * M =
      ((ArtinGaloisProofs.z6swap.CompanionShiftGL (m := m) ht)⁻¹ * ArtinGaloisProofs.z6swap.firstRowUnipotent₂ (m := m) r).val * M := by
    intro M; rw [Units.val_mul, ArtinGaloisProofs.z6swap.Cg_inv_val, ArtinGaloisProofs.z6swap.uRg_val]; rfl
  rw [e, e, ← Matrix.mul_assoc, ← Units.val_mul, ArtinGaloisProofs.UnipotentIntegralSwap.Ft_mul_of_mem_principalCongruenceSubgroupGL D hΦ hK s a ht _ j hj]

theorem gam_supp (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K} (ht : t ≠ 0) {φ : ℂ → ℝ≥0∞} (hφ0 : φ 0 = 0) (g : x.G (m + 1))
    (h : Gam D W Φ s a t φ g.val ≠ 0) : ∃ v τ j, τ ≠ 0 ∧ InPrincipalCongruenceSubgroup mm j ∧ g.val = unip v * dg τ * j := by
  obtain ⟨r, hr⟩ : ∃ r : Fin (m + 1 - 1) → x.K, φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * g.val)) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h; unfold Gam; simp [hc]
  have hF : ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * g.val) ≠ 0 := fun h0 => hr (by rw [h0, hφ0])
  have hΦne : Φ (uR (n := m + 1) r * g.val) ≠ 0 := by
    intro h0; apply hF; unfold ShellFunction
    split_ifs
    · have e : C0 (n := m + 1) t * ((C0 t)⁻¹ * uR (n := m + 1) r * g.val) = uR (n := m + 1) r * g.val := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (ArtinGaloisProofs.ShellIntegralChangeOfVariables.C0_unit (by omega) ht),
          Matrix.one_mul]
      rw [e, h0, mul_zero]
    · rfl
  set gg : x.G (m + 1) := unipotentGL₂ (ArtinGaloisProofs.ShellIntegralChangeOfVariables.vR (n := m + 1) r) * g with hgg
  have hgv : gg.val = uR (n := m + 1) r * g.val := by
    rw [hgg, Units.val_mul, val_unipotentGL, ← ArtinGaloisProofs.ShellIntegralChangeOfVariables.uR_unip_coordinates]
  obtain ⟨v, τ, j, hτ, hj, e⟩ := hΦ.2.2.2.2 gg (by rw [hgv]; exact hΦne)
  obtain ⟨u', hu'⟩ := ArtinGaloisProofs.UnipotentIntegralSwap.unipotentGL_inv (ArtinGaloisProofs.ShellIntegralChangeOfVariables.vR (n := m + 1) r)
  obtain ⟨u'', hu''⟩ := ArtinGaloisProofs.UnipotentIntegralSwap.unipotentGL_mul u' v
  refine ⟨u'', τ, j, hτ, hj, ?_⟩
  have eg : g = (unipotentGL₂ (ArtinGaloisProofs.ShellIntegralChangeOfVariables.vR (n := m + 1) r))⁻¹ * gg := by rw [hgg, inv_mul_cancel_left]
  have e3 : unip u'' = unip u' * unip v := by
    rw [← val_unipotentGL, ← hu'', Units.val_mul, val_unipotentGL, val_unipotentGL]
  rw [eg, hu', Units.val_mul, e, val_unipotentGL, e3]
  simp only [Matrix.mul_assoc]

theorem uR_zero_zero (r : Fin m → x.K) : uR (n := m + 1) r 0 0 = 1 := by simp [uR]

theorem uR_zero_succ (r : Fin m → x.K) (j : Fin m) : uR (n := m + 1) r 0 j.succ = r j := by
  simp only [uR, of_apply]
  rw [if_neg (Fin.succ_ne_zero j).symm, dif_pos (by simp)]
  congr 1

theorem uR_succ_zero (r : Fin m → x.K) (i : Fin m) : uR (n := m + 1) r i.succ 0 = 0 := by
  simp only [uR, of_apply]
  rw [if_neg (Fin.succ_ne_zero i), dif_neg (by simp)]

theorem uR_succ_succ (r : Fin m → x.K) (i j : Fin m) : uR (n := m + 1) r i.succ j.succ = if i = j then 1 else 0 := by
  simp only [uR, of_apply, Fin.succ_inj]
  rw [dif_neg (by simp)]

theorem unip_00 (v : UnipotentIndex (m + 1) → x.K) : unip v 0 0 = 1 := by simp [unip]

theorem unip_s0 (v : UnipotentIndex (m + 1) → x.K) (i : Fin m) : unip v i.succ 0 = 0 := by
  simp [unip, Fin.succ_ne_zero]

theorem unip_0s (v : UnipotentIndex (m + 1) → x.K) (j : Fin m) : unip v 0 j.succ = v ⟨(0, j.succ), Fin.succ_pos j⟩ := by
  simp only [unip, of_apply]
  rw [if_neg (Fin.succ_ne_zero j).symm, dif_pos (Fin.succ_pos j)]

def vE (v : UnipotentIndex (m + 1) → x.K) : UnipotentIndex (m + 1) → x.K := fun p => if 0 < p.1.1.val then v p else 0

def unipotentFirstRow (v : UnipotentIndex (m + 1) → x.K) : Fin m → x.K := fun j => v ⟨(0, j.succ), Fin.succ_pos j⟩

def UnipotentLowerRightBlock (v : UnipotentIndex (m + 1) → x.K) : Matrix (Fin m) (Fin m) x.K := Matrix.of fun i j => unip v i.succ j.succ

theorem unip_vE_zero_succ (v : UnipotentIndex (m + 1) → x.K) (j : Fin m) : unip (vE v) 0 j.succ = 0 := by
  rw [unip_0s]; simp [vE]

theorem unip_vE_succ (v : UnipotentIndex (m + 1) → x.K) (i : Fin m) (j : Fin (m + 1)) : unip (vE v) i.succ j = unip v i.succ j := by
  simp only [unip, of_apply, vE]
  split_ifs with h1 h2 <;> simp_all

theorem det_unipotentLowerRightBlock (v : UnipotentIndex (m + 1) → x.K) : (UnipotentLowerRightBlock v).det = 1 := by
  have hbt : (UnipotentLowerRightBlock v).BlockTriangular id := by
    intro i j hij
    simp only [UnipotentLowerRightBlock, of_apply]
    exact ArtinGaloisProofs.UnipotentIntegralSwap.unip_lt v _ _ (Fin.succ_lt_succ_iff.2 hij)
  rw [Matrix.det_of_upperTriangular hbt]
  exact Finset.prod_eq_one fun i _ => by simp only [UnipotentLowerRightBlock, of_apply]; exact ArtinGaloisProofs.UnipotentIntegralSwap.unipotent_diag_entry v _

theorem unip_eq_unip_vE_mul_uR (v : UnipotentIndex (m + 1) → x.K) : unip v = unip (vE v) * uR (n := m + 1) (unipotentFirstRow v) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vE, unip_00, unip_0s, unip_s0, unip_vE_zero_succ, unip_vE_succ, uR_zero_zero, uR_zero_succ, uR_succ_zero, uR_succ_succ, unipotentFirstRow]

theorem dec2 (v : UnipotentIndex (m + 1) → x.K) (r : Fin m → x.K) :
    uR (n := m + 1) r * unip (vE v) = unip (vE v) * uR (n := m + 1) (r ᵥ* UnipotentLowerRightBlock v) := by
  ext i j
  rw [mul_apply, mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vE, unip_00, unip_0s, unip_s0, unip_vE_zero_succ, unip_vE_succ, uR_zero_zero, uR_zero_succ, uR_succ_zero, uR_succ_succ, vecMul, dotProduct, UnipotentLowerRightBlock]

theorem dec3 (r r' : Fin m → x.K) : uR (n := m + 1) r * uR (n := m + 1) r' = uR (n := m + 1) (r + r') := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [uR_zero_zero, uR_zero_succ, uR_succ_zero, uR_succ_succ, add_comm]

def wv (v : UnipotentIndex (m + 1) → x.K) : UnipotentIndex (m + 1) → x.K := fun p =>
  if h : p.1.2.val + 1 = m + 1 then 0 else
    v ⟨(⟨p.1.1.val + 1, by have := p.1.1.isLt; have := Fin.lt_def.1 p.2; omega⟩,
      ⟨p.1.2.val + 1, by have := p.1.2.isLt; omega⟩), by
        rw [Fin.lt_def]; have := Fin.lt_def.1 p.2; simp only; omega⟩

theorem wv_eq_zero_of_last_column (v : UnipotentIndex (m + 1) → x.K) (p : UnipotentIndex (m + 1)) (h : p.1.2.val + 1 = m + 1) : wv v p = 0 := by
  unfold wv; exact dif_pos h

theorem sh_wv_eq_vE (v : UnipotentIndex (m + 1) → x.K) : ArtinGaloisProofs.UnipotentIntegralSwap.sh (wv v) = vE v := by
  funext p
  have h12 := Fin.lt_def.1 p.2
  have h2 := p.1.2.isLt
  simp only [ArtinGaloisProofs.UnipotentIntegralSwap.sh, wv, vE]
  split_ifs with h1 h3
  · exfalso; simp at h3; omega
  · congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  · rfl

theorem conj' {t : x.K} (ht : t ≠ 0) (v : UnipotentIndex (m + 1) → x.K) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) :
    (C0 (n := m + 1) t)⁻¹ * (unip (vE v) * X) = unip (wv v) * ((C0 (n := m + 1) t)⁻¹ * X) := by
  have hc := ArtinGaloisProofs.UnipotentIntegralSwap.C0_conj t (wv v) (wv_eq_zero_of_last_column v)
  rw [sh_wv_eq_vE] at hc
  have hu := ArtinGaloisProofs.ShellIntegralChangeOfVariables.C0_unit (n := m + 1) (by omega) ht
  have e : (C0 (n := m + 1) t)⁻¹ * unip (vE v) = unip (wv v) * (C0 (n := m + 1) t)⁻¹ :=
    calc (C0 (n := m + 1) t)⁻¹ * unip (vE v)
        = (C0 (n := m + 1) t)⁻¹ * (unip (vE v) * C0 t) * (C0 (n := m + 1) t)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (C0 (n := m + 1) t)⁻¹ * (C0 t * unip (wv v)) * (C0 (n := m + 1) t)⁻¹ := by rw [hc]
      _ = unip (wv v) * (C0 (n := m + 1) t)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]

theorem point {t : x.K} (ht : t ≠ 0) (v : UnipotentIndex (m + 1) → x.K) (r : Fin m → x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) :
    (C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) r * (unip v * M) =
      unip (wv v) * ((C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) (r ᵥ* UnipotentLowerRightBlock v + unipotentFirstRow v) * M) := by
  have d2 : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K,
      uR (n := m + 1) r * (unip (vE v) * X) = unip (vE v) * (uR (n := m + 1) (r ᵥ* UnipotentLowerRightBlock v) * X) := fun X => by
    rw [← Matrix.mul_assoc, dec2, Matrix.mul_assoc]
  have d3 : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K,
      uR (n := m + 1) (r ᵥ* UnipotentLowerRightBlock v) * (uR (n := m + 1) (unipotentFirstRow v) * X) = uR (n := m + 1) (r ᵥ* UnipotentLowerRightBlock v + unipotentFirstRow v) * X :=
    fun X => by rw [← Matrix.mul_assoc, dec3]
  rw [unip_eq_unip_vE_mul_uR v]
  simp only [Matrix.mul_assoc]
  rw [d2, conj' ht, d3]

theorem gam_left (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ) (v : UnipotentIndex (m + 1) → x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) :
    Gam D W Φ s a t φ (unip v * M) = Gam D W Φ s a t φ M := by
  have := D.haar
  unfold Gam
  show ∫⁻ r : Fin m → x.K, φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (unip v * M))) ∂Measure.pi (fun _ : Fin m => D.dx) =
    ∫⁻ r : Fin m → x.K, φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * M)) ∂Measure.pi (fun _ : Fin m => D.dx)
  simp_rw [point ht v, ArtinGaloisProofs.UnipotentIntegralSwap.Ft_unip_mul D hΦ hW s a ht (wv v) (wv_eq_zero_of_last_column v)]
  set G : (Fin m → x.K) → ℝ≥0∞ := fun r => φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * M)) with hGdef
  have hG : Measurable G := hφ.comp (measurable_ft_of_continuous D hΦ hK s a ht
    (fun r : Fin m → x.K => (C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) r * M)
    ((continuous_const.matrix_mul continuous_uR).matrix_mul continuous_const))
  set A : GL (Fin m) x.K := Matrix.GeneralLinearGroup.mkOfDetNeZero (UnipotentLowerRightBlock v) (by rw [det_unipotentLowerRightBlock]; exact one_ne_zero)
  have hmap : (Measure.pi fun _ : Fin m => D.dx).map (fun y => y ᵥ* A.val) = Measure.pi fun _ : Fin m => D.dx := by
    have h := ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx D A
    have hd : A.val.det = 1 := det_unipotentLowerRightBlock v
    rw [hd, norm_one, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have e1 : ∫⁻ r, G (r ᵥ* UnipotentLowerRightBlock v + unipotentFirstRow v) ∂(Measure.pi fun _ : Fin m => D.dx) =
      ∫⁻ r, (fun y => G (unipotentFirstRow v + y)) (r ᵥ* A.val) ∂(Measure.pi fun _ : Fin m => D.dx) := by
    congr 1; funext r; rw [add_comm]; rfl
  show ∫⁻ r, G (r ᵥ* UnipotentLowerRightBlock v + unipotentFirstRow v) ∂(Measure.pi fun _ : Fin m => D.dx) = ∫⁻ r, G r ∂(Measure.pi fun _ : Fin m => D.dx)
  have hvm : Measurable (fun y : Fin m → x.K => y ᵥ* A.val) :=
    (continuous_id.matrix_vecMul continuous_const).measurable
  have h2 := lintegral_map (μ := Measure.pi fun _ : Fin m => D.dx) (hG.comp (measurable_const_add (unipotentFirstRow v))) hvm
  rw [hmap] at h2
  rw [e1]
  refine h2.symm.trans ?_
  exact lintegral_add_left_eq_self G (unipotentFirstRow v)

end ArtinGaloisProofs.WhittakerShellTorusReduction
