import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Integrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.WhittakerUnfolding
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.MeasureTransport
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

local instance borelK : BorelSpace x.K := ⟨rfl⟩

theorem ofReal_nn {t : x.K} : ENNReal.ofReal ‖t‖⁻¹ = ((‖t‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]; simp

theorem pi_scale (D : Ms x) {ι : Type} [Fintype ι] {t : x.K} (ht : t ≠ 0) :
    (Measure.pi fun _ : ι => D.dx).map (fun u i => t * u i) =
      (ENNReal.ofReal ‖t‖⁻¹) ^ Fintype.card ι • Measure.pi fun _ : ι => D.dx := by
  have := D.haar
  have hm := SymplecticTransfer.addHaar_map_mul_left_local D.dx ht
  rw [ofReal_nn] at hm ⊢
  have hs0 : SigmaFinite (((‖t‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) • D.dx) := by
    rw [← ENNReal.smul_def]; infer_instance
  have hs : ∀ _ : ι, SigmaFinite (Measure.map (fun y : x.K => t * y) D.dx) := fun _ => by
    rw [hm]; exact hs0
  rw [Measure.pi_map_pi (hμ := hs) (fun _ => (measurable_const_mul t).aemeasurable)]
  simp only [hm]
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem int_scale (D : Ms x) {ι : Type} [Fintype ι] {t : x.K} (ht : t ≠ 0) (G : (ι → x.K) → ℂ) :
    ∫ u, G (fun i => t * u i) ∂(Measure.pi fun _ : ι => D.dx) =
      ((‖t‖⁻¹ ^ Fintype.card ι : ℝ) : ℂ) * ∫ u, G u ∂(Measure.pi fun _ : ι => D.dx) := by
  let e : (ι → x.K) ≃ᵐ (ι → x.K) :=
    MeasurableEquiv.piCongrRight (fun _ => (Homeomorph.mulLeft₀ t ht).toMeasurableEquiv)
  have he : (e : (ι → x.K) → (ι → x.K)) = fun u i => t * u i := rfl
  have h1 := integral_map_equiv e G (μ := Measure.pi fun _ : ι => D.dx)
  rw [he, pi_scale D ht, integral_smul_measure] at h1
  rw [← h1, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.2 (norm_nonneg _)), Complex.real_smul]

def sc (t : x.K) (ht : t ≠ 0) : x.G 1 :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal fun _ => t) (by simp [ht])

theorem ev_mulR {m : ℕ} (F : x.G m → ℂ) (c : x.G m) (M : Matrix (Fin m) (Fin m) x.K) :
    ev (fun g => F (g * c)) M = ev F (M * c.val) := by
  unfold ev
  by_cases hM : M.det ≠ 0
  · have h2 : (M * c.val).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hM (GeneralLinearGroup.det c).ne_zero
    rw [dif_pos hM, dif_pos h2]
    exact congrArg F (Units.ext (by rw [Units.val_mul]; rfl))
  · have h2 : ¬ (M * c.val).det ≠ 0 := by
      rw [not_not] at hM ⊢; rw [Matrix.det_mul, hM, zero_mul]
    rw [dif_neg hM, dif_neg h2]

theorem diag_shift (D : Ms x) (a : Fin 1 → ℤ) (k : Matrix (Fin 1) (Fin 1) x.K) (e : ℤ) :
    diagonal (fun i => (D.ϖ ^ a i).val) * k * diagonal (fun _ => ((D.ϖ ^ e : x.Kˣ) : x.K)) =
      diagonal (fun i => (D.ϖ ^ ((a + Function.const (Fin 1) e : Fin 1 → ℤ) i)).val) * k := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, _root_.zpow_add, Units.val_mul]
  ring

theorem quotientIntegral_rankOne_mul_uniformizer_zpow (D : Ms x) (Ψ : x.G 1 → ℂ) (e : ℤ) :
    iwasawaIntegral₂ D (fun h => Ψ (h * sc ((D.ϖ ^ e : x.Kˣ) : x.K) (Units.ne_zero _))) = iwasawaIntegral₂ D Ψ := by
  unfold iwasawaIntegral₂
  simp only [ev_mulR]
  have h2 : ∀ (a : Fin 1 → ℤ) (k : RamanujanSelberg.KO x.v 1),
      diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val * (sc ((D.ϖ ^ e : x.Kˣ) : x.K) (Units.ne_zero _)).val =
      diagonal (fun i => (D.ϖ ^ ((a + Function.const (Fin 1) e : Fin 1 → ℤ) i)).val) * k.1.val := fun a k => diag_shift D a _ e
  simp only [h2]
  have hw : ∀ a : Fin 1 → ℤ, (∏ i : Fin 1, (x.q : ℂ) ^ ((((1 : ℕ) : ℤ) - 1 - 2 * (i.val : ℤ)) * a i)) = 1 := by
    intro a; simp
  simp only [hw, one_mul]
  exact (Equiv.addRight (Function.const (Fin 1) e)).tsum_eq
    (fun a => ∫ k, ev Ψ (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk 1)

theorem ev_ev {m : ℕ} (F : x.G m → ℂ) (N M : Matrix (Fin m) (Fin m) x.K) (_hN : N.det ≠ 0) :
    ev (fun g => ev F (g.val * N)) M = ev F (M * N) := by
  by_cases hM : M.det ≠ 0
  · rw [ev, dif_pos hM]; rfl
  · have h2 : ¬ (M * N).det ≠ 0 := by
      rw [not_not] at hM ⊢; rw [Matrix.det_mul, hM, zero_mul]
    rw [ev, dif_neg hM, ev, dif_neg h2]

theorem sc_val (t : x.K) (ht : t ≠ 0) : (sc t ht).val = diagonal fun _ => t := rfl

theorem block_mul_diagonal {j : ℕ} (h : x.G 1) (u : Fin j × Fin 1 → x.K) {t : x.K} (ht : t ≠ 0) :
    blk n h u * dg (n := n) t = blk n (h * sc t ht) (fun p => t * u p) := by
  ext a b
  unfold dg
  rw [Matrix.mul_diagonal]
  unfold blk
  simp only [of_apply]
  by_cases hb : b.val < 1
  · have hb0 : b.val = 0 := by omega
    simp only [dif_pos hb, if_pos hb0]
    by_cases ha : a.val < 1
    · simp only [dif_pos ha, Units.val_mul, sc_val, Matrix.mul_diagonal]
    · simp only [dif_neg ha]
      split_ifs <;> simp [mul_comm]
  · have hb0 : b.val ≠ 0 := by omega
    simp only [dif_neg hb, if_neg hb0, mul_one]

theorem det_sc (h : x.G 1) {t : x.K} (ht : t ≠ 0) : (h * sc t ht).val.det = h.val.det * t := by
  rw [Units.val_mul, Matrix.det_mul, sc_val, Matrix.det_diagonal, Fin.prod_univ_one]

theorem zetaIntegral_mul_diagonal (D : Ms x) (j : ℕ) (F : x.G n → ℂ) (e : ℤ) (s : ℂ) :
    RankinSelbergIntegralLowerRank D j (fun g => ev F (g.val * dg (n := n) ((D.ϖ ^ e : x.Kˣ) : x.K))) (fun _ : x.G 1 => 1) s =
    (((‖((D.ϖ ^ e : x.Kˣ) : x.K)‖⁻¹ ^ Fintype.card (Fin j × Fin 1) : ℝ) : ℂ) *
      (((‖((D.ϖ ^ e : x.Kˣ) : x.K)‖⁻¹ : ℝ) : ℂ) ^ (s - ((n : ℂ) - ((1 : ℕ) : ℂ)) / 2))) *
      RankinSelbergIntegralLowerRank D j F (fun _ : x.G 1 => 1) s := by
  set t : x.K := ((D.ϖ ^ e : x.Kˣ) : x.K) with htdef
  have ht : t ≠ 0 := Units.ne_zero _
  have hdt : (dg (n := n) t).det ≠ 0 := by
    unfold dg; rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp [ht]
  unfold RankinSelbergIntegralLowerRank
  set σ : ℂ := s - ((n : ℂ) - ((1 : ℕ) : ℂ)) / 2
  set J : x.G 1 → ℂ := fun h => (∫ u : Fin j × Fin 1 → x.K, ev F (blk n h u) ∂Measure.pi fun _ => D.dx) *
    (fun _ : x.G 1 => (1 : ℂ)) h * (‖h.val.det‖ : ℂ) ^ σ with hJ
  have key : (fun h : x.G 1 => (∫ u : Fin j × Fin 1 → x.K,
      ev (fun g => ev F (g.val * dg (n := n) t)) (blk n h u) ∂Measure.pi fun _ => D.dx) *
      (fun _ : x.G 1 => (1 : ℂ)) h * (‖h.val.det‖ : ℂ) ^ σ) =
      fun h => ((((‖t‖⁻¹ ^ Fintype.card (Fin j × Fin 1) : ℝ) : ℂ) * (((‖t‖⁻¹ : ℝ) : ℂ) ^ σ))) * J (h * sc t ht) := by
    funext h
    simp only [hJ]
    rw [show (fun u : Fin j × Fin 1 → x.K => ev (fun g => ev F (g.val * dg (n := n) t)) (blk n h u)) =
      fun u => ev F (blk n (h * sc t ht) (fun p => t * u p)) from funext fun u => by rw [ev_ev F _ _ hdt, block_mul_diagonal h u ht]]
    rw [int_scale D ht (fun u => ev F (blk n (h * sc t ht) u))]
    have hd : ‖h.val.det‖ = ‖(h * sc t ht).val.det‖ * ‖t‖⁻¹ := by
      rw [det_sc, norm_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 ht), mul_one]
    rw [hd, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))]
    ring
  rw [key, ArtinGaloisProofs.WhittakerGodementJacquetUnfold.intN_const_mul₅, quotientIntegral_rankOne_mul_uniformizer_zpow D J e]

end ArtinGaloisProofs.WhittakerZetaUnfolding
