import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.LinearChangeOfVariables
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.Hilbert90
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

section
variable {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {ψ : AddChar ℂ Circle} {κ : ℕ} {C : ℝ}

theorem cont_Gc (hN : 0 < N) (hΦ : Continuous Φ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (hψ : Continuous ψ) (hE : ∀ j, j ≤ N → ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → UnipotentNormIntegral κ j x < ∞)
    (c m : ℕ) (hc : c ≤ N) {y : Matrix (Fin N) (Fin N) ℂ} (hy : IsUnit y.det) :
    Continuous (fun d : Fin m → ℝ => G Φ ψ c (uc m d * y)) := by
  have hm : Continuous (fun d : Fin m → ℝ => uc m d * y) := (continuous_columnUnipotent₅ m).mul continuous_const
  exact continuous_iff_continuousAt.2 fun d =>
    (contAt_G hN hΦ hdec hψ c (isUnit_det_columnUnipotent_mul m d hy) (hE c hc _ (isUnit_det_columnUnipotent_mul m d hy))).comp
      (f := fun d : Fin m → ℝ => uc m d * y) hm.continuousAt

theorem isUnit_det_complexRowReplaced (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (w : Fin j → ℝ) (hw : w ⟨j - 1, by omega⟩ ≠ 0) :
    IsUnit (complexRowReplacedIdentity N j w).det := by
  rw [det_complexRowReplaced, det_rowReplacedIdentity N j w hj hjN.le]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hw)

theorem G_inv (hN : 0 < N) (hΦ : Continuous Φ) (hψ : Continuous ψ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (hE : ∀ j, j ≤ N → ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → UnipotentNormIntegral κ j x < ∞)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (w : Fin j → ℝ) (hw : w ⟨j - 1, by omega⟩ ≠ 0) :
    ∀ k c : ℕ, c + k = N → j + 1 ≤ c → ∃ l : ℝ, 0 < l ∧
      ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → G Φ ψ c (complexRowReplacedIdentity N j w * x) = l * G Φ ψ c x := by
  have hp := isUnit_det_complexRowReplaced j hj hjN w hw
  intro k
  induction k with
  | zero =>
    intro c hc _
    refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [show c = N by omega, G_top, G_top, FF_pC_mul_eq j w hp, Complex.ofReal_one, one_mul]
  | succ k ih =>
    intro c hc hjc
    obtain ⟨l, hl, hlx⟩ := ih (c + 1) (by omega) (by omega)
    have hcN : c < N := by omega
    have hdet : (rowReplacedIdentity c j w).det ≠ 0 := by rw [det_rowReplacedIdentity c j w hj (by omega)]; exact hw
    refine ⟨|(rowReplacedIdentity c j w).det| * l, mul_pos (abs_pos.2 hdet) hl, fun x hx => ?_⟩
    have hpx : IsUnit (complexRowReplacedIdentity N j w * x).det := by rw [Matrix.det_mul]; exact hp.mul hx
    have hcont : Continuous (fun d : Fin c → ℝ => G Φ ψ (c + 1) (uc c d * (complexRowReplacedIdentity N j w * x)) * chi ψ (uc c d)) :=
      (cont_Gc hN hΦ hdec hψ hE (c + 1) c hcN hpx).mul ((cont_chi (N := N) hψ).comp (continuous_columnUnipotent₅ (N := N) c))
    rw [G_rec hN hΦ hψ hdec c hcN hpx (hE c hcN.le _ hpx), G_rec hN hΦ hψ hdec c hcN hx (hE c hcN.le _ hx),
      integral_eq_abs_det_mul_integral_mulVec c (rowReplacedIdentity c j w) hdet _ hcont]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp only
    have hc1 : 1 ≤ c := by omega
    rw [← Matrix.mul_assoc, uc_mulVec_mul_pC_eq_pC_mul_uc j c (by omega) hcN w e, Matrix.mul_assoc, hlx _ (isUnit_det_columnUnipotent_mul c e hx),
      char_columnUnipotent, char_columnUnipotent]
    have hchi : chi ψ (ImaginaryColumnMatrix (N := N) c ((rowReplacedIdentity c j w).mulVec e)) = chi ψ (ImaginaryColumnMatrix (N := N) c e) := by
      unfold chi; rw [superdiagonalSum_columnMatrix c hc1 hcN, superdiagonalSum_columnMatrix c hc1 hcN, rowReplacedIdentity_mulVec_last_of_lt j c (by omega) w e]
    rw [hchi, mul_assoc]

theorem char_columnMatrix_eq_exp (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) {c0 : ℝ}
    (hψe : ∀ z : ℂ, (ψ z : ℂ) = Complex.exp (Complex.I * c0 * z.im)) (v : Fin j → ℝ) :
    chi ψ (ImaginaryColumnMatrix (N := N) j v) = Complex.exp (-(Complex.I * (c0 * v ⟨j - 1, by omega⟩ : ℝ))) := by
  unfold chi
  rw [superdiagonalSum_columnMatrix j hj hjN, hψe, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem vanishing_succ_of_vanishing (hF : ArtinGalois.EllipticWhittakerLocal.CharacterFormFourierInjective) (hN : 0 < N) (hΦ : Continuous Φ) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (hψR : ∀ x : ℝ, ψ (x : ℂ) = 1)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (hE : ∀ j, j ≤ N → ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → UnipotentNormIntegral κ j x < ∞)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (hG : ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → G Φ ψ j x = 0) :
    ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → G Φ ψ (j + 1) x = 0 := by
  intro x hx
  obtain ⟨c0, hc0, hψe⟩ := hF.1 ψ hψ hψ1 hψR
  set f : (Fin j → ℝ) → ℂ := fun e => G Φ ψ (j + 1) (uc j e * x) with hf
  have hfc : Continuous f := cont_Gc hN hΦ hdec hψ hE (j + 1) j hjN hx
  have hfi : Integrable f := by
    refine ⟨hfc.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ e, ‖f e‖ₑ < ∞ := by
      calc ∫⁻ e, ‖f e‖ₑ ≤ ∫⁻ e, ENNReal.ofReal (max C 0) * UnipotentNormIntegral κ (j + 1) (uc j e * x) :=
            lintegral_mono fun e => enorm_G_le hN hdec (j + 1) (isUnit_det_columnUnipotent_mul j e hx)
        _ = ENNReal.ofReal (max C 0) * UnipotentNormIntegral κ j x := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Eh_eq_lintegral_succ j hjN hx]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE j hjN.le x hx)
    exact hfin
  set FT : (Fin j → ℝ) → ℂ := fun ξ => ∫ t, f t * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * t i)) with hFT
  have hnexp : ∀ (ξ t : Fin j → ℝ), ‖Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * t i))‖ = 1 := by
    intro ξ t
    have hS : ∑ i, (ξ i : ℂ) * t i = ((∑ i, ξ i * t i : ℝ) : ℂ) := by push_cast; rfl
    rw [hS, Complex.norm_exp]; simp
  have hFTc : Continuous FT := by
    refine continuous_of_dominated (bound := fun t => ‖f t‖) (fun ξ => ?_) (fun ξ => ae_of_all _ fun t => ?_)
      hfi.norm (ae_of_all _ fun t => ?_)
    · exact (by fun_prop : Continuous fun t : Fin j → ℝ =>
        f t * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * t i))).aestronglyMeasurable
    · rw [norm_mul, hnexp, mul_one]
    · fun_prop
  have hFT0 : ∀ w : Fin j → ℝ, w ⟨j - 1, by omega⟩ ≠ 0 → FT (fun i => c0 * w i) = 0 := by
    intro w hw
    have hp := isUnit_det_complexRowReplaced j hj hjN w hw
    have hpx : IsUnit (complexRowReplacedIdentity N j w * x).det := by rw [Matrix.det_mul]; exact hp.mul hx
    obtain ⟨l, hl, hlx⟩ := G_inv hN hΦ hψ hdec hE j hj hjN w hw (N - (j + 1)) (j + 1) (by omega) le_rfl
    have hdet : (rowReplacedIdentity j j w).det ≠ 0 := by rw [det_rowReplacedIdentity j j w hj le_rfl]; exact hw
    have key : G Φ ψ j (complexRowReplacedIdentity N j w * x) = ((|(rowReplacedIdentity j j w).det| * l : ℝ) : ℂ) * FT (fun i => c0 * w i) := by
      have hcont : Continuous (fun d : Fin j → ℝ => G Φ ψ (j + 1) (uc j d * (complexRowReplacedIdentity N j w * x)) * chi ψ (uc j d)) :=
        (cont_Gc hN hΦ hdec hψ hE (j + 1) j hjN hpx).mul ((cont_chi (N := N) hψ).comp (continuous_columnUnipotent₅ (N := N) j))
      rw [G_rec hN hΦ hψ hdec j hjN hpx (hE j hjN.le _ hpx), integral_eq_abs_det_mul_integral_mulVec j (rowReplacedIdentity j j w) hdet _ hcont]
      push_cast
      rw [mul_assoc]
      congr 1
      rw [hFT, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun e => ?_)
      simp only [hf]
      rw [← Matrix.mul_assoc, uc_mulVec_mul_pC_eq_pC_mul_uc j j le_rfl hjN w e, Matrix.mul_assoc, hlx _ (isUnit_det_columnUnipotent_mul j e hx),
        char_columnUnipotent, char_columnMatrix_eq_exp j hj hjN hψe, rowReplacedIdentity_mulVec_replaced_row j j hj le_rfl w e]
      have hs : ∑ i, ((c0 * w i : ℝ) : ℂ) * (e i : ℂ) = ((c0 * ∑ k : Fin j, w k * e ⟨k.val, k.2⟩ : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]; ring
    have h0 := hG _ hpx
    rw [key] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (Complex.ofReal_ne_zero.2 (mul_pos (abs_pos.2 hdet) hl).ne')
    · exact h
  have hFTall : ∀ ξ : Fin j → ℝ, FT ξ = 0 := by
    intro ξ
    set lj : Fin j := ⟨j - 1, by omega⟩
    let g : ℝ → ℂ := fun t => FT (fun i => ξ i + if i = lj then t else 0)
    have hg : Continuous g := hFTc.comp (continuous_pi fun i => continuous_const.add
      (continuous_if_const _ (fun _ => continuous_id) (fun _ => continuous_const)))
    have hgz : g = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (-(ξ lj))) hg continuous_const fun t ht => ?_
      have ht' : ξ lj + t ≠ 0 := fun h => ht (by simp only [Set.mem_singleton_iff]; linarith)
      have hw : (fun i => (ξ i + if i = lj then t else 0) / c0) lj ≠ 0 := by
        simp only; exact div_ne_zero ht' hc0
      have := hFT0 (fun i => (ξ i + if i = lj then t else 0) / c0) hw
      simp only [g]
      convert this using 2
      funext i; field_simp
    have := congrFun hgz 0
    simp only [g, add_zero, ite_self] at this
    exact this
  have hf0 := hF.2 j f hfc hfi hFTall
  have h1 : uc (N := N) j (0 : Fin j → ℝ) = 1 := by
    rw [uc]; have : ImaginaryColumnMatrix (N := N) j (0 : Fin j → ℝ) = 0 := by ext a b; simp [ImaginaryColumnMatrix]
    rw [this, add_zero]
  have := congrFun hf0 0
  simp only [hf, h1, Matrix.one_mul, Pi.zero_apply] at this
  exact this

theorem main (hF : ArtinGalois.EllipticWhittakerLocal.CharacterFormFourierInjective) (hI : ArtinGalois.EllipticWhittakerLocal.UnipotentOrbitIntegrableOfDecay) (hN : 0 < N) (hκ : N * N < κ) (hΦ : Continuous Φ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hψR : ∀ x : ℝ, ψ (x : ℂ) = 1)
    (hW : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det → ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) = 0)
    (s : Matrix (Fin N) (Fin N) ℂ) (hs : s * s.map conj = 1) : Φ s = 0 := by
  have hE := Eh_lt_top_of_unipotentOrbitIntegrable (κ := κ) hN hκ hI
  have key : ∀ j, j ≤ N → ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → G Φ ψ j x = 0 := by
    intro j
    induction j with
    | zero => intro _ x hx; rw [← G0_eq]; exact hW x hx
    | succ j ih =>
      intro hj x hx
      rcases Nat.eq_zero_or_pos j with h0 | hj1
      · subst h0
        rw [← G_zero hN hΦ hψ hdec hx (hE 0 (Nat.zero_le _) x hx)]
        exact ih (Nat.zero_le _) x hx
      · exact vanishing_succ_of_vanishing hF hN hΦ hψ hψ1 hψR hdec hE j hj1 (by omega) (ih (by omega)) x hx
  have h90 : ArtinGalois.EllipticWhittakerLocal.HilbertNinetyUnitDet := ArtinGalois.EllipticWhittakerLocal.hilbertNinetyUnitDetClaim_holds
  obtain ⟨g, hg, -, rfl⟩ := h90 N s hs
  have := key N le_rfl g hg
  rw [G_top] at this
  exact this

end

end ArtinGaloisProofs.a5_l2c
