import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.DualZetaIntegral₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {y : LocalCorrespondence.LF}

theorem whittaker_glOne_apply {σ : LocalCorrespondence.Irr y 1} {ω : y.Kˣ →* ℂˣ} {ψ : AddChar y.K Circle}
    (h : ∀ g v, σ.π g v = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • v) {W : y.G 1 → ℂ} (hW : W ∈ σ.Wh ψ)
    (g : y.G 1) : W g = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) * W 1 := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  simp [h]

theorem one_apply {τ : LocalCorrespondence.Irr y 1} {ψ : AddChar y.K Circle}
    (h : ∀ g v, τ.π g v = v) {W : y.G 1 → ℂ} (hW : W ∈ τ.Wh ψ) (g : y.G 1) : W g = W 1 := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  simp [h]

theorem tilde_apply (W : y.G 1 → ℂ) (g : y.G 1) : LocalCorrespondence.tilde W g = W g⁻¹ := by
  have e : (g⁻¹).valᵀ.submatrix Fin.rev id = (g⁻¹).val := by
    ext i j
    simp [Fin.eq_zero i, Fin.eq_zero j]
  have hd : ((g⁻¹).val).det ≠ 0 := (Matrix.GeneralLinearGroup.det g⁻¹).ne_zero
  rw [LocalCorrespondence.tilde, e, LocalCorrespondence.ev, dif_pos hd]
  congr 1
  exact Units.ext rfl

theorem norm_eq_one_of_glOne_maximalCompact (k : RamanujanSelberg.KO y.v 1) : ‖k.1.val 0 0‖ = 1 := by
  obtain ⟨u, hu⟩ := k.2
  rw [← hu]
  have e : (Matrix.GeneralLinearGroup.map (y.v.adicCompletionIntegers y.F).subtype u).val 0 0
      = ((u.val 0 0 : y.v.adicCompletionIntegers y.F) : y.K) := rfl
  have hd : u.val 0 0 * (u⁻¹).val 0 0 = 1 := by
    have := congrFun (congrFun u.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have h1 : ∀ z : y.v.adicCompletionIntegers y.F, ‖(z : y.K)‖ ≤ 1 := fun z =>
    Valued.toNormedField.norm_le_one_iff.mpr z.2
  have hm : ‖((u.val 0 0 : y.v.adicCompletionIntegers y.F) : y.K)‖ *
      ‖(((u⁻¹).val 0 0 : y.v.adicCompletionIntegers y.F) : y.K)‖ = 1 := by
    rw [← norm_mul, show ((u.val 0 0 : y.v.adicCompletionIntegers y.F) : y.K) *
      (((u⁻¹).val 0 0 : y.v.adicCompletionIntegers y.F) : y.K) = 1 from congrArg Subtype.val hd, norm_one]
  rw [e]
  nlinarith [h1 (u.val 0 0), h1 ((u⁻¹).val 0 0), norm_nonneg ((u.val 0 0 : y.v.adicCompletionIntegers y.F) : y.K)]

theorem pow_nrm {ϖ : y.Kˣ} (D : LocalCorrespondence.Ms y) (h : RamanujanSelberg.Unif y.v ϖ) (k : ℕ) : ‖(ϖ : y.K) ^ k‖ = ‖(D.ϖ : y.K) ^ k‖ := by
  have e := SymplecticTransfer.norm_of_val y.v h
  rw [norm_pow, norm_pow, ArtinGaloisProofs.SplitUnramifiedVector.npi, e, _root_.zpow_neg_one]
  rfl

theorem cond_tr {ϖ : y.Kˣ} (D : LocalCorrespondence.Ms y) (h : RamanujanSelberg.Unif y.v ϖ) {f : ℕ} {ω : y.Kˣ →* ℂˣ} (hc : HasConductorExponent ϖ f ω) :
    HasConductorExponent D.ϖ f ω := by
  simpa only [HasConductorExponent, ArtinGalois.EllipticPrimeRank.Congr, pow_nrm D h] using hc

theorem natCast_pow_cpow_comm (q f : ℕ) (s : ℂ) : ((q : ℂ) ^ f) ^ s = ((q : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_succ, ← ih, ← Nat.cast_pow, Complex.natCast_mul_natCast_cpow]

theorem zetaDual : HatBallSt → GaussShellSt → ZetaDualSt := by
  intro hH hG y D σ τ ω ϖ f hϖ hψ hc hσ hτ
  obtain ⟨C, hC, hh⟩ := hH y D ϖ f hϖ hψ
  obtain ⟨gz, gn⟩ := hG y D ω f hψ (cond_tr D hϖ hc)
  set G := ∫ k : RamanujanSelberg.KO y.v 1, ((ω (D.ϖ ^ (-(f : ℤ)) * Matrix.GeneralLinearGroup.det k.1) : ℂ))⁻¹ *
      (D.ψ (((D.ϖ ^ (-(f : ℤ)) : y.Kˣ) : y.K) * k.1.val 0 0) : ℂ) ∂D.dk 1 with hGdef
  refine ⟨C * G, mul_ne_zero hC gn, fun W hW W' hW' s => ?_⟩
  have q1 : 1 < (y.q : ℝ) := ArtinGaloisProofs.SplitUnramifiedVector.q1 y
  have hb : ‖(ϖ : y.K) ^ f‖⁻¹ = (y.q : ℝ) ^ (f : ℤ) := by
    rw [pow_nrm D hϖ, norm_pow, ArtinGaloisProofs.SplitUnramifiedVector.npi, inv_pow, inv_inv, zpow_natCast]
  set F := fun g : y.G (0 + 1) => LocalCorrespondence.tilde W g * LocalCorrespondence.tilde W' g * LocalCorrespondence.hat D (ballOne ϖ f) (g.val (Fin.last 0)) *
    (‖g.val.det‖ : ℂ) ^ s with hFdef
  have hev : ∀ (a : Fin 1 → ℤ) (k : RamanujanSelberg.KO y.v 1),
      LocalCorrespondence.ev F (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) =
      if -(f : ℤ) ≤ a 0 then W 1 * W' 1 * C * (((y.q : ℝ) ^ (-a 0) : ℝ) : ℂ) ^ s *
        (((ω (D.ϖ ^ a 0 * Matrix.GeneralLinearGroup.det k.1) : ℂ))⁻¹ *
          (D.ψ (((D.ϖ ^ a 0 : y.Kˣ) : y.K) * k.1.val 0 0) : ℂ)) else 0 := by
    intro a k
    set M := diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val with hM
    have e00 : M 0 0 = ((D.ϖ ^ a 0 : y.Kˣ) : y.K) * k.1.val 0 0 := by rw [hM, diagonal_mul]
    have ed : M.det = M 0 0 := det_fin_one M
    have en : ‖M 0 0‖ = (y.q : ℝ) ^ (-a 0) := by
      rw [e00, norm_mul, norm_eq_one_of_glOne_maximalCompact, mul_one, ArtinGaloisProofs.SplitUnramifiedVector.nzp]
    have hd : M.det ≠ 0 := by
      rw [ed, e00]
      exact mul_ne_zero (Units.ne_zero _) (norm_ne_zero_iff.1 (by rw [norm_eq_one_of_glOne_maximalCompact]; exact one_ne_zero))
    have eu : Matrix.GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero M hd) =
        D.ϖ ^ a 0 * Matrix.GeneralLinearGroup.det k.1 := by
      apply Units.ext
      show M.det = _
      rw [ed, e00, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, det_fin_one]
    rw [LocalCorrespondence.ev, dif_pos hd, hFdef]
    dsimp only
    rw [tilde_apply, tilde_apply, whittaker_glOne_apply hσ hW, one_apply hτ hW', map_inv, map_inv, eu, Units.val_inv_eq_inv_val, hh]
    show _ * (if ‖M 0 0‖ ≤ _ then C * (D.ψ (M 0 0) : ℂ) else 0) * (‖M.det‖ : ℂ) ^ s = _
    rw [ed, en, hb, e00]
    by_cases h : -(f : ℤ) ≤ a 0
    · rw [if_pos h, if_pos ((zpow_le_zpow_iff_right₀ q1).2 (by omega))]
      ring
    · rw [if_neg h, if_neg (fun q => h (by have := (zpow_le_zpow_iff_right₀ q1).1 q; omega))]
      simp
  have hp : ∀ a : Fin 1 → ℤ, (∏ i : Fin 1, (y.q : ℂ) ^ ((((1 : ℕ) : ℤ) - 1 - 2 * i.val) * a i)) = 1 := by
    intro a
    simp
  show LocalCorrespondence.iwasawaIntegral₂ D F = _
  rw [LocalCorrespondence.iwasawaIntegral₂, tsum_eq_single (fun _ => -(f : ℤ))]
  · rw [hp, one_mul]
    simp only [hev, le_refl, if_true]
    rw [integral_const_mul, neg_neg, ← hGdef, zpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast, natCast_pow_cpow_comm]
    ring
  · intro a ha
    have h0 : a 0 ≠ -(f : ℤ) := fun h => ha (funext fun i => by rw [Fin.eq_zero i]; exact h)
    simp only [hev]
    by_cases h : -(f : ℤ) ≤ a 0
    · simp only [if_pos h]
      rw [integral_const_mul, gz (a 0) (by omega)]
      simp
    · simp [if_neg h]

end ArtinGaloisProofs.DualZetaIntegral₂

theorem ArtinGalois.EllipticWhittakerLocal.e6ZetaDual_holds : ArtinGalois.EllipticWhittakerLocal.E6ZetaDual := ArtinGaloisProofs.DualZetaIntegral₂.zetaDual
