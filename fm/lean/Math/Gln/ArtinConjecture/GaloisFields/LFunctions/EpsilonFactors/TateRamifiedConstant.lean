import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.FunctionalEquationPairs
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SplitPlaceValue
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.CharacterContinuity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TateRamifiedLocalConstant
open LocalCorrespondence LocalCorrespondence.LF
variable {y : LocalCorrespondence.LF}

theorem q_gt (y : LocalCorrespondence.LF) : (1 : ℝ) < y.q := by
  have := ArtinGaloisProofs.GodementJacquetCases.q_two (x := y)
  exact_mod_cast (show 1 < y.q by omega)

theorem unif_norm_lt {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) : ‖(ϖ : y.K)‖ < 1 := by
  have : Valued.v (ϖ : y.K) < 1 := by rw [h]; rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  exact Valued.toNormedField.norm_lt_one_iff.2 this

theorem congr_norm {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) {f : ℕ} (hf : 1 ≤ f) {z : y.K} (hz : ArtinGalois.EllipticPrimeRank.Congr y ϖ f z) : ‖z‖ = 1 := by
  have h1 : ‖z - 1‖ < 1 := lt_of_le_of_lt hz (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (unif_norm_lt h) (by omega))
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := (1 : y.K)) (by rw [norm_one]; exact h1.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h1.le] at this

theorem ball_cc {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) {f : ℕ} (hf : 1 ≤ f) :
    IsLocallyConstant (ArtinGalois.EllipticWhittakerLocal.ballOne ϖ f) ∧ HasCompactSupport (ArtinGalois.EllipticWhittakerLocal.ballOne ϖ f) := by
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro b
    refine ⟨{b' | ‖b' 0 - b 0‖ < ‖(ϖ : y.K) ^ f‖}, isOpen_lt (by fun_prop) continuous_const, ?_, fun b' hb' => ?_⟩
    · show ‖b 0 - b 0‖ < _
      simp [ϖ.ne_zero]
    · have hb : ‖b' 0 - b 0‖ < ‖(ϖ : y.K) ^ f‖ := hb'
      have e : ArtinGalois.EllipticPrimeRank.Congr y ϖ f (b' 0) ↔ ArtinGalois.EllipticPrimeRank.Congr y ϖ f (b 0) := by
        constructor <;> intro hc
        · show ‖b 0 - 1‖ ≤ _
          rw [show b 0 - 1 = (b' 0 - 1) + (b 0 - b' 0) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc (by rw [norm_sub_rev]; exact hb.le))
        · show ‖b' 0 - 1‖ ≤ _
          rw [show b' 0 - 1 = (b 0 - 1) + (b' 0 - b 0) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc hb.le)
      simp only [ArtinGalois.EllipticWhittakerLocal.ballOne, e]
  · refine HasCompactSupport.intro (SymplecticTransfer.vec_ball_compact (F := y.F) (v := y.v) (ι := Fin 1) 1) fun b hb => ?_
    rw [ArtinGalois.EllipticWhittakerLocal.ballOne, if_neg]
    intro hc
    refine hb ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (congr_norm h hf hc).le

theorem one_eq {M : LocalCorrespondence.Mat 1} (h : M.det = 1) : M = 1 := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa [det_fin_one] using h

theorem inv_bot (V : LocalCorrespondence.WD y 1) {w : y.W} (hd : deg w = 0) (h : V.ρ w ≠ 1) : V.inv = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at ha
  have e := congrFun (ha w hd) 0
  simp [mulVec, dotProduct, sub_mul] at e
  rw [Submodule.mem_bot]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  by_contra hne
  refine h (one_eq ?_)
  rw [det_fin_one]
  exact mul_right_cancel₀ hne (by rw [one_mul]; exact sub_eq_zero.1 e)

theorem detOn_bot (A : LocalCorrespondence.Mat 1) : detOn A (⊥ : Submodule ℂ (Fin 1 → ℂ)) = 1 := by
  rw [detOn, dif_pos (fun a ha => by rw [Submodule.mem_bot] at ha ⊢; simp [ha])]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem lFactorInv_eq_one_of_invariants_eq_bot (V : LocalCorrespondence.WD y 1) (h : V.inv = ⊥) (Φ : y.W) : V.WeilDeligneLFactorInv Φ = fun _ => 1 := by
  funext s
  rw [WD.WeilDeligneLFactorInv, WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq, detOn_bot]

theorem eps_plain (V : LocalCorrespondence.WD y 1) (h : V.inv = ⊥) (E : LocalCorrespondence.EpsilonFactorFunction) (Φ : y.W) (ψ : AddChar y.K Circle) (s : ℂ) :
    V.eps E Φ ψ s = E y ψ (V.tr * nrm s) := by
  rw [WD.eps, WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq, detOn_bot, div_one, mul_one]

theorem exists_whittaker_apply_one_ne_zero (σ : LocalCorrespondence.Irr y 1) (ψ : AddChar y.K Circle) : ∃ W ∈ σ.Wh ψ, W 1 ≠ 0 := by
  have := σ.irr
  obtain ⟨a, ha⟩ : ∃ a : σ.V, a ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation σ.π)
    refine hST (Subrepresentation.toSubmodule_injective ?_)
    ext b
    rw [hc b]
    simp
  obtain ⟨Λ, hΛ⟩ := Module.Projective.exists_dual_ne_zero ℂ ha
  refine ⟨fun g => Λ (σ.π g a), ⟨Λ, a, fun u _ hd b => ?_, rfl⟩, by simpa using hΛ⟩
  obtain rfl : u = 1 := Units.ext (by
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [Units.val_one, Matrix.one_apply_eq]
    exact congrArg _ (hd i))
  simp

theorem quot_const (K : ℂ) (f : ℕ) {Ψ : ℂ → ℂ} (h : ∀ s, Ψ s = K * ((y.q : ℂ) ^ s) ^ f) :
    LocalCorrespondence.Quot y (fun _ => 1) Ψ fun s => K * ((y.q : ℂ) ^ s) ^ f :=
  ⟨⟨Polynomial.C K * Polynomial.X ^ f, 0, fun s => by simp⟩, 0, fun s _ => by simp [h s]⟩

theorem main {a : LocalCorrespondence.ArtinMapFamily} {εf : LocalCorrespondence.EpsilonFactorFunction} (hA : LocalCorrespondence.IsArt a) (hE : LocalCorrespondence.IsEps a εf) (hG : ArtinGalois.EllipticWhittakerLocal.ZetaOneSt)
    (hZ : ArtinGalois.EllipticWhittakerLocal.ZetaDualSt) (D : LocalCorrespondence.Ms y) (χ : LocalCorrespondence.WD y 1) (Φ : y.W) (ϖ : y.Kˣ) (f : ℕ) (hu : RamanujanSelberg.Unif y.v ϖ)
    (hψ : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) (hΦ : deg Φ = -1) (hf : 1 ≤ f)
    (h1 : ∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (a y w : y.K) → deg w = 0 → χ.ρ w = 1)
    (w₀ : y.W) (h0c : ArtinGalois.EllipticPrimeRank.Congr y ϖ (f - 1) (a y w₀ : y.K)) (h0d : deg w₀ = 0) (h0 : χ.ρ w₀ ≠ 1)
    (σ : LocalCorrespondence.Irr y 1) (ω : y.Kˣ →* ℂˣ) (hdet : ∀ w, (χ.ρ w).det = ω (a y w))
    (hπ : ∀ g v, σ.π g v = (ω (GeneralLinearGroup.det g) : ℂ) • v) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, χ.eps εf Φ D.ψ s = c * ((y.q : ℂ) ^ (-s)) ^ f := by
  obtain ⟨hsur, hnrm, -⟩ := hA y
  have hC : ArtinGalois.EllipticWhittakerLocal.HasConductorExponent ϖ f ω := by
    refine ⟨hf, fun z hz => ?_, a y w₀, ?_, h0c, fun h => h0 (one_eq ?_)⟩
    · obtain ⟨w, rfl⟩ := hsur z
      have hd : deg w = 0 := by
        have e := (hnrm w).symm.trans (congr_norm hu hf hz)
        rw [← zpow_zero (y.q : ℝ)] at e
        exact zpow_right_injective₀ (by linarith [q_gt y]) (q_gt y).ne' e
      refine Units.ext ?_
      rw [← hdet w, h1 w hz hd, det_one, Units.val_one]
    · rw [hnrm, h0d, zpow_zero]
    · rw [hdet, h, Units.val_one]
  obtain ⟨χ', hdual⟩ := ArtinGaloisProofs.ZetaGammaFactorProduct.dual_ex χ
  have hi : χ.inv = ⊥ := inv_bot χ h0d h0
  have hi' : χ'.inv = ⊥ := by
    refine inv_bot χ' h0d fun h => h0 (one_eq ?_)
    obtain ⟨B, -, hB⟩ := hdual
    have e := congrArg Matrix.det (hB w₀)
    rw [h, mul_one, det_mul, det_transpose] at e
    exact mul_right_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero B) (by rw [one_mul]; exact e)
  let τ : LocalCorrespondence.Irr y 1 := ArtinGaloisProofs.PrincipalSeriesConstituent.chi 1 (by simp)
  have hτ : ∀ g v, τ.π g v = v := fun g v => by
    show ((1 : y.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂ) • v = v
    simp
  have hcc : σ.IsCentralCharacter ω := fun z v => by
    rw [hπ]
    congr 3
    ext
    simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.val_det_apply]
  have hcc' : τ.IsCentralCharacter 1 := fun z v => by rw [hτ]; simp
  have hFE := ((hE.one y D σ τ ω χ χ' Φ hcc hcc' hdet hdual hΦ) 1 hcc').2 0 rfl rfl
  obtain ⟨C, hC0, hCe⟩ := hG y D σ τ ω ϖ f hu hf hπ hτ hC.2.1
  obtain ⟨C', hC'0, hC'e⟩ := hZ y D σ τ ω ϖ f hu hψ hC hπ hτ
  obtain ⟨W, hW, hW1⟩ := exists_whittaker_apply_one_ne_zero σ D.ψ
  obtain ⟨W', hW', hW'1⟩ := exists_whittaker_apply_one_ne_zero τ D.ψ⁻¹
  obtain ⟨e, e', he, he', heq⟩ := hFE.2.2 (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' (ArtinGalois.EllipticWhittakerLocal.ballOne ϖ f),
      LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D (ArtinGalois.EllipticWhittakerLocal.ballOne ϖ f)))
    ⟨W, hW, W', hW', _, (ball_cc hu hf).1, (ball_cc hu hf).2, rfl⟩
  rw [lFactorInv_eq_one_of_invariants_eq_bot χ hi] at he
  rw [lFactorInv_eq_one_of_invariants_eq_bot χ' hi'] at he'
  have u := ArtinGaloisProofs.GodementJacquetCases.quot_uniq he (quot_const (C * W 1 * W' 1) 0 fun s => by simp [hCe W hW W' hW' s])
  have u' := ArtinGaloisProofs.GodementJacquetCases.quot_uniq he' (quot_const (C' * W 1 * W' 1) f (hC'e W hW W' hW'))
  refine ⟨C' * (y.q : ℂ) ^ f / C, div_ne_zero (mul_ne_zero hC'0 (pow_ne_zero _ ArtinGaloisProofs.GodementJacquetCases.q0)) hC0, fun s => ?_⟩
  have e1 := heq s
  simp only [u, u', Nat.sub_self, pow_zero, one_mul, mul_one, sub_eq_add_neg, Complex.cpow_add _ _ ArtinGaloisProofs.GodementJacquetCases.q0,
    Complex.cpow_one, mul_pow] at e1
  rw [eps_plain χ hi, div_mul_eq_mul_div, eq_div_iff hC0]
  refine mul_right_cancel₀ (mul_ne_zero hW1 hW'1) ?_
  linear_combination -e1

end ArtinGaloisProofs.TateRamifiedLocalConstant

namespace ArtinGalois.EllipticWhittakerLocal

theorem e6TateRam_holds : ArtinGalois.EllipticWhittakerLocal.E6TateRam := by
  intro hR hG hZ a εf rr hL y D χ Φ ϖ f hu hψ hΦ hf h1 h2
  obtain ⟨w₀, h0c, h0d, h0⟩ := h2
  obtain ⟨σ, ω, hdet, hπ⟩ := hR a εf rr hL y χ
  exact ArtinGaloisProofs.TateRamifiedLocalConstant.main hL.1 hL.2.1 hG hZ D χ Φ ϖ f hu hψ hΦ hf h1 w₀ h0c h0d h0 σ ω hdet hπ

end ArtinGalois.EllipticWhittakerLocal
