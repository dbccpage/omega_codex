import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.GaugeBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.SelfConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.TorusIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.InverseNormBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

theorem xb (W W' : GL (Fin r) 𝕜 → ℂ) (r₀ r₁ : ℕ) (B B' : ℕ → ℝ) (hG : HasGaugeBound r₀ B W) (hG' : HasGaugeBound r₁ B' W') (Φ : (Fin r → 𝕜) → ℂ) (C R : ℝ)
    (hC : ∀ y, ‖Φ y‖ ≤ C) (hR : ∀ y, Φ y ≠ 0 → ‖y‖ ≤ R) (N₀ : ℕ) : ∃ K : ℝ, ∀ (T : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜), IsUnitaryGL o →
    ‖W (dg T * o)‖ * ‖W' (dg T * o)‖ * ‖Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o))‖ ≤ K * ∏ i, ((md (T i).val)⁻¹ ^ (r₀ + r₁) * ((1 + ‖(T i).val‖) ^ N₀)⁻¹) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set N := r * (N₀ + (dd 𝕜 + 1) * (r₀ + r₁)) with hN
  refine ⟨(|B N| * (C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r)) * |B' 0| * 2 ^ N, fun T o ho => ?_⟩
  have hp := height_pos₂ T
  have a1 := s1 W r₀ B hG Φ C R hC hR N T o ho
  have a2 : ‖W' (dg T * o)‖ ≤ |B' 0| * hgt T ^ r₁ := by
    have := hG' 0 1 T o unipotent_one₂ ho
    simp only [pow_zero, ite_self, Finset.prod_const_one, mul_one, one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hp _).le)
  have hρ : ∀ i, 0 ≤ ‖(rt T i).val‖ := fun i => norm_nonneg _
  refine fin_bound r (r₀ + r₁) N₀ (dd 𝕜) GeneralLinearForms.Proofs₂.HaarGroupIntegrability.one_le_realDegree₂ (fun i => ‖(T i).val‖) (fun i => norm_pos_iff.2 (T i).ne_zero) _ _
    (∏ i, (1 + ‖(rt T i).val‖)) (by positivity) (by positivity) ?_ (le_prod_of_telescoping r _ _ hρ (rt1 T) (rt2 T)) ?_
  · calc (1 : ℝ) = ∏ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by linarith [hρ i]
  · rw [← hN]
    have h0 : (0 : ℝ) ≤ (1 + (1 + r * R ^ 2)) := by positivity
    calc _ = (‖W (dg T * o)‖ * ‖Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o))‖ * (∏ i, (1 + ‖(rt T i).val‖)) ^ N) * ‖W' (dg T * o)‖ := by ring
      _ ≤ ((|B N| * (C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r)) * hgt T ^ r₀) * (|B' 0| * hgt T ^ r₁) :=
        mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = (|B N| * (C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r)) * |B' 0| * hgt T ^ (r₀ + r₁) := by rw [pow_add]; ring
      _ = _ := rfl

theorem nrm (W W' : GL (Fin r) 𝕜 → ℂ) (Φ : (Fin r → 𝕜) → ℂ) (s : ℂ) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) (t : Fin r → 𝕜) (ht : ∀ i, t i ≠ 0) :
    ‖inI (fun x => archZetaIntegrand le_rfl W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) o t‖ =
      ‖W (dg (fun i => Units.mk0 _ (ht i)) * o)‖ * ‖W' (dg (fun i => Units.mk0 _ (ht i)) * o)‖ * ‖Φ (ArchimedeanWhittaker.lastRow₃ (dg (fun i => Units.mk0 _ (ht i)) * o))‖ *
        ∏ i : Fin r, (md (t i) ^ s.re * md (t i) ^ (2 * (i.val : ℝ) - r)) := by
  unfold inI
  rw [dif_pos ht]
  unfold archZetaIntegrand
  have hd := modulus_det_diagonal_mul_unitary (fun i => Units.mk0 _ (ht i)) o ho
  simp only [Units.val_mk0] at hd
  have hdp : 0 < md (dg (fun i => Units.mk0 _ (ht i)) * o).val.det := by rw [hd]; exact Finset.prod_pos fun i _ => md_pos (ht i)
  have e2 : ∀ i : Fin r, ‖mp (t i) (2 * i.val - r)‖ = md (t i) ^ (2 * (i.val : ℝ) - r) := fun i => by
    rw [mp_norm _ (md_pos (ht i))]; simp
  beta_reduce
  rw [GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation.up_rfl, sub_self, zero_div, sub_zero, norm_mul, norm_mul, norm_mul, norm_mul, norm_prod, mp_norm _ hdp, hd,
    ← Real.finsetProd_rpow _ _ (fun i _ => (md_pos (ht i)).le), Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => e2 i]
  ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem caseEq (hch : ModulusCharacterKernelRules) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν)
    (W W' : GL (Fin r) 𝕜 → ℂ) (Φ : (Fin r → 𝕜) → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (hW' : IsWhittakerTypeWithGauges (-1) W') (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → INi μ ν fun x => archZetaIntegrand le_rfl W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x) := by
  obtain ⟨hWc, -, r₀, B₀, M₀, hWg⟩ := hW
  obtain ⟨hWc', -, r₁, B₁, M₁, hWg'⟩ := hW'
  have g0 := hWg 1 1 le_rfl bn1
  have g1 := hWg' 1 1 le_rfl bn1
  simp only [mul_one] at g0 g1
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hΦ
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hR' : ∀ y, Φ y ≠ 0 → ‖y‖ ≤ R := fun y hy => by simpa using hR (subset_tsupport _ hy)
  have := hν.1
  refine ⟨r + (r₀ + r₁ : ℕ), fun s hσ => ?_⟩
  obtain ⟨N₀, hN⟩ := GeneralLinearForms.Proofs₂.TorusMajorantIntegrability.main hch 𝕜 μ hμ r (s.re + r + 1)
  obtain ⟨K, hK⟩ := xb W W' r₀ r₁ _ _ g0 g1 Φ C R hC hR' N₀
  have hI := hN (fun i => s.re + 2 * (i.val : ℝ) - r - (r₀ + r₁ : ℕ) + 1) (fun i => by
    have h1 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have h2 : (i.val : ℝ) ≤ r := by exact_mod_cast i.2.le
    have h3 : (0 : ℝ) ≤ (r₀ + r₁ : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith)
  refine dom hch μ ν hν _ (measurable_archZetaIntegrand_mul_last_row (hch 𝕜).2.2.1 le_rfl W W' Φ hWc hWc' hΦ s) _ ((hI.comp_snd ν).const_mul K) fun p hp ht => ?_
  rw [nrm W W' Φ s p.1 hp p.2 ht]
  have hk := hK (fun i => Units.mk0 _ (ht i)) p.1 hp
  simp only [Units.val_mk0] at hk
  refine (mul_le_mul_of_nonneg_right hk (Finset.prod_nonneg fun i _ => by have := md_pos (ht i); positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := md_pos (ht i)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hm.le]
  calc _ = (md (p.2 i) ^ (-((r₀ + r₁ : ℕ) : ℝ)) * md (p.2 i) ^ s.re * md (p.2 i) ^ (2 * (i.val : ℝ) - r)) * ((1 + ‖p.2 i‖) ^ N₀)⁻¹ := by ring
    _ = _ := by rw [← Real.rpow_add hm, ← Real.rpow_add hm]; congr 2; ring

theorem main : ArchimedeanRankinSelberg.ZetaMajorantFarRight → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → LocalIntegralConvergenceFarRight := by
  intro hmj hch 𝕜 _ _ _ μ hμ m n h ν hν W W' Φ hW hW' hΦ hor
  rcases h.lt_or_eq with hlt | rfl
  · have : ∃ C, ∀ y, ‖Φ y‖ ≤ C := by
      rcases hor with ⟨-, hC⟩ | hs
      · exact hC
      · exact hs.exists_bound_of_continuous hΦ
    obtain ⟨C, hC⟩ := this
    exact caseLt hmj hch μ hμ hlt ν hν W W' Φ hW hW' hΦ C hC
  · rcases hor with ⟨hlt, -⟩ | hs
    · exact absurd hlt (lt_irrefl _)
    · exact caseEq hch μ hμ ν hν W W' Φ hW hW' hΦ hs

end GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
