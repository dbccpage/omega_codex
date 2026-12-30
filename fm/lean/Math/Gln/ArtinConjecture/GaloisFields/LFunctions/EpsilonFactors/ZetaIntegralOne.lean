import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ZetaIntegralWhittakerOne
open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal

variable {y : LocalCorrespondence.LF}

theorem whittaker_glOne_eq_char_mul_apply_one (σ : LocalCorrespondence.Irr y 1) (ω : y.Kˣ →* ℂˣ)
    (hσ : ∀ g v, σ.π g v = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • v)
    {ψ : AddChar y.K Circle} {W : y.G 1 → ℂ} (hW : W ∈ σ.Wh ψ) (g : y.G 1) :
    W g = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) * W 1 := by
  obtain ⟨L, a, -, rfl⟩ := hW
  simp [hσ g, map_one]

theorem congr_norm {ϖ : y.Kˣ} (hϖ : ‖(ϖ : y.K)‖ < 1) {f : ℕ} (hf : 1 ≤ f) {z : y.K}
    (hz : ArtinGalois.EllipticPrimeRank.Congr y ϖ f z) : ‖z‖ = 1 := by
  have h1 : ‖z - 1‖ < 1 := by
    refine lt_of_le_of_lt hz ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hϖ (by omega)
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := (1 : y.K))
    (by rw [norm_one]; exact h1.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h1.le] at h2
  exact h2

end ArtinGaloisProofs.ZetaIntegralWhittakerOne

open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ZetaIntegralWhittakerOne in
theorem ArtinGalois.EllipticWhittakerLocal.e6ZetaOne_holds : ArtinGalois.EllipticWhittakerLocal.E6ZetaOne := by
  unfold ArtinGalois.EllipticWhittakerLocal.E6ZetaOne ArtinGalois.EllipticWhittakerLocal.ZetaOneSt
  intro y D σ τ ω ϖ f hϖ hf hσ hτ hω
  have := D.haarK 1
  have : BorelSpace (RamanujanSelberg.KO y.v 1) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO y.v 1) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ 1)
  have hp : ‖(ϖ : y.K)‖ < 1 := by
    have h : ‖(ϖ : y.K)‖ = ‖(D.ϖ : y.K)‖ := by
      rw [ArtinGaloisProofs.GodementJacquetCases.norm_pi D]
      simpa using SymplecticTransfer.norm_of_val y.v hϖ
    rw [h]; exact ArtinGaloisProofs.GodementJacquetCases.pi_lt D
  set S : Set (RamanujanSelberg.KO y.v 1) := {k | ArtinGalois.EllipticPrimeRank.Congr y ϖ f (k.1.val 0 0)} with hS
  have hc : Continuous fun k : RamanujanSelberg.KO y.v 1 => k.1.val 0 0 :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0
  have ho : IsOpen S := by
    have e : S = (fun k : RamanujanSelberg.KO y.v 1 => k.1.val 0 0) ⁻¹' Metric.closedBall 1 ‖(ϖ : y.K) ^ f‖ := by
      ext k; simp [hS, ArtinGalois.EllipticPrimeRank.Congr, dist_eq_norm]
    rw [e]
    exact (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (pow_ne_zero _ ϖ.ne_zero))).preimage hc
  have h1 : (1 : RamanujanSelberg.KO y.v 1) ∈ S := by simp [hS, ArtinGalois.EllipticPrimeRank.Congr]
  have hpos : 0 < (D.dk 1).real S :=
    ENNReal.toReal_pos (ho.measure_pos (D.dk 1) ⟨1, h1⟩).ne' (measure_ne_top _ _)
  refine ⟨((D.dk 1).real S : ℂ), by exact_mod_cast hpos.ne', ?_⟩
  intro W hW W' hW' s
  have hW1 := whittaker_glOne_eq_char_mul_apply_one σ ω hσ hW
  have hW'1 := whittaker_glOne_eq_char_mul_apply_one τ 1 (fun g v => by simp [hτ]) hW'
  have dg0 : ArtinGaloisProofs.GodementJacquetCases.dg1 D 0 = 1 := by
    apply Units.ext
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [ArtinGaloisProofs.GodementJacquetCases.dg1, RamanujanSelberg.blockScalarDiagonal]
  have key : ∀ (a : Fin 1 → ℤ) (k : RamanujanSelberg.KO y.v 1),
      ev (fun g : y.G 1 => W g * W' g * ballOne ϖ f (g.val (Fin.last 0)) * (‖g.val.det‖ : ℂ) ^ s)
        (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) =
      if a = 0 then S.indicator (fun _ => W 1 * W' 1) k else 0 := by
    intro a k
    set g := ArtinGaloisProofs.GodementJacquetCases.dg1 D (a 0) * k.1 with hg
    have e : diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val = g.val := by
      rw [hg, Units.val_mul]
      congr 1
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [ArtinGaloisProofs.GodementJacquetCases.dg1, RamanujanSelberg.blockScalarDiagonal]
    rw [e, ArtinGaloisProofs.GodementJacquetCases.ev_val]
    have hd : g.val 0 0 = g.val.det := (Matrix.det_fin_one _).symm
    by_cases hz : ArtinGalois.EllipticPrimeRank.Congr y ϖ f (g.val 0 0)
    · have hn : ‖g.val.det‖ = 1 := by rw [← hd]; exact congr_norm hp hf hz
      have ha : a = 0 := by
        have h3 := hn
        rw [hg, Units.val_mul, Matrix.det_mul, norm_mul, ArtinGaloisProofs.GodementJacquetCases.mem_integralGL_one_iff.1 k.2, mul_one,
          ArtinGaloisProofs.GodementJacquetCases.det_dg1_eq_zpow, norm_zpow] at h3
        funext i
        rw [Subsingleton.elim i 0]
        exact zpow_right_injective₀ (ArtinGaloisProofs.GodementJacquetCases.pi_pos D) (ArtinGaloisProofs.GodementJacquetCases.pi_lt D).ne (h3.trans (zpow_zero _).symm)
      have hk : g = k.1 := by
        subst ha
        rw [hg]
        simp [dg0]
      have hkS : k ∈ S := by rw [hk] at hz; exact hz
      have hw : ω (Matrix.GeneralLinearGroup.det g) = 1 := by
        apply hω
        have : ((Matrix.GeneralLinearGroup.det g : y.Kˣ) : y.K) = g.val 0 0 := by rw [hd]; rfl
        rw [this]; exact hz
      rw [if_pos ha, Set.indicator_of_mem hkS, hW1 g, hW'1 g, hw]
      simp [congr_norm hp hf hz, ballOne, hz]
    · have hb : ballOne ϖ f (g.val (Fin.last 0)) = 0 := if_neg hz
      rw [hb, mul_zero, zero_mul]
      split_ifs with ha
      · have hk : g = k.1 := by
          subst ha
          rw [hg]
          simp [dg0]
        have hkS : k ∉ S := by rw [hk] at hz; exact hz
        rw [Set.indicator_of_notMem hkS]
      · rfl
  simp only [LocalCorrespondence.RankinSelbergIntegralEqualRank, LocalCorrespondence.iwasawaIntegral₂, key]
  rw [tsum_eq_single 0 (fun a ha => by simp [ha])]
  simp [integral_indicator_const _ ho.measurableSet, mul_assoc]
