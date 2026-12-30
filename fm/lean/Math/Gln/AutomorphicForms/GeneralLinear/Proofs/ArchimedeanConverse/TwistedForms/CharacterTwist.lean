import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TwistedForms.TwistedFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.TwistedSatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates GeneralLinearForms.Proofs₂.WhittakerSeriesGluing GeneralLinearForms.Proofs₂.CuspFormsOnGL1

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → TwistsAndConjugates.UniformiserAndDetCompatibility → NumberFieldPlaces.St_q1 → GodementJacquet.RealPlaceAdelicEmbedding → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → OddCharacterTwistStability := by
  intro hbas hcmp hp hq1 glR hP k _ _ _ _ A n T S η κ a β Φ hA hO hTS hAG
  obtain ⟨hPar, hInf, hodd⟩ := hO
  obtain ⟨hAA, hGG⟩ := hAG
  have := (hq1 k).2.1
  obtain ⟨u0, hu0⟩ := Infinite.exists_notMem_finset T
  obtain ⟨n1, pos, φ, cusp⟩ := η
  have hn : 1 = n1 := (hPar u0 hu0).1
  subst hn
  obtain ⟨χ, hc, hχ⟩ := chi_ex cusp
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra h; push Not at h; exact cusp.ne (funext h)
  let ξ : G k n →* ℂ := χ.comp GeneralLinearGroup.det
  let s : G k n → ℂ := fun g => φ (GeneralLinearForms.Proofs₂.TwistsOfForms.dt g)
  have hdd : ∀ y : G k n, GeneralLinearGroup.det (GeneralLinearForms.Proofs₂.TwistsOfForms.dt y) = GeneralLinearGroup.det y := fun y => by
    rw [GeneralLinearForms.Proofs₂.TwistsOfForms.dt_eq_dia_one_det, det_scalar_eq_self_GL1]
  have hs : ∀ g y, s (g * y) = ξ y * s g := fun g y => by
    show φ (GeneralLinearForms.Proofs₂.TwistsOfForms.dt (g * y)) = _
    rw [map_mul, hχ, hdd]; rfl
  have s1e : s 1 = φ 1 := by show φ (GeneralLinearForms.Proofs₂.TwistsOfForms.dt 1) = _; rw [map_one]
  have hs1 : s 1 ≠ 0 := fun h0 => hg₀ (by
    have := hχ g₀ 1
    rw [one_mul, ← s1e, h0, mul_zero] at this
    exact this)
  have hs0 : ∀ g, s g = ξ g * s 1 := fun g => by have := hs 1 g; rwa [one_mul] at this
  have hsl : ∀ h g, s (h * g) = ξ h * s g := fun h g => by rw [hs0 (h * g), hs0 g, map_mul]; ring
  have hsc : Continuous s := cusp.cont.comp GeneralLinearForms.Proofs₂.TwistsOfForms.continuous_dt₂
  have hK : ∀ v ∉ S, ∀ h ∈ KO v n, ξ (finitePlaceEmbedding v h) = 1 := fun v hv h hh => by
    have h1 := (hPar v fun e => hv (hTS e)).2.1 _ ((hp k n v).2.2.2.1 h hh) 1
    rw [← GeneralLinearForms.Proofs₂.TwistsOfForms.dt_jFin_eq_jFin_dia_det hp, one_mul] at h1
    have h2 := hs0 (finitePlaceEmbedding v h)
    rw [show s (finitePlaceEmbedding v h) = φ 1 from h1, ← s1e] at h2
    exact (mul_right_cancel₀ hs1 (by rw [← h2, one_mul])).symm
  have hκ : ∀ u ∉ T, κ u ≠ 0 := fun u hu h0 => by
    obtain ⟨ϖ, hϖ⟩ := (hp k 1 u).1
    have h1 := character_at_of_satake (hbas k) (hcmp k 1) hχ hg₀ (hPar u hu) ϖ 1 hϖ
    have h2 := hc.abs (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ) : G k 1))
    rw [h1, h0] at h2
    simp at h2
  refine ⟨fun g => Φ g * s g, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun τ => ?_⟩
  · obtain ⟨r, hcΦ, C, hC⟩ := hAA.mg
    obtain ⟨C', hC'⟩ := cusp.bdd
    refine ⟨r, hcΦ.mul hsc, C * C', fun g => ?_⟩
    rw [norm_mul]
    calc ‖Φ g‖ * ‖s g‖ ≤ C * hh g ^ r * C' := mul_le_mul (hC g) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
      _ = C * C' * hh g ^ r := by ring
  · intro γ g hγ
    show Φ (rat γ * g) * s (rat γ * g) = _
    rw [hAA.inv γ g hγ]
    congr 1
    show φ (GeneralLinearForms.Proofs₂.TwistsOfForms.dt (rat γ * g)) = φ (GeneralLinearForms.Proofs₂.TwistsOfForms.dt g)
    rw [map_mul, show GeneralLinearForms.Proofs₂.TwistsOfForms.dt (rat γ : G k n) = GeneralLinearGroup.map (algebraMap k (Ad k)) (GeneralLinearForms.Proofs₂.TwistsOfForms.dt γ) from GeneralLinearForms.Proofs₂.TwistsOfForms.detGLOne_map _ γ, cusp.inv]
  · intro z
    obtain ⟨w, hw⟩ := hAA.cen z
    exact ⟨w * ξ (blockScalarDiagonal n z), fun g => by show Φ _ * s _ = _; rw [hw, hsl]; ring⟩
  · obtain ⟨M₁, hM₁, h1⟩ := hAA.lev
    obtain ⟨M₂, hM₂, h2⟩ := lev_s (hbas k) (hcmp k n) S hs hsc hs1 hK
    refine ⟨M₁ * M₂, modulus_mul₄ hM₁ hM₂, fun y g hy => ?_⟩
    have n1 : Near Set.univ 0 M₁ y := near_mono hy fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM₂.2.1 v)
    have n2 : Near Set.univ 0 M₂ y := near_mono hy fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM₁.2.1 v)
    show Φ (g * y) * s (g * y) = _
    rw [h1 y g n1, h2 y g n2]
  · intro u hu
    have huT : u ∉ T := fun e => hu (hTS e)
    refine ⟨GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hp u (hAA.sat u hu).1 (hPar u huT), fun h0 => ?_⟩
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h0
    rcases mul_eq_zero.1 e with e | e
    · exact (hAA.sat u hu).2 (e ▸ hz)
    · exact hκ u huT e
  · unfold co
    rw [co_s 1 Φ s fun p x g => by
      rw [hsl]
      have : ξ (RankinSelbergDefinitions.col p x) = 1 := by
        show χ (GeneralLinearGroup.det (RankinSelbergDefinitions.col p x : G k n)) = 1
        unfold RankinSelbergDefinitions.col
        rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, map_one]
      rw [this, one_mul]]
    exact mul_ne_zero hAA.one hs1
  · exact gg_character_product hP GeneralLinearForms.Proofs₂.SelfDualVolume.sd_vol hcmp A τ (β τ) Φ s (hGG τ) fun g x => by
      rw [hs]; congr 1
      exact chi_inf hcmp glR A hA hχ hg₀ hInf hodd τ x

end GeneralLinearForms.Proofs₂.CharacterTwist₂
