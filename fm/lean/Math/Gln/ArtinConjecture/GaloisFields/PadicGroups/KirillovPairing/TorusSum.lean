import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.CasselmanShalikaValue
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
open ArtinGaloisProofs.KirillovFormSum ArtinGaloisProofs.IwasawaIntegralRightInvariant

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.kirillovNormPartitionSum_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.KirillovNormPartitionSum := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.KirillovNormPartitionSum
  intro F k _ _ _ _ _ G Q m t hK hq ht
  obtain ⟨e, he⟩ := shift Q.Dx.unif t ht
  have hq0 : (0 : ℝ) < Q.x.q := by
    have : (1 : ℝ) < Q.x.q := by exact_mod_cast hq
    linarith
  refine ⟨(Q.Dx.dk m Set.univ).toReal * (Q.x.q : ℝ) ^ kap e,
    mul_pos (vol_pos Q.Dx hK hq m) (zpow_pos hq0 _), ?_⟩
  intro α hα _ W hKW hWv
  have hT : ∀ a : Fin m → ℤ, (∏ i, (Q.x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      LocalCorrespondence.ev (fun h : Q.x.G m => LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) * conj (LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val)))
        (diagonal fun i => ((Q.Dx.ϖ ^ a i : Q.x.Kˣ) : Q.x.K)) =
      (∏ i, (Q.x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
        (CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e) * conj (CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e))) := fun a => by
    rw [ev_f _ _ (det_diagonal_units_ne_zero fun i => Q.Dx.ϖ ^ a i), d1_diag, ev_val, he W hKW, hWv]
    rfl
  have hsupp : Function.support (fun a : Fin m → ℤ => (∏ i, (Q.x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      (CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e) * conj (CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e)))) ⊆ Set.range (torusIndexOfPartition e) := by
    intro a ha
    by_contra hn
    apply ha
    have : ¬ Antitone (ExtendByZeroExponent a - e) := fun h => hn (in_range e a h)
    simp [CasselmanShalikaValue, this]
  rw [ArtinGalois.EllipticWhittakerLocal.QL.kirillovProduct₂, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.iwasawaIntegrationFormula_holds₂ _ _ _ _ (rightInvariant_whittaker_mul_conj hKW), tsum_congr hT,
    ← (torusIndexOfPartition_injective e).tsum_eq hsupp, tsum_congr fun b => term Q.x.q hq α hα e b, tsum_mul_left,
    ← Complex.ofReal_tsum]
  push_cast
  ring
