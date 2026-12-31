import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.TorusSumTerms
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open ArtinGaloisProofs.KirillovFormSum ArtinGaloisProofs.IwasawaIntegralRightInvariant ArtinGaloisProofs.UnramifiedPeriodSum

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.perSum_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.PerSum := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.PerSum
  intro F k _ _ _ _ _ G Q m t hU ht
  obtain ⟨e, he⟩ := shift hU t ht
  have hq := residueCard_base_ne_zero Q
  refine ⟨((Q.Dy.dk m Set.univ).toReal : ℂ) * (Q.y.q : ℂ) ^ kap e, ?_⟩
  intro α hα W hKW hWv
  have hT : ∀ a : Fin m → ℤ, (∏ i, (Q.y.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      LocalCorrespondence.ev (fun h : Q.y.G m => LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up h.val)))
        (diagonal fun i => ((Q.Dy.ϖ ^ a i : Q.y.Kˣ) : Q.y.K)) =
      (∏ i, (Q.y.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) * CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e) := fun a => by
    rw [ev_p Q W _ (det_diagonal_units_ne_zero fun i => Q.Dy.ϖ ^ a i), up_diag, d1_diag, ev_val, he W hKW, hWv]
    rfl
  have hsupp : Function.support (fun a : Fin m → ℤ => (∏ i, (Q.y.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      CasselmanShalikaValue Q.x.q α (ExtendByZeroExponent a - e)) ⊆ Set.range (torusIndexOfPartition e) := by
    intro a ha
    by_contra hn
    apply ha
    have : ¬ Antitone (ExtendByZeroExponent a - e) := fun h => hn (in_range e a h)
    simp [CasselmanShalikaValue, this]
  have hI : Q.x.q = Q.y.q ^ 2 := Q.inert
  rw [ArtinGalois.EllipticWhittakerLocal.QL.per, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.iwasawaIntegrationFormula_holds₂ _ _ _ _ (kInv_ev_d1_up Q hKW), tsum_congr hT,
    ← (torusIndexOfPartition_injective e).tsum_eq hsupp, hI, tsum_congr fun b => term2 Q.y.q hq α hα e b, tsum_mul_left]
  ring
