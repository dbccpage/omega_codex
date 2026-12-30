import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaValueSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z

def ThMeas : Prop := T1a → ThetaDecayAtZero → PullbackHasSum → Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ P, X.IsPol P →
  AEStronglyMeasurable (fun z : X.Z × X.Z =>
    thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1 (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out))
    ((X.μ.prod X.μ).restrict (X.slab D ×ˢ D))

def ThFin : Prop := T1a → ThetaDecayAtZero → PullbackHasSum → Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ P, X.IsPol P →
  ∀ t : ℝ, HasFiniteIntegral (fun z : X.Z × X.Z => (X.m z.2 / X.m z.1) ^ t *
    ‖thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1 (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out)‖)
    ((X.μ.prod X.μ).restrict (X.slab D ×ˢ D))

theorem thInt_of (hM : ThMeas) (hF : ThFin) : ThInt := by
  intro h1 h2 h3 h4 h5 K _ _ N X D η' η hD h' hη φ hφ P hPol s
  have hm : Measurable fun z : X.Z × X.Z => X.m z.2 / X.m z.1 :=
    ((meas_m X).comp measurable_snd).div ((meas_m X).comp measurable_fst)
  have hpos : ∀ᵐ z ∂(X.μ.prod X.μ).restrict (X.slab D ×ˢ D), 0 < X.m z.2 / X.m z.1 :=
    ae_restrict_of_forall_mem ((measurableSet_slab_of_isFD X hD).prod hD.1) fun z hz =>
      div_pos (m_pos X (hD.2.1 _ hz.2)) (lt_of_lt_of_le one_pos hz.1.2.1)
  refine ⟨((Complex.measurable_ofReal.comp hm).pow_const s).aestronglyMeasurable.mul
    (hM h1 h2 h3 h4 h5 K N X D η' η hD h' hη φ hφ P hPol), ?_⟩
  refine (hF h1 h2 h3 h4 h5 K N X D η' η hD h' hη φ hφ P hPol s.re).congr' ?_
  filter_upwards [hpos] with z hz
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hz, norm_norm, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hz.le _)]

theorem s1M_of_thMeas_of_thFin (hM : ThMeas) (hF : ThFin) : S1M := s1M_of_thInt (thInt_of hM hF)

end ArtinGaloisProofs.ThetaIntegralHolomorphy
