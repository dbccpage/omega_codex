import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.RealScalars
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Disintegration
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodSlabDisintegration
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Cd

theorem main {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (d : UnfoldingMeasureData g N) (ψ : RamanujanSelberg.G k N → ℂ)
    (hN : 0 < N) (hd : d.IsAdmissibleMeasureData) (hψ : ∀ y, ¬ Per g.c N fun x => ψ (x * y)) (y : RamanujanSelberg.G k N) (a b : ℝ) :
    ∫ h in d.DF ∩ {h | a ≤ ab h ∧ ab h ≤ b}, ψ (h * y) ∂d.μF = 0 := by
  obtain ⟨-, hfin, hnull, hlr, hFD, -⟩ := hd
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := N)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  haveI : T2Space (RamanujanSelberg.G k N) := (RamanujanSelberg.AdelicModelIsomorphism.e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N).toHomeomorph.symm.t2Space
  haveI : Countable (RationalGeneralLinear k N) := ArtinGaloisProofs.MeanTestUnfolding.countable_GQ
  haveI : Countable ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) := (Subgroup.inclusion_injective inf_le_left).countable
  let X := split g N hN
  have hset : {h : RamanujanSelberg.G k N | a ≤ ab h ∧ ab h ≤ b} = X.L ⁻¹' (Real.exp ⁻¹' Set.Icc a b) := by
    ext h
    show (a ≤ ab h ∧ ab h ≤ b) ↔ (a ≤ Real.exp (Real.log (ab h)) ∧ Real.exp (Real.log (ab h)) ≤ b)
    rw [Real.exp_log (ab_pos N h)]
  rw [hset]
  refine setIntegral_slab_eq_zero X d.μF (isClosed_fixedSubgroup_of_t2Space g N).measurableSet hnull hlr (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ?_ d.DF hFD _
    (Real.measurable_exp measurableSet_Icc) _ ?_
  · intro γ hγ
    refine ⟨hγ.2, ?_⟩
    show Real.log (ab γ) = 0
    have h := ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N γ hγ.1 1
    have h1 : ab (1 : RamanujanSelberg.G k N) = 1 := by
      rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, map_one, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_one₄]
    rw [mul_one, h1] at h
    rw [h, Real.log_one]
  · intro s ν E hνf hνs hνl hνFD
    have hset1 : {x | x ∈ X.H ∧ X.L x = 0} = H1 g.c N := by
      ext x
      refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
      · have h' := Real.exp_log (ab_pos N x)
        rw [show Real.log (ab x) = 0 from h, Real.exp_zero] at h'
        exact h'.symm
      · show Real.log (ab x) = 0
        rw [h, Real.log_one]
    by_contra hne
    rw [hset1] at hνs
    refine hψ (X.z s * y) ⟨ν, E, hνf, hνs, ?_, hνFD, ?_⟩
    · intro h hh
      rw [← hset1] at hh
      exact hνl h hh.1 hh.2
    · simpa only [mul_assoc] using hne

end ArtinGaloisProofs.PeriodSlabDisintegration

theorem ArtinGalois.AutomorphicHeckeAnalysis.PtR.periodSlabVanishing_holds : ArtinGalois.AutomorphicHeckeAnalysis.PtR.PeriodSlabVanishing := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PtR.PeriodSlabVanishing
  intro k _ _ g N d ψ hN hd _ hψ y a b _
  exact ArtinGaloisProofs.PeriodSlabDisintegration.main g N d ψ hN hd hψ y a b
