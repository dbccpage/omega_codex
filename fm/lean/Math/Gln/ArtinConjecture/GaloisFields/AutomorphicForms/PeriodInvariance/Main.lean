import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.TranslationInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.CentralInvariance
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.xPerH_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodInvariantOfFixedGroupIso := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodInvariantOfFixedGroupIso ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodLeftTranslationInvariant ArtinGalois.SliceCentralCharacter.ForallGlobalChoices
  intro hFix hCen hIn hSubgroupTreeOfCharts hSysCen hConj k _ _ k' L K _ _ hS T gc bf g n O hn1 κ Tw hN S hSY d hd i τ φ hsp hge
    h hh y
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.globalPeriod
  have hN0 : 0 < 2 * n + 1 := Nat.succ_pos _
  obtain ⟨-, -, -, hmp, hFD, -⟩ := hd
  obtain ⟨z, hz, hab⟩ := ArtinGaloisProofs.PeriodTestFunction.exists_z (N := 2 * n + 1) hConj g hN0 (ArtinGalois.SliceCentralCharacter.ab h)⁻¹
    (inv_pos.2 (ArtinGaloisProofs.PeriodTestFunction.ab_pos h))
  have hZGF := ArtinGaloisProofs.PeriodTestFunction.dia_mem_GF_of_fixed (N := 2 * n + 1) g z hz
  have c1 : Countable (GL (Fin (2 * n + 1)) k) := Function.Injective.countable
    (f := fun g : GL (Fin (2 * n + 1)) k => (fun i j => g.val i j : Fin (2 * n + 1) → Fin (2 * n + 1) → k))
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  have c2 : Countable (ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k (2 * n + 1)) :=
    (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
  have : Countable ↥(ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k (2 * n + 1) ⊓ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1)) :=
    Function.Injective.countable (Subgroup.inclusion_injective (inf_le_left (a := ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k (2 * n + 1))
      (b := ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1))))
  have key := ArtinGaloisProofs.PeriodTestFunction.slide d.μF (ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k (2 * n + 1) ⊓ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1)) d.DF ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂
    hFD (fun γ hγ => ⟨measurable_const_mul γ, (hmp γ hγ.2).1⟩) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) h
    ⟨measurable_const_mul _, (hmp _ hZGF).1⟩ ⟨measurable_mul_const h, (hmp h hh).2⟩
    (fun γ _ => ArtinGaloisProofs.MeanTestUnfolding.adelicScalar_comm_centre z γ)
    (fun γ hγ x => by
      show (1 ≤ ArtinGalois.SliceCentralCharacter.ab (γ * x) ∧ ArtinGalois.SliceCentralCharacter.ab (γ * x) ≤ 2) ↔ (1 ≤ ArtinGalois.SliceCentralCharacter.ab x ∧ ArtinGalois.SliceCentralCharacter.ab x ≤ 2)
      rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k _ γ hγ.1 x])
    (fun x => by
      show (1 ≤ ArtinGalois.SliceCentralCharacter.ab _ ∧ ArtinGalois.SliceCentralCharacter.ab _ ≤ 2) ↔ (1 ≤ ArtinGalois.SliceCentralCharacter.ab x ∧ ArtinGalois.SliceCentralCharacter.ab x ≤ 2)
      have e : ArtinGalois.SliceCentralCharacter.ab ((RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) * x * h) = ArtinGalois.SliceCentralCharacter.ab x := by
        rw [ArtinGaloisProofs.PeriodTestFunction.ab_mul, ArtinGaloisProofs.PeriodTestFunction.ab_mul, hab, mul_comm _ (ArtinGalois.SliceCentralCharacter.ab x), mul_assoc,
          inv_mul_cancel₀ (ArtinGaloisProofs.PeriodTestFunction.ab_pos h).ne', mul_one]
      rw [e])
    (fun x => φ (x * y))
    (fun γ hγ x => by
      show φ (γ * x * y) = φ (x * y)
      rw [mul_assoc]
      exact ArtinGaloisProofs.PeriodTestFunction.phi_inv τ φ hsp γ hγ.1 _)
  refine Eq.trans ?_ key
  refine congrArg (fun f : RamanujanSelberg.G k (2 * n + 1) → ℂ => ∫ x in d.DF ∩ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂, f x ∂d.μF) (funext fun x => ?_)
  show φ (x * (h * y)) = φ ((RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) * x * h * y)
  rw [show (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) * x * h * y =
    (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) * (x * (h * y)) by simp only [mul_assoc]]
  exact (ArtinGaloisProofs.PeriodTestFunction.phi_cen hCen g τ φ hsp z hz _).symm
