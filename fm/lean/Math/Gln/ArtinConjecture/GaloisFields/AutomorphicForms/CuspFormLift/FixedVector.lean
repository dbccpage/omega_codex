import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.SphericalVector
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorFixedVector
open DworkFamily.St

theorem fix_vec {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
    (hN : 0 < N) (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N))
    (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π) (t : ℝ) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (ψ : RamanujanSelberg.GK k N → ℂ)
    (hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g)) (hE : RamanujanSelberg.IsAdelicModelComparison e) (hψ : ψ ∈ (π.twAbs ((t : ℂ) * Complex.I)).fin)
    (hS : ArtinGalois.Aut.Sph (fun g => ψ (e g))) (v : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) N)
    (hσ : ArtinGalois.Aut.Loc v (fun g => ψ (e g)) σ) (l : ℕ)
    (hl : ∀ g : GL (Fin N) (v.adicCompletion k),
      (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ∀ x, F (x * RamanujanSelberg.finitePlaceEmbedding v g) = F x) :
    ∃ y : σ.V, y ≠ 0 ∧ ∀ g : (LocalCorrespondence.lf v).G N,
      (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → σ.π g y = y := by
  set z : ℂ := (t : ℂ) * Complex.I with hz
  set φ : RamanujanSelberg.G k N → ℂ := fun g => ψ (e g) with hφ
  let f : RamanujanSelberg.Form k := ⟨N, hN, φ, hC⟩
  obtain ⟨π'', -, hLk⟩ := RamanujanSelberg.down k f
  have hsph' : ∀ u ∉ Sg, ((π.twAbs z).loc u).Sph := fun u hu =>
    (RegularReciprocity.RegularAlgebraicPatching.twAbsL k N π u z hN (sph_off Sg F hN hA hF π hP u hu)).1
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π'' u = RamanujanSelberg.satR (π.twAbs z) u := by
    filter_upwards [hS, (Filter.eventually_cofinite.2 (by simp [Sg.finite_toSet]) :
      ∀ᶠ u in Filter.cofinite, u ∉ Sg)] with u hu hu'
    obtain ⟨a, ha⟩ := hu
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k N φ π'' u hLk).1 a ha).2,
      sat_eq (π.twAbs z) e hE ψ hψ hC.ne u (hsph' u hu') a ha]
  have e1 := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hN hS hσ.2 π'' hLk
  have e2 := (RamanujanSelberg.strongMultiplicityOneSatake_holds k N π'' (π.twAbs z) hN hsat v).1
  have e3 := (LocalHarmonicAnalysis.locAll.1 k N (π.twAbs z) v).2.2.1 _ ((LocalHarmonicAnalysis.locAll.1 k N π v).2.2.2.2.1 z)
  obtain ⟨E, hE'⟩ := RegularReciprocity.WeilDeligneComparison₂.repIso_trans (RegularReciprocity.WeilDeligneComparison₂.repIso_trans e1 e2) (RegularReciprocity.WeilDeligneComparison₂.repIso_symm e3)
  obtain ⟨y, hy0, hy⟩ := fin_vec Sg F hN hA hF π hP v
  have hyy : E (E.symm y) = y := E.apply_symm_apply y
  refine ⟨E.symm y, fun h => hy0 (by have h2 := congrArg E h; erw [hyy, map_zero] at h2; exact h2), fun g hg => ?_⟩
  have hlt : WithZero.exp (-(l + 1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hKO : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
    exact ArtinGaloisProofs.ConductorCarrier.mem_maximalCompact_of_sub_one_small v g fun i j => lt_of_le_of_lt (hg i j) hlt
  apply E.injective
  refine (hE' g (E.symm y)).trans ?_
  erw [hyy]
  show (((‖(g.val).det‖ : ℝ) : ℂ) ^ z) • (π.loc v).π g y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hKO, hy g (hl g hg)]
  simp

end ArtinGaloisProofs.ConductorFixedVector
