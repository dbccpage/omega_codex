import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_cen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ}

structure Good (φ : RamanujanSelberg.G F n → ℂ) (g0 : RamanujanSelberg.G F n) (ψ : RamanujanSelberg.G F n → ℂ) : Prop where
  cont : Continuous ψ
  inv : ∀ γ g, ψ (Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ * g) = ψ g
  cen : ∀ z g, ψ (RamanujanSelberg.blockScalarDiagonal n z * g) = cc φ g0 z * ψ g
  bdd : ∃ C, ∀ g, ‖ψ g‖ ≤ C
  cusp : ∀ i, 0 < i → i < n → ∀ (μ : Measure (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F)) [μ.IsAddHaarMeasure] D,
    IsAddFundamentalDomain (RamanujanSelberg.UnipotentRadicalParametrization.PS F n i) D μ → ∀ g, ∫ x in D, ψ (RamanujanSelberg.uni x * g) ∂μ = 0
  sat : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a

theorem good_of_mem (h : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0)
    {ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) : Good φ g0 ψ := by
  unfold ArtinGalois.Aut.SatakeSpan at hψ
  induction hψ using Submodule.span_induction with
  | mem χ hχ =>
    obtain ⟨-, hc, hev⟩ := hχ
    obtain ⟨g1, h1⟩ := Function.ne_iff.1 hc.ne
    refine ⟨hc.cont, hc.inv, fun z g => ?_, hc.bdd, hc.cusp, hev⟩
    rw [cc_eq h hc h0 h1 ((hs.and hev).mono fun u hu => hu.1.elim fun a ha => ⟨a, ha, hu.2 a ha⟩) z]
    exact cc_spec hc h1 z g
  | zero =>
    exact ⟨continuous_const, fun _ _ => rfl, fun _ _ => (mul_zero _).symm, ⟨0, fun _ => by simp⟩,
      fun i _ _ μ _ D _ g => by simp, Eventually.of_forall fun u a ha => sat_zero ha.1⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx.bdd
    obtain ⟨C', hC'⟩ := hy.bdd
    refine ⟨hx.cont.add hy.cont, fun γ g => congrArg₂ (· + ·) (hx.inv γ g) (hy.inv γ g),
      fun z g => (congrArg₂ (· + ·) (hx.cen z g) (hy.cen z g)).trans (mul_add _ _ _).symm,
      ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩, fun i a b μ _ D hD g => ?_,
      (hx.sat.and hy.sat).mono fun u hu a ha => sat_add (hu.1 a ha) (hu.2 a ha)⟩
    simp only [Pi.add_apply]
    rw [integral_add (blk_integrable hx.cont hx.bdd hD g) (blk_integrable hy.cont hy.bdd hD g),
      hx.cusp i a b μ D hD g, hy.cusp i a b μ D hD g, add_zero]
  | smul c x _ hx =>
    obtain ⟨C, hC⟩ := hx.bdd
    refine ⟨hx.cont.const_smul c, fun γ g => congrArg (c • ·) (hx.inv γ g), fun z g => ?_,
      ⟨‖c‖ * C, fun g => ?_⟩, fun i a b μ _ D hD g => ?_,
      hx.sat.mono fun u hu a ha => sat_smul c (hu a ha)⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx.cen z g]
      ring
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)
    · simp only [Pi.smul_apply]
      rw [integral_smul, hx.cusp i a b μ D hD g, smul_zero]

theorem cen_main (h : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ)
    (hne : ψ ≠ 0) : (RamanujanSelberg.IsCuspForm ψ ∧ ArtinGalois.Aut.Sph ψ) ∧ ArtinGalois.Aut.SatakeSpan ψ = ArtinGalois.Aut.SatakeSpan φ := by
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 h.ne
  have G := good_of_mem h hs h0 hψ
  have hc : RamanujanSelberg.IsCuspForm ψ :=
    ⟨G.cont, G.inv, fun z => ⟨_, G.cen z⟩, G.bdd, G.cusp, hne⟩
  have hs' : ArtinGalois.Aut.Sph ψ := (hs.and G.sat).mono fun u hu => hu.1.elim fun a ha => ⟨a, hu.2 a ha⟩
  refine ⟨⟨hc, hs'⟩, ?_⟩
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext χ
  simp only [Set.mem_ofPred_eq, hs, hs', true_and]
  refine and_congr_right fun _ => ⟨fun hev => ?_, fun hev => ?_⟩
  · exact (hev.and G.sat).mono fun u hu a ha => hu.1 a (hu.2 a ha)
  · refine (hev.and (hs.and G.sat)).mono fun u hu b hb => ?_
    obtain ⟨a, ha⟩ := hu.2.1
    rw [sat_unique hne hb (hu.2.2 a ha)]
    exact hu.1 a ha

end ArtinGaloisProofs.F8B_cen

theorem ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds : ArtinGalois.Fam.NonzeroMembersCuspidalSameSpace := by
  unfold ArtinGalois.Fam.NonzeroMembersCuspidalSameSpace ArtinGalois.Fam.ForAllSphericalCuspForms
  intro K _ n φ _ hφ ψ hψ hne
  exact ArtinGaloisProofs.F8B_cen.cen_main hφ.1 hφ.2 hψ hne
