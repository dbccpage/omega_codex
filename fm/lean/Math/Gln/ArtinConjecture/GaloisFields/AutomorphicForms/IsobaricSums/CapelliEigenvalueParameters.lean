import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Measurability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.NearlyEquivalentFormsConductor
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliEigenvalueMeasurable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SatakeRangeMeasurable
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem inf_twAbs₂ {m : ℕ} (w : AutomorphicRepresentationsGL.Cusp k (Fin m)) (z : ℂ) (τ : k →+* ℂ) :
    (w.twAbs z).inf τ = (w.inf τ).map (· + z) := by
  have W := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, ((W k m w).1 τ).2.2.2.2.1 z]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun b _ => by ring

def G {m : ℕ} (p : Fin m → CuspidalTwistClassIndex k) (τ : k →+* ℂ) (u : ℂ) (t : Fin m → ℝ) : ℂ :=
  ∏ i, (((p i).c.inf τ).map fun z => u - (z + -((t i : ℂ) * Complex.I))).prod

theorem G_cont {m : ℕ} (p : Fin m → CuspidalTwistClassIndex k) (τ : k →+* ℂ) (u : ℂ) : Continuous (G p τ u) := by
  unfold G
  refine continuous_finsetProd _ fun i _ => continuous_multiset_prod _ fun z _ => ?_
  exact continuous_const.sub (continuous_const.add
    (((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const).neg))

theorem exists_spherical_form_twist_infChar (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (p : CuspidalTwistClassIndex k) (t : ℝ) : ∃ f : RamanujanSelberg.Form k, f.n = p.n ∧ ArtinGalois.Aut.Sph f.φ ∧
    (∀ v, (p.c.loc v).Sph → A f v (tw p v t)) ∧
    ∀ τ, ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = (p.c.inf τ).map (· + -((t : ℂ) * Complex.I)) := by
  obtain ⟨⟨⟨n, hn⟩, ⟨π0, htr⟩⟩, hae0⟩ := p
  let π := π0.twAbs (-((t : ℂ) * Complex.I))
  have hU : π.Unitary := by
    have := unitary_tw π0 (ArtinGaloisProofs.sm2_count.unitary_of k n one_pos htr) (-t)
    simpa [neg_mul] using this
  have hae : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, (π.loc u).Sph :=
    hae0.mono fun u h => ArtinGaloisProofs.sm2_count.sph_tw π0 _ u h
  have hsat : ∀ v, (π0.loc v).Sph → RamanujanSelberg.satR π v =
      (RamanujanSelberg.satR π0 v).map fun z : ℂ => z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := fun v h => by
    rw [ArtinGaloisProofs.sm2_count.satake_eq_map_satake_twistAbs π0 (-((t : ℂ) * Complex.I)) v h, tw_cancel]
  obtain ⟨g, hgn, hg, hi⟩ := RamanujanSelberg.up k ⟨⟨n, π⟩, hn, hU⟩
  obtain ⟨n0, pos0, φ0, c0⟩ := g
  dsimp only at hgn hg hi
  subst hgn
  let f : RamanujanSelberg.Form k := ⟨n0, pos0, φ0, c0⟩
  have hf : ArtinGalois.Aut.Sph f.φ := hae.mono fun u h => ⟨_, hg u h⟩
  obtain ⟨π', hU', hL'⟩ := ArtinGaloisProofs.b1_b91.link f
  have e : ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hae] with u hu
    exact (hL' u _ (hg u hu)).2
  refine ⟨f, rfl, hf, fun v hv => ?_, fun τ => ?_⟩
  · obtain ⟨-, hsph, hs⟩ := RamanujanSelberg.strongMultiplicityOneSatake_holds k n0 π' π pos0 e v
    have hv' : (π.loc v).Sph := ArtinGaloisProofs.sm2_count.sph_tw π0 _ v hv
    refine (a_iff hf hU' hL' v _).2 ⟨hsph.2 hv', ?_⟩
    rw [hs, hsat v hv]
    rfl
  · obtain ⟨l, hl₁, hl₂⟩ := (hT.conductorInfCharCompat₂ k f hf).2.1 τ
    have h1 : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ (π.inf τ) :=
      ⟨φ0, Submodule.subset_span ⟨hf, c0, Eventually.of_forall fun _ _ h => h⟩, c0.ne, hi τ⟩
    have hex : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l := ⟨_, h1⟩
    rw [ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter, dif_pos hex, hl₂ _ hex.choose_spec, ← hl₂ _ h1]
    exact inf_twAbs₂ π0 _ τ

end ArtinGaloisProofs.CapelliEigenvalueMeasurable
