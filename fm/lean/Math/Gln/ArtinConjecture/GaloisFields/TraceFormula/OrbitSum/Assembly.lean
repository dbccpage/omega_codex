import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.OrbitsWithCentralCharacter
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
variable {k : Fld} [NumberField k] [IsCMField k]

lemma orbitRank_unique {N r r' : ℕ} {M : Matrix (Fin N) (Fin N) k} (h : InR r M) (h' : InR r' M) : r' = r := by
  obtain ⟨h1, -, hn, hz⟩ := h
  obtain ⟨h1', -, hn', hz'⟩ := h'
  rcases lt_trichotomy r r' with hl | he | hl
  · exact absurd (hz r' hl h1') hn'
  · exact he.symm
  · exact absurd (hz' r hl h1) hn

lemma part_sum (g : GlobalChoices k) (n : ℕ) (f : g.RationalSymmetricSpaceModCenter (2 * n + 1) → ℂ) (s : g.RationalSymmetricSpaceModCenter (2 * n + 1)) :
    f s = (part0 g _).indicator f s + ∑ r ∈ Finset.Icc 1 n, (rankOrbitPart g _ r).indicator f s +
      (partBad g _ n).indicator f s := by
  by_cases h0 : InOne (representativeRationalMatrix g s)
  · have hb : s ∉ partBad g _ n := fun h => h.1 h0
    have hr : ∀ r, s ∉ rankOrbitPart g _ r := fun r h => h.1 h0
    rw [Set.indicator_of_mem (show s ∈ part0 g _ from h0), Set.indicator_of_notMem hb,
      Finset.sum_eq_zero fun r _ => Set.indicator_of_notMem (hr r) f]
    ring
  · have h0' : s ∉ part0 g _ := h0
    by_cases hr : ∃ r ∈ Finset.Icc 1 n, InR r (representativeRationalMatrix g s)
    · obtain ⟨r, hr, hR⟩ := hr
      have hb : s ∉ partBad g _ n := fun h => h.2 r hr hR
      rw [Finset.sum_eq_single r, Set.indicator_of_mem (show s ∈ rankOrbitPart g _ r from ⟨h0, hR⟩),
        Set.indicator_of_notMem hb, Set.indicator_of_notMem h0']
      · ring
      · intro r' _ hne
        apply Set.indicator_of_notMem
        rintro ⟨_, hR'⟩
        exact hne (orbitRank_unique hR hR')
      · intro h; exact absurd hr h
    · push Not at hr
      have hb : s ∈ partBad g _ n := ⟨h0, hr⟩
      rw [Set.indicator_of_mem hb, Set.indicator_of_notMem h0',
        Finset.sum_eq_zero fun r hr' => Set.indicator_of_notMem (fun h => hr r hr' h.2) f]
      ring

lemma tsum_split (g : GlobalChoices k) (n : ℕ) (f : g.RationalSymmetricSpaceModCenter (2 * n + 1) → ℂ) (hf : Summable fun s => ‖f s‖) :
    ∑' s, f s = (∑' s : part0 g (2 * n + 1), f s) + ∑ r ∈ Finset.Icc 1 n, (∑' s : rankOrbitPart g (2 * n + 1) r, f s) +
      ∑' s : partBad g (2 * n + 1) n, f s := by
  have hs : Summable f := hf.of_norm
  have hi : ∀ A : Set (g.RationalSymmetricSpaceModCenter (2 * n + 1)), Summable (A.indicator f) := fun A => hs.indicator A
  simp only [tsum_subtype]
  rw [tsum_congr (part_sum g n f), Summable.tsum_add ((hi _).add (summable_sum fun r _ => hi _)) (hi _),
    Summable.tsum_add (hi _) (summable_sum fun r _ => hi _), Summable.tsum_finsetSum fun r _ => hi _]

lemma chi_norm {N : ℕ} (Z : Fix k N) (u : RamanujanSelberg.G k N) : ‖(Z.χ u)⁻¹‖ = 1 := by
  simp [Fix.χ, Circle.norm_coe]

lemma nullMeasurableSet_unipotentDomain (g : GlobalChoices k) (N : ℕ) : NullMeasurableSet (g.Z N).DU (g.Z N).μU := (g.Z N).fdU.nullMeasurableSet

lemma part_int (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) (A : Set (g.RationalSymmetricSpaceModCenter N)) :
    Integrable (fun u : AdelicUpperUnipotent k N => (∑' s : A, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹)
      ((g.Z N).μU.restrict (g.Z N).DU) := by
  refine Integrable.mono' hC.2.1 (hC.2.2 A) ?_
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_unipotentDomain g N)] with u hu
  rw [norm_mul, chi_norm, mul_one]
  have hs := hC.1 u hu
  exact (norm_tsum_le_tsum_norm (hs.subtype A)).trans (hs.tsum_subtype_le _ A fun _ => norm_nonneg _)

theorem split_holds : Split := by
  intro k _ _ g n Φ hC
  show ∫ u in (g.Z (2 * n + 1)).DU, (∑' s : g.RationalSymmetricSpaceModCenter (2 * n + 1), Φ (g.act s.out.1.1 (u.1 * 1))) *
    ((g.Z (2 * n + 1)).χ u.1)⁻¹ ∂(g.Z (2 * n + 1)).μU = _
  simp only [mul_one]
  rw [integral_congr_ae (g := fun u : AdelicUpperUnipotent k (2 * n + 1) =>
      (∑' s : part0 g (2 * n + 1), Φ (g.act s.1.out.1.1 u.1)) * ((g.Z _).χ u.1)⁻¹ +
      ∑ r ∈ Finset.Icc 1 n, (∑' s : rankOrbitPart g (2 * n + 1) r, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z _).χ u.1)⁻¹ +
      (∑' s : partBad g (2 * n + 1) n, Φ (g.act s.1.out.1.1 u.1)) * ((g.Z _).χ u.1)⁻¹)]
  · refine (integral_add ?_ (part_int g Φ hC _)).trans ?_
    · exact (part_int g Φ hC _).add (integrable_finsetSum _ fun r _ => part_int g Φ hC _)
    refine congrArg (· + _) ((integral_add (part_int g Φ hC _) (integrable_finsetSum _ fun r _ => part_int g Φ hC _)).trans ?_)
    exact congrArg (_ + ·) (integral_finsetSum _ fun r _ => part_int g Φ hC _)
  · filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_unipotentDomain g (2 * n + 1))] with u hu
    rw [tsum_split g n (fun s => Φ (g.act s.out.1.1 u.1)) (hC.1 u hu)]
    simp only [add_mul, Finset.sum_mul]

theorem orbit_sum_of_pieces (hC : Conv) (hB : Bad) (hO : One) (hR : RankOrbitContribution) (hL : Loc) : ArtinGalois.BaseChangeLemmaOfInputs.OrbitSumOfRelevantOrbits := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.OrbitSumOfRelevantOrbits
  intro h1 h1d
  unfold OrbitDecomposition₄ ForallGlobalChoices ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, c1⟩ := hC k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, c2⟩ := hB h1 k k' L K hS T gc hb g n O hn
  obtain ⟨κ3, c3⟩ := hO k k' L K hS T gc hb g n O hn
  obtain ⟨κ4, c4⟩ := hR h1 h1d k k' L K hS T gc hb g n O hn
  obtain ⟨κ5, c5⟩ := hL k k' L K hS T gc hb g n O hn
  refine ⟨max (max (max κ1 κ2) (max κ3 κ4)) κ5, fun κ hκ Tw hN S i μ hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hκ
  rw [split_holds k g n _ (c1 κ hκ.1.1.1 Tw hN S i μ hμ), c2 κ hκ.1.1.2 Tw hN S i μ hμ, c3 κ hκ.1.2.1 Tw hN S i μ hμ,
    c5 κ hκ.2 Tw hN S i μ hμ, add_zero, Finset.sum_congr rfl (c4 κ hκ.1.2.2 Tw hN S i μ hμ)]

theorem j2_of_one (hO : One) : ArtinGalois.AutomorphicHeckeAnalysis.Orb2.J2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Orb2.J2
  intro _ hC hR hL hB
  exact orbit_sum_of_pieces hC hB hO hR hL
end ArtinGaloisProofs.OrbitalDecomposition
