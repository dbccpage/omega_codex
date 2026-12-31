import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.CuspidalMembership
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SplitPlaces
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
variable {k : Fld} [NumberField k] [IsCMField k]

theorem exists_cusp (H : Hyps) (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ}
    (h : Iso τ fun y => φ (RamanujanSelberg.AdelicModelIsomorphism.e y)) (lev : ∃ U : Subgroup (RankinSelbergTheory.GF k (2 * n + 1)), IsOpen (U : Set (RankinSelbergTheory.GF k (2 * n + 1))) ∧ RankinSelbergTheory.Fix U φ) :
    ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), AutomorphicRepresentationsGL.Cen π.1 0 ∧ φ ∈ π.1 ∧
      ∀ w (hw : w ∉ Tw.S), ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α ∧ τ.1 ⟨w, hw⟩ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨c, f, ⟨cf, ⟨-, -, -, ra, conjSelfDual₂⟩, -, sat, -⟩, eig⟩ := h
  obtain ⟨π, -, rc, s, -⟩ := AutomorphyLifting.AdequacyTraceCongruence.model _ ra conjSelfDual₂
  replace s (w) (m : w ∉ Tw.S) : (π.loc w).Sph ∧ RamanujanSelberg.satR π w = τ.1 ⟨w, m⟩ := s w _ (sat ⟨w, m⟩)
  refine ⟨π, UnitaryTraceComparison.Arc.central_exponent_zero_of_RACSDC rc, RamanujanSelberg.CuspFormDictionary.mem_of_sat RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (Nat.succ_pos _) c ?_, fun w m => ?_⟩
  · obtain ⟨U, o, fix⟩ := lev
    obtain ⟨j, fin, le⟩ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.rpK k (2 * n + 1)).basis U (o.mem_nhds U.one_mem)
    filter_upwards [show ∀ᶠ w in cofinite, j w = 0 from fin, Tw.S.eventually_cofinite_notMem] with w z m
    obtain ⟨card, -, h⟩ := sat ⟨w, m⟩
    refine (congrArg _ (s w m).2).mpr ⟨card, fun u hu x => ?_, fun ϖ u j le x => ?_⟩
    · simp only [map_mul, RamanujanSelberg.AdelicModelIsomorphism.e_fin RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv]
      refine fix (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w u).2 (le _ fun v => show AutomorphicRepresentationsGL.Loc.cp v _ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v _ (j v) from ?_) _
      obtain rfl | ne := eq_or_ne v w
      · rwa [AutomorphicRepresentationsGL.Loc.cp_jF_snd, z, SymplecticTransfer.principalCongruenceSubgroupGL_zero, ← (RamanujanSelberg.hkL k _ v).1]
      · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ ne]; exact one_mem _
    obtain ⟨t, e1, e2⟩ := eig w m (RamanujanSelberg.blockScalarDiagonal j ϖ)
    obtain ⟨y, y0⟩ := Function.ne_iff.1 cf.ne
    exact (congrFun e2 x).trans (congrArg (· * _) (mul_right_cancel₀ y0 ((congrFun e1 y).symm.trans (h ϖ u j le y))))
  obtain ⟨-, -, a, b⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k _ π w
  obtain ⟨α, p⟩ := a.1 (s w m).1
  exact ⟨α, p, (s w m).2.symm.trans (b α p)⟩

end ArtinSoluble.X.A12.Per
