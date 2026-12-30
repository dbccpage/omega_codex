import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.LanglandsLemma
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UltrametricLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top

theorem conv_of [AdeleTopologyProperties ℚ] (pl : St_places) (thick : Converse.ConverseThickness ℚ) (limit : St_limit ℚ) : SupercuspidalConverseTheorem := by
  intro unr n hn
  obtain ⟨m, hm, H⟩ := thick n hn
  refine ⟨m, by omega, fun h u w ne => ?_⟩
  obtain ⟨ℓ, l, u', big, hl, ql, a1, a2, a3, a4, a5⟩ := pl.2 u w
  obtain ⟨δ, ϖ, typ⟩ := Proofs₂.AuxiliaryChoice.exists_level_and_uniformizer adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds adelic_analysis_aux_one u
  refine ⟨{l, u, u', w}, fun S hS a nrm gr => ?_⟩
  have mem {v : Pl ℚ} (e : v ∈ ({l, u, u', w} : Finset (Pl ℚ))) : v ∈ S := hS e
  let D : Data ℚ n := ⟨S, {l}, u, u', δ, ϖ, ℓ, a, ⟨big, by simp, fun v => Finset.mem_singleton.trans (hl v), fun v hv => ⟨Finset.mem_singleton.1 hv ▸ ql, pl.1 _⟩⟩,
    ⟨Finset.singleton_subset_iff.2 (mem (by simp)), Finset.mem_sdiff.2 ⟨mem (by simp), by simpa using a1.symm⟩,
      Finset.mem_sdiff.2 ⟨mem (by simp), by simpa using a5⟩, a3, pl.1 _⟩, typ, nrm⟩
  obtain ⟨V, hV⟩ := H D w h ⟨mem (by simp), by simpa [D] using a2.symm, a4.symm, ne.symm⟩ (pl.1 _) fun θ hθ => (gr θ hθ).mono (by
    rintro j ⟨C, hC⟩
    refine ⟨C, fun α ⟨φ, hφ, φ0, eq, gen⟩ _ _ _ => ?_⟩
    obtain ⟨cf, β, eig, rt, g⟩ := Arcs.t_local m (by omega) α φ hφ φ0
    choose g hg using g
    exact ⟨β, g, hg, hC ⟨m, _, φ, cf⟩ β rfl eig ⟨δ, ϖ, typ.1, typ.2, eq⟩ gen rt⟩)
  obtain ⟨Y, hY⟩ := s_langlands ℚ n _ (limit n _ _ V hV)
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  exact (LanglandsGroupStatements.cuspidalSumRulesImplication_holds (LanglandsGroupStatements.dirichletMeanRulesImplication_holds LanglandsGroupStatements.s_chr) LanglandsGroupStatements.s_chr ℚ).ofI (fun r f _ e => e.mono fun v ⟨b, hb⟩ => ⟨b, hb, unr f v b hb⟩) Y _ hY
    (S.eventually_cofinite_notMem.mono fun v h => (hV.unit.2 v h).2).frequently

end GeneralLinearForms.Converse
