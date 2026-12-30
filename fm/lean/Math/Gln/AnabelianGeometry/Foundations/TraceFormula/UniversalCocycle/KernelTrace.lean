import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.CoordinateHomomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs PadicSections.G.UniversalCocycleSubgroupAction Classical

theorem StE_holds : PadicSections.G.SemidirectIntRepresentation.StE := by
  intro l _ D _ _ _ _ d x hx U hN hU Dc hD α hα' hS g f hfU hf m
  haveI : Finite (D ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  letI : Fintype (D ⧸ U) := Fintype.ofFinite _
  set b := Module.Free.chooseBasis ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x))
  have hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x) := fun u => universalCocycle_mem_ker_epsX hx hU Dc hD u u.2
  let e := LinearEquiv.ofBijective (psiL hU Dc hD b hmem m)
    ⟨cocycleCoordinateMap_injective hx hU Dc hD b hmem m, cocycleCoordinateMap_surjective hx hU Dc hD b hmem m⟩
  set T := Matrix.toLin'
    (Matrix.transpose ((LinearMap.toMatrix b b (f.restrict hf)).map (PadicInt.toZModPow m)))
  have hconj : twistedConjAction α hN hS g (l ^ m) hα' = e.conj T := by
    apply LinearMap.ext; intro F
    obtain ⟨c, rfl⟩ := e.surjective F
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact twistedConjAction_cocycleCoordinateMap hU Dc hD b hmem m α hα' hS g f hfU hf c
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℤ_[l] b,
    LinearMap.trace_eq_matrix_trace (ZMod (l ^ m)) (Pi.basisFun (ZMod (l ^ m)) _),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.trace_transpose,
    AddMonoidHom.map_trace]

end G
end PadicSections
