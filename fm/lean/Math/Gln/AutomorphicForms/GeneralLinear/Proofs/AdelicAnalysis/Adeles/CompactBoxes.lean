import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.LocallyCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleCompactBoxes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis HeightOneSpectrum

theorem main : St_bas → St_box := fun hb k _ _ R => by
  let A : ∀ v : Pl k, Set (v.adicCompletion k) := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))
  have : ∀ v : Pl k, CompactSpace (A v) := fun v => GeneralLinearForms.Proofs₂.AdeleRingTopology.cO v
  let sm : (∀ v : Pl k, A v) → FiniteAdeleRing (𝓞 k) k :=
    RestrictedProduct.structureMap (fun v : Pl k => v.adicCompletion k) A cofinite
  have csm : Continuous sm := RestrictedProduct.isEmbedding_structureMap.continuous
  let F : EE k × (∀ v : Pl k, A v) → Ad k := fun p => ((infiniteInclusion p.1).1, sm p.2)
  have cF : Continuous F :=
    (continuous_fst.comp ((hb k).cont.2.1.comp continuous_fst)).prodMk (csm.comp continuous_snd)
  have hK : IsCompact (Metric.closedBall (0 : EE k) R ×ˢ (Set.univ : Set (∀ v : Pl k, A v))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  convert hK.image cF using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(pinf x, fun v => ⟨pv v x, ((hb k).nrm v _).1.1 (h2 v)⟩), ⟨by simpa using h1, trivial⟩, ?_⟩
    exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm_apply_apply _) rfl
  · rintro ⟨⟨e, f⟩, ⟨he, -⟩, rfl⟩
    refine ⟨?_, fun v => ((hb k).nrm v _).1.2 (f v).2⟩
    have : pinf (F (e, f)) = e := (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply _
    rw [this]
    simpa using he

end GeneralLinearForms.Proofs₂.AdeleCompactBoxes
