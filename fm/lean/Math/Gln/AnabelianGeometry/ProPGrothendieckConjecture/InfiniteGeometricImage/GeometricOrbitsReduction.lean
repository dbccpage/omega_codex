import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CurveSecondHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants

namespace ProPGrothendieck.SO
open ProPGrothendieck.IR
theorem geometric_orbits_reduction (eq : IrreducibleLayersAnyField) (h : IrreducibleLayersCriterion) (lp : SO.CurveIffNoFiniteOrbit) : GeometricGroupOrbits := fun p _ K _ o k Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u c i =>
  ⟨fun t => ((eq p K o Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u _ rfl).2 ((h p K o k Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u c).2 ⟨t, i⟩)).1,
    fun t => (lp p K o k Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u c i).2 fun x n U => (t x n U).imp fun _ w => ⟨w.1, w.2.2⟩⟩
theorem m0_of (eq : IrreducibleLayersAnyField) (mv : VirtuallySolubleAction.SubPadicCurveCriterion) (bb : SingleIrreducibleLayer.SingleLayerCurveCriterion) (pf : SingleIrreducibleLayer.FiniteOverTranscendentalClosure) : M0 := fun p _ K _ _ o k Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u i =>
  have k' := SingleIrreducibleLayer.subPadic_of_finiteOverPurelyTranscendental p (k.elim id (pf K).1)
  ⟨fun t => (mv p K o k' Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u (SingleIrreducibleLayer.curve_Hx_of_Gc_second_homology p K o k' Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u t) i).1 t,
    fun t => ((bb p K o k Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u).1 ((eq p K o Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u _ rfl).1 i t.1 t.2).2).1⟩
theorem mc_of (eq : IrreducibleLayersAnyField) (sk : SubPadicSubfieldExists) (fa : ArithmeticActionCriterion) (fc : SingleIrreducibleLayer.ComplexBaseSingleLayerCriterion) : GeometricOrbitsComplexBase := by
  intro p _ k _ _ _ o c Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u i
  have ge : ∀ e, π e ∈ Ge F := fun e => (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => by
    obtain ⟨c, rfl⟩ := f1_cst (k := k) x m
    exact ((π e).restrictScalars k).commutes c
  obtain ⟨K, _, sK⟩ := sk p k c
  obtain ⟨e1, e2⟩ := eq p k o Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} (by simp [ge])
  have f := fc p k o c Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u
  refine ⟨fun t => ?_, fun t => (f.1 ⟨t.1, (e1 (by rwa [(Subgroup.eq_top_iff' ((Ge F).comap π)).2 ge, Subgroup.relIndex_top_right]) t.2.1 t.2.2).2⟩).1⟩
  obtain ⟨v, w⟩ := e2 ((fa p o k K sK Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u).2 ⟨t, i⟩).2
  exact ⟨(f.2 ⟨t, i⟩).1, fun x n U => (v x n U).imp fun _ w => ⟨w.1, w.2.2⟩, w⟩
end ProPGrothendieck.SO
