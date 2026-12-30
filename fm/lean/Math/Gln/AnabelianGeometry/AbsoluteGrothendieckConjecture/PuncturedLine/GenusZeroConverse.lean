import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProcyclicClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.GenusZeroConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero

namespace AbsoluteGrothendieck.PuncturedLineInertia
variable (p : ℕ) [Fact p.Prime]

theorem langFixedVectorBasis_holds : LangStatement p := HodgeTateDescent.puncturedLineGroup_langFixedVectorBasis (p := p)
theorem stableProcyclicClassMem_holds : StableProcyclicClassMem p := Zn.procyclicClass_main p (proPPadicPowers_holds₂ p)
theorem localTheoremGenusZeroSplit_holds : LocalTheoremGenusZeroSplit p := LineKummerCharacters.isLine1_of_ext_of_ns1 p (langFixedVectorBasis_holds p) (ProPGroups.exists_finset_topologicalClosure_eq_top p) (AbsoluteGrothendieck.L0.l0_main p)
theorem localTheoremConverse_of_homologyHodgeTate (h : PuncturedLineHomologyHodgeTate p) : LocalTheoremConverse p := LineKummerCharacters.localTheoremConverse_of_marked_of_lang_of_hodgeTate p (puncturedLineGroupMarked_holds p) (langFixedVectorBasis_holds p) (ProPGroups.exists_finset_topologicalClosure_eq_top p) h
theorem localTheoremEquivalence_of_homologyHodgeTate (h : PuncturedLineHomologyHodgeTate p) : LocalTheoremEquivalence p :=
  LineKummerCharacters.localTheoremEquivalence_of_split_of_hodgeTate p (langFixedVectorBasis_holds p) (ProPGroups.exists_finset_topologicalClosure_eq_top p) (fun F _ _ _ n α β x hM => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
    exact ProPGroups.sys_freeP p (by have := hM.2.1; omega) x α β hM) (AbsoluteGrothendieck.L0.l0_main p) h
theorem existsCompleteCurveInstance_of_homologyHodgeTate (h : PuncturedLineHomologyHodgeTate p) : ExistsCompleteCurveInstance p :=
  LineKummerCharacters.existsCompleteCurveInstance_of_localTheoremConverse p (w84_Nu p) (puncturedLineGroupExists_holds p) (stableProcyclicClassMem_holds p) (localTheoremConverse_of_homologyHodgeTate p h)

end AbsoluteGrothendieck.PuncturedLineInertia
