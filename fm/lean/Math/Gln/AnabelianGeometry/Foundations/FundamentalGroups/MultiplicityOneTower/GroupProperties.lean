import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.StatementsAtCuspNumber
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.FrattiniSeries
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.GeneratorBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.CentreFree
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section
namespace PadicSections
namespace G
namespace TowerGroupProL
open B FrattiniFrame MultiplicityOne₂

theorem opS : FrattiniOpenness.FrattiniSeriesIsOpen :=
  FrattiniOpenByKummer.frattiniSeriesIsOpen_of_towerKummerTheory TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) towerKummerTheory_holds

variable {l : ℕ}

theorem towHyp (hl : l.Prime) (C : Cv l) {S : Set (HPlace C.k C.L)} (hS : twHypS S) :
    twTowHyp C.k C.L C.A l S :=
  ⟨C.hyp.1, C.hyp.2.2.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl, C.hyp.2.2.2.1, hS⟩

theorem proL (hl : l.Prime) (C : Cv l) (S : Set (HPlace C.k C.L)) : CgProL l (towerGaloisGroup₂ C.k C.L C.A l S) :=
  fun N hN hNo => towerGroup_open_normal_index_eq_pow C.k C.L C.A l S hl N hN hNo

theorem isOpen_frattini_tower (hl : l.Prime) (C : Cv l) {S : Set (HPlace C.k C.L)} (hS : twHypS S) (m : ℕ) :
    IsOpen (frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S)) := by
  have hk := C.hyp.1
  have hp : (ringChar C.k).Prime := C.hyp.2.1
  have hc : CharP C.k (ringChar C.k) := ringChar.charP C.k
  exact opS C.k C.L C.A (ringChar C.k) l hk hc hp hl (fun h => C.hyp.2.2.2.1 ((CharP.cast_eq_zero_iff C.k (ringChar C.k) l).2 ⟨1, by rw [mul_one]; exact h⟩)) C.hyp.2.2.2.2.1
    C.hyp.2.2.2.2.2.1 C.hyp.2.2.2.2.2.2 S hS.1 m

theorem fg (hl : l.Prime) (C : Cv l) {S : Set (HPlace C.k C.L)} (hS : twHypS S) :
    IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) := by
  classical
  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := C.k) (K := C.L) C.hyp.2.2.2.2.1
  have hc : CharP C.k (ringChar C.k) := ringChar.charP C.k
  have hB : FrattiniQuotientBounds.BdHyp C.k C.L C.A (ringChar C.k) g l S.ncard S :=
    ⟨C.hyp.1, hc, C.hyp.2.1, C.hyp.2.2.1, hl, C.hyp.2.2.2.1, C.hyp.2.2.2.2.1, hg, C.hyp.2.2.2.2.2.1,
      C.hyp.2.2.2.2.2.2, hS.1, le_rfl⟩
  obtain ⟨x, hx⟩ := GeneratorCountBoundProof.genBd_of (ringChar C.k) g l S.ncard C.k C.L C.A S hB
  refine ⟨Finset.univ.image x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact hx

theorem inf (hl : l.Prime) (C : Cv l) (S : Set (HPlace C.k C.L)) :
    (⨅ m, frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ := by
  have := (compact_totallyDisconnected_towerGroup C.k C.L C.A l S).1
  have := (compact_totallyDisconnected_towerGroup C.k C.L C.A l S).2
  exact AbstractFrattiniSeries.iInf_frattini_series_eq_bot l hl (proL hl C S)

theorem gp0 : MultiplicityOne₂.TowerGroupProLAnyCusps := by
  intro l _ C S hS
  have hl : l.Prime := Fact.out
  exact ⟨proL hl C S, TowerGroupProL.fg hl C hS, TowerGroupProL.isOpen_frattini_tower hl C hS, TowerGroupProL.inf hl C S,
    fun z hz => towerGaloisGroup_eq_one_of_central S (TowerGroupProL.towHyp hl C hS) z hz⟩

theorem gp : MultiplicityOne₂.TowerGroupProLFinitelyGenerated := fun l _ C S hS _ => gp0 l C S hS

end TowerGroupProL

end G
end PadicSections
