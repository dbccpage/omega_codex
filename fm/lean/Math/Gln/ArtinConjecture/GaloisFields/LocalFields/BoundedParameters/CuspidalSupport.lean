import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.BoundedParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.bdSupp
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ adicCompletionEquivOfEq transport_of_place_eq riso_pull_adicCompletionEquivOfEq)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem parameterChar_bind_eq_sum {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) :
    WeilDeligneTheory.chP x (S.bind fun c => AutomorphicRepresentationsGL.rec' x _ c.out.2) = (S.map (LocalLanglandsCorrespondence.wc x)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [WeilDeligneTheory.chP]
  | cons c S ih =>
    rw [Multiset.cons_bind, LocalLanglandsCorrespondence.recs.paramChar_add, Multiset.map_cons, Multiset.sum_cons, ih]
    rfl

theorem sup_one {x : WeilDeligneTheory.Pt} {c : Cl x} (hc : Cu c) :
    ∃ i, SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) (AutomorphicRepresentationsGL.rec' x _ c.out.2) = {(i, LocalHarmonicAnalysis.GeometricLemma.nx c)} := by
  obtain ⟨a, e⟩ := LocalLanglandsCorrespondence.exp.core LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal hc
  rw [e]
  refine ⟨(WeilDeligneTheory.locOf x).cu (a, 0), ?_⟩
  simp [SymmetricPowerDeduction.Loc.sup, WeilDeligneTheory.locOf]

theorem sup_iff {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) (hS : ∀ c ∈ S, Cu c) (φ : WeilDeligneTheory.Par x)
    (h : WeilDeligneTheory.chP x φ = (S.map (LocalLanglandsCorrespondence.wc x)).sum) :
    (∀ b ∈ SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) φ, b.2 = 0) ↔ ∀ c ∈ S, LocalHarmonicAnalysis.GeometricLemma.nx c = 0 := by
  have hsup := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq φ _).1 (h.trans (parameterChar_bind_eq_sum S).symm)
  rw [hsup, SymmetricPowerDeduction.Loc.sup, Multiset.bind_assoc]
  constructor
  · intro H c hc
    obtain ⟨i, e⟩ := sup_one (hS c hc)
    have := H (i, LocalHarmonicAnalysis.GeometricLemma.nx c) (Multiset.mem_bind.2 ⟨c, hc, by rw [← SymmetricPowerDeduction.Loc.sup, e]; simp⟩)
    simpa using this
  · intro H b hb
    obtain ⟨c, hc, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨i, e⟩ := sup_one (hS c hc)
    rw [← SymmetricPowerDeduction.Loc.sup, e, Multiset.mem_singleton] at hb
    rw [hb]
    exact H c hc

end ArtinGaloisProofs.bdSupp
