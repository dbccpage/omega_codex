import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace CasselmanCriterion
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem half {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (h : ∀ a ∈ φ, a.2 = 0) : Cong (1 / 2) ((SymmetricPowerDeduction.Loc.sup φ).map (·.2)) := by
  intro a ha b hb
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨c, hc, j, -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hp
  obtain ⟨d, hd, j', -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hq
  refine ⟨(l.len c.1 : ℤ) - l.len d.1 - 2 * j + 2 * j', ?_⟩
  simp only [h c hc, h d hd]
  push_cast
  ring
end CasselmanCriterion
theorem jacT : JacquetCasselmanTemperednessCriterion := fun k _ π v h => by
  have t := RamanujanSelberg.SegmentExponentVanishing.jac k π v (CasselmanCriterion.jb (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h)
  exact ⟨t, CasselmanCriterion.half t⟩
theorem jacS : StrictJacquetExponentCongruence := fun k _ π v h => by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  have c1 := CasselmanCriterion.card (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s
  obtain ⟨r, b, c, e, eM, hX⟩ := TotallyRealFunctoriality.exists_segments_reciprocity_eq_sum LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal s (π.1.2.loc v) rfl
  have hpar : π.1.2.par (WeilDeligneTheory.ptV k v) = ∑ i, ({b i} : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k v)) := e
  have r1 : r ≤ 1 := by simpa [eM] using c1
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨a, ha, j, -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hp
  obtain ⟨d, hd, j', -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hq
  obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ ha)
  obtain ⟨i', rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ hd)
  obtain rfl : i = i' := Fin.ext (by have := i.2; have := i'.2; omega)
  exact ⟨(j' : ℤ) - j, by push_cast; ring⟩
end CyclicBaseChange
