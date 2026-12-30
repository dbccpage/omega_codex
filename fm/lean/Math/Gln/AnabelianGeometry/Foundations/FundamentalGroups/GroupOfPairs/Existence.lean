import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Marking
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FrobeniusRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

set_option maxHeartbeats 1000000 in
theorem towerPairGroupProfiniteWithInertia_denseOffPlaces : TowerPairGroupProfiniteWithInertia DenseOffPlaces := by
  refine ⟨fun K _ l n a => isTopologicalGroup_towerAutPairGroup l a, ?_⟩
  intro p l n ka K _ _ _ _ _ a s S₀ PL hH hmu _
  have hH0 := hH
  obtain ⟨hp, hl, hpl, hn, hK, -, -, -, hm, hF, hc, ho, hS₀, hin, hP, hPL⟩ := hH0
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  obtain ⟨c0, hcuspsGenInertia⟩ := exists_cuspsGenerateInertia (a := a) hl hl0
  have hInn : InertiaInnerOutside (towerPairProj l a) S₀ := inertiaInnerOutside_towerPairProj s hm hF hc hin
  refine ⟨compactSpace_towerAutPairGroup l a, towerPairGroup_t2Space l a, totallyDisconnected_towerAutPairGroup l a, continuous_towerPairProj l a,
    towerPairProj_surjective s hm hF hc, continuous_towerPairSection s hm hF hc ho, c0,
    ⟨hp, hl, hpl, hK, continuous_towerPairProj l a, towerPairProj_surjective s hm hF hc, hS₀, hInn, hP.1, hP.2, ?_⟩, hInn, hcuspsGenInertia⟩
  intro u hu
  obtain ⟨d, hd, g, hg, a', hPn, hfix, al', hmk, ph, hT, hPw, hcomp, -⟩ := hPL u hu
  have hd1 : 1 ≤ d := one_le_of_degIs u hd
  have hper : ∀ c : kF (K := K) p, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c := fun c => by
    obtain ⟨N, hN, h⟩ := (ConstantFieldCharP.mem_constantField (K := K) p).1 c.2
    exact ⟨N, hN, Subtype.ext (by simpa using h)⟩
  obtain ⟨hfr, hks⟩ := towerFrobenius_twOverSet_iff_comap hd1 hper ph hT hPw hfix
  refine ⟨d, hd, RatFunc (kF (K := K) p), AlgebraicClosure (RatFunc (kF (K := K) p)), inferInstance,
    inferInstance, inferInstance, inferInstance, lineCuspPlace a', isHyperbolicCurveData_lineCuspPlace hn a' hPn, ?_⟩
  unfold IsInertiaMarking KeepsS MarkingIntertwinesConj
  rw [range_lineCuspPlace]
  exact ⟨al'.trans (deckEquivTowerPairKer l a), fun i => towerPair_marking_of_cuspsGenerateInertia hl hl0 hcuspsGenInertia al' hmk i, ph, hfr, hks,
    towerPairSection s hm hF hc g, hg, towerPair_frobenius_relation s hm hF hc al' ph g hcomp⟩

end HR
end G
end PadicSections
