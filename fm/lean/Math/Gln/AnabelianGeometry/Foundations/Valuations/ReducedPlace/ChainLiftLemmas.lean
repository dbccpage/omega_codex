import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.MoebiusReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.InvariantStep
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Places

noncomputable section

namespace PadicSections
namespace G
namespace ChainValueReductionInduction

open GenusZeroSpecialisation HR MoebiusChainField RootLiftingAlongResidue MoebiusPointInjective MoebiusPointReduction KummerPreimageReduction MoebiusValueReduction
  PlaceValueInverse MoebiusPlaceValue PlaceValueOfRoot PlacesOverLinePoints

variable {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)} {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem exists_value_reduction_mem_kummer_preimage (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) {S : Set (Option (HE.Cl K))}
    {al be : Option (HE.Cl K)} (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (y z : MarkedLineTower l a) (hy : ∀ c : HE.Cl K, y ≠ algebraMap (HE.Cl K) (MarkedLineTower l a) c)
    (hz : z ^ l = moebiusCoordField al be y) (v : Option (HE.Cl K)) (hv : vF W.1 y v)
    (hvS : redPt u v ∈ redPt u '' S) :
    ∃ v' : Option (HE.Cl K), vF W.1 z v' ∧ redPt u v' ∈ redPt u '' ovr l al be S := by
  rw [image_reduction_kummer_preimage hl hlu hS hal hbe hne]
  have hrn := redNe hS hal hbe hne
  have hnone : (none : Option (ClosureResidueField u)) ∈ ovr l (redPt u al) (redPt u be) (redPt u '' S) :=
    Or.inl ⟨rfl, redPt u be, ⟨be, hbe, rfl⟩, moebiusPoint_right_eq_infty _ _ hrn⟩
  have hv' := (hasValue_moebius_iff W.1 (hkW W) hne hy v).2 hv
  rw [← hz] at hv'
  obtain ⟨s, hs, hsv⟩ := hvS
  have hred := reduction_moebiusPoint_of_any_point u (fun c h => memU hS (h ▸ hal)) (fun c h => memU hS (h ▸ hbe)) hrn v
  cases hm : moebiusPoint al be v with
  | none =>
    rw [hm] at hv'
    exact ⟨none, (r_none (k := HE.Cl K) W.1 hl.ne_zero z).1 hv', hnone⟩
  | some d =>
    rw [hm] at hv' hred
    obtain ⟨c, hc, hvc⟩ := r_back W.1 hl.ne_zero z d hv'
    refine ⟨some c, hvc, ?_⟩
    by_cases hcu : c ∈ u
    · rw [redSome u c hcu]
      refine Or.inr ⟨res u c hcu, rfl, redPt u v, ⟨s, hs, hsv⟩, ?_⟩
      rw [← hred, ← hc, redSome u _ (pow_mem hcu l), resPow u c hcu l]
    · rw [redNot u c hcu]
      exact hnone

theorem hasValue_coordinate_of_over (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (q : Option (HE.Cl K)) (hq : Over l a q W) : vF W.1 (tM l a) q := by
  obtain ⟨V, hV, hc⟩ := hq
  have hf : ∀ c : HE.Cl K, algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap _ (RatFunc _) c) =
      algebraMap (HE.Cl K) (MarkedLineTower l a) c := fun c => (IsScalarTower.algebraMap_apply _ _ _ c).symm
  rw [show tM l a = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) RatFunc.X from rfl, ← v_comap W.1 _ hf, hc]
  exact (overPtE _ _).1 hV

theorem chain_element_ne_algebraMap {y : AlgebraicClosure (RatFunc (HE.Cl K))} (hy : y ∈ MarkedLineTower l a)
    (hT : algebraMap (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) RatFunc.X ∈
      Subfield.closure (Set.range (algebraMap (HE.Cl K) (AlgebraicClosure (RatFunc (HE.Cl K)))) ∪ {y})) :
    ∀ c : HE.Cl K, (⟨y, hy⟩ : MarkedLineTower l a) ≠ algebraMap (HE.Cl K) (MarkedLineTower l a) c := by
  intro c h
  exact ne_algebraMap_of_TC hT c (by rw [← coe_algebraMap_Ma c, ← h])

theorem pow_eq_moebiusCoordField {al be : Option (HE.Cl K)} {y z : AlgebraicClosure (RatFunc (HE.Cl K))} (hy : y ∈ MarkedLineTower l a)
    (hz : z ∈ MarkedLineTower l a) (h : z ^ l = moebiusCoordinate al be y) :
    (⟨z, hz⟩ : MarkedLineTower l a) ^ l = moebiusCoordField al be (⟨y, hy⟩ : MarkedLineTower l a) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  change z ^ l = _
  rw [h]
  cases al <;> cases be <;> simp [moebiusCoordField, moebiusCoordinate, coe_algebraMap_Ma]

theorem cMe (c : HE.Cl K) : cM l a c = algebraMap (HE.Cl K) (MarkedLineTower l a) c :=
  (IsScalarTower.algebraMap_apply (HE.Cl K) (RatFunc (HE.Cl K)) (MarkedLineTower l a) c).symm

end ChainValueReductionInduction
end G
end PadicSections
