import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.AbelianDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Algebraic
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.ResidueCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.ResidueCurve

noncomputable section

namespace PadicSections
namespace G

open B

theorem isAlgClosed_residueField_of_congruent_const {k K : Type} [Field k] [IsAlgClosed k] [Field K]
    (f : k →+* K) (V : ValuationSubring K) (hk : ∀ c, f c ∈ V)
    (h : ∀ a ∈ V, ∃ c, V.valuation (a - f c) < 1) : IsAlgClosed (IsLocalRing.ResidueField V) := by
  let g : k →+* V := f.codRestrict V.toSubring hk
  let φ : k →+* IsLocalRing.ResidueField V := (IsLocalRing.residue V).comp g
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨c, hc⟩ := h a ha
    refine ⟨c, ?_⟩
    change IsLocalRing.residue V (g c) = IsLocalRing.residue V ⟨a, ha⟩
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    change V.valuation (f c - a) < 1
    rw [Valuation.map_sub_swap]
    exact hc
  exact IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective φ ⟨φ.injective, hs⟩)

end G
end PadicSections

namespace PadicSections
namespace G

open B

theorem valuation_lt_one_of_comap_valuation_lt_one {K M : Type} [Field K] [Field M] (f : K →+* M)
    (y : ValuationSubring M) (x : K) (h : (y.comap f).valuation x < 1) : y.valuation (f x) < 1 := by
  rw [grdOne2StabFTriv_lt] at h ⊢
  rcases h with h | h
  · left; simp [h]
  · right; intro h'; apply h
    rw [ValuationSubring.mem_comap, map_inv₀]; exact h'

theorem residuePlace_residueField_eq_of_isFunField (hF : ResidueCurveFunctionFieldGenus) : ResidueTowerPlaceResidueField := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy hc z hz
  have hFun := (hF hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt).1
  have hAlg := residueClosure_isAlgebraic hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  set f := algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))
  let V : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := ⟨y.comap f, hc, hy⟩
  have hcl : IsAlgClosed (IsLocalRing.ResidueField (y.comap f)) :=
    isAlgClosed_residueField_of_congruent_const (algebraMap (IsLocalRing.ResidueField O) _) (y.comap f) hc
      (fun a ha => ⟨_, valueAtPlace₂_spec hFun V (g := a) ha⟩)
  obtain ⟨q, hq0, hqz⟩ := (hAlg.isAlgebraic z : IsAlgebraic _ z)
  rw [Polynomial.aeval_def] at hqz
  obtain ⟨a, ha, hza⟩ := grdOne2StabFRes_holds _ _ f y hcl z hz ⟨q, hq0, hqz⟩
  have hav := valueAtPlace₂_spec hFun V (g := a) ha
  refine ⟨ValueAtPlace₂ hFun V a, ?_⟩
  have h2 := valuation_lt_one_of_comap_valuation_lt_one f y _ hav
  rw [map_sub] at h2
  have he : z - f (algebraMap (IsLocalRing.ResidueField O) _ (ValueAtPlace₂ hFun V a)) =
      (z - f a) + (f a - f (algebraMap (IsLocalRing.ResidueField O) _ (ValueAtPlace₂ hFun V a))) := by ring
  rw [he]
  exact lt_of_le_of_lt (y.valuation.map_add _ _) (max_lt hza h2)

end G
end PadicSections
