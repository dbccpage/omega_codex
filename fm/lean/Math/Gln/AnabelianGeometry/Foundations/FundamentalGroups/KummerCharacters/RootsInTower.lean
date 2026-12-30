import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CompatibleRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem towerBase_ratFunc (l : ℕ) (hl : l.Prime) (hl0 : (l : k') ≠ 0) :
    twBase k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l :=
  ⟨inferInstance, ratFunc_isFunField k', inferInstance, inferInstance, hl, hl0⟩

theorem eq_zero_of_zpow_eq_one_of_lt_one₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (hx : x < 1) {d : ℤ}
    (h : x ^ d = 1) : d = 0 := by
  by_contra hd
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, zero_zpow _ hd] at h; exact zero_ne_one h
  · have hpos : 0 < x := zero_lt_iff.2 h0
    have := (zpow_right_strictAnti₀ hpos hx).injective (h.trans (zpow_zero x).symm)
    exact hd this

theorem eq_one_of_le_one_of_mul_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≤ 1)
    (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx (le_of_not_gt fun hlt => ?_)
  have : x * y ≤ x * 1 := mul_le_mul' (le_refl x) hy
  rw [h, mul_one] at this
  exact absurd hlt (not_lt.2 this)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem towerRoots_uset {l n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option k') (ha : PtNorm a) (c : k')
    (hc : ∃ i, a i = some c) (N : ℕ) :
    letI := layerConstantAlgebra (⊤ : Subgroup (MarkedLineGaloisGroup l a))
    ∃ f : (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a)))ˣ,
      ((f : towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) : MarkedLineTower l a) = tM l a - cM l a c ∧
      f ∈ twUSet k' (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) (layerPlaces₂ (⊤ : Subgroup (MarkedLineGaloisGroup l a))) N := by
  let _ := layerConstantAlgebra (⊤ : Subgroup (MarkedLineGaloisGroup l a))
  set M := towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a)) with hM
  set g : RatFunc k' := RatFunc.X - algebraMap k' (RatFunc k') c with hg
  have hg0 : g ≠ 0 := by
    rw [hg, RatFunc.algebraMap_eq_C]
    exact PadicSections.G.RatFuncLinearPrimes.lin_ne_zero c
  have hgM : algebraMap (RatFunc k') M g ≠ 0 := (map_ne_zero _).2 hg0
  refine ⟨Units.mk0 _ hgM, ?_, ?_⟩
  · show ((algebraMap (RatFunc k') M g : M) : MarkedLineTower l a) = _
    rw [hg, map_sub]
    rfl
  · have hLf : IsFunField k' (RatFunc k') := ratFunc_isFunField k'
    have hMf : IsFunField k' M := isFunField_openLayer inferInstance hLf ⊤ (by simp)
    obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k' M hMf).2.2.1 _ hgM
    refine ⟨D, hD, fun V hV => ?_⟩
    suffices hv : V.1.valuation (algebraMap (RatFunc k') M g) = 1 by
      obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k' M hMf).2.1 V
      have := hD V t ht
      rw [hv] at this
      rw [eq_zero_of_zpow_eq_one_of_lt_one₂ ht.1 this.symm]
      exact dvd_zero _
    set U := V.1.comap (algebraMap (RatFunc k') M) with hU
    have hmem : g ∈ U ∧ g⁻¹ ∈ U := by
      by_cases hUt : U = ⊤
      · rw [hUt]; exact ⟨trivial, trivial⟩
      have hcst : ∀ c' : k', algebraMap k' (RatFunc k') c' ∈ U := fun c' => V.2.1 c'
      let V₀ : HPlace k' (RatFunc k') := ⟨U, hcst, hUt⟩
      have hno : ∀ i, ¬ OverPt (a i) V₀ := fun i hi => hV ⟨V₀, ⟨i, hi⟩, rfl⟩
      obtain ⟨i, hi⟩ := hc
      have h1 : ¬ U.valuation g < 1 := by
        have := hno i; rw [hi] at this; exact this
      have h2 : ¬ 1 < U.valuation RatFunc.X := by
        have := hno ⟨2, by omega⟩
        rw [((ha.2 ⟨2, by omega⟩).2.2 rfl)] at this
        exact this
      have h3 : U.valuation g ≤ 1 := by
        rw [hg]
        refine (Valuation.map_sub _ _ _).trans (max_le (not_lt.1 h2) ?_)
        exact (U.valuation_le_one_iff _).2 (hcst c)
      have h4 : U.valuation g = 1 := le_antisymm h3 (not_lt.1 h1)
      refine ⟨(U.valuation_le_one_iff _).1 h3, (U.valuation_le_one_iff _).1 ?_⟩
      rw [map_inv₀, h4, inv_one]
    have hA := (V.1.valuation_le_one_iff _).2 hmem.1
    have hB := (V.1.valuation_le_one_iff _).2 hmem.2
    rw [map_inv₀] at hB
    refine eq_one_of_le_one_of_mul_eq_one hA hB ?_
    rw [← map_mul, mul_inv_cancel₀ hgM, map_one]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_compatible_roots_coordinate_sub_cusp {l n : ℕ} [Fact l.Prime] (hl0 : (l : k') ≠ 0) (hn : 3 ≤ n)
    (a : Fin n → Option k') (ha : PtNorm a) (z : ℕ → k') (hz : twRoots k' l z) (c : k')
    (hc : ∃ i, a i = some c) :
    ∃ r : ℕ → MarkedLineTower l a, r 0 = tM l a - cM l a c ∧ (∀ m, r (m + 1) ^ l = r m) ∧ ∀ m, r m ≠ 0 := by
  have hl : l.Prime := Fact.out
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  have hζ : ∀ m, IsPrimitiveRoot (cM l a (z m)) (l ^ m) := fun m =>
    (hz m).1.map_of_injective (f := (algebraMap (RatFunc k') (MarkedLineTower l a)).comp (algebraMap k' _))
      (RingHom.injective _)
  have hζs : ∀ m, cM l a (z (m + 1)) ^ l = cM l a (z m) := fun m => by
    simp only [cM, ← map_pow, (hz m).2]
  have hF : tM l a - cM l a c ≠ 0 := by
    obtain ⟨f, hf, -⟩ := towerRoots_uset (l := l) hn a ha c hc 1
    rw [← hf]
    exact fun h => f.ne_zero (Subtype.ext h)
  have hroot : ∀ m, ∃ y : MarkedLineTower l a, y ^ (l ^ m) = tM l a - cM l a c := by
    intro m
    obtain ⟨f, hfe, hf⟩ := towerRoots_uset (l := l) hn a ha c hc (l ^ m)
    obtain ⟨y, hy⟩ := (towerKummerTheory_holds k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a) hb z hz
      ⊤ (by simp) m).1 f hf
    exact ⟨y, hy.trans hfe⟩
  exact CompatibleRootSequence.seq hl.pos _ hζ hζs _ hF hroot

end HR
end G
end PadicSections
