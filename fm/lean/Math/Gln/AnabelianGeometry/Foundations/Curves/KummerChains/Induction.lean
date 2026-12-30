import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Invariant

noncomputable section

namespace PadicSections
namespace G
namespace ChainInductionGaloisAction

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

def cK (c : k) : MarkedLineTower l a := algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c)

theorem coe_cK₂ (c : k) : ((cK (l := l) (a := a) c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) =
    algebraMap k (AlgebraicClosure (RatFunc k)) c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  rfl

theorem deck_apply_cK (σ : MarkedLineGaloisGroup l a) (c : k) : σ (cK c) = cK c := σ.commutes _

theorem deck_apply_moebius (σ : MarkedLineGaloisGroup l a) (al be : Option k) (Y : MarkedLineTower l a)
    (h : moebiusCoordinate al be (Y : AlgebraicClosure (RatFunc k)) ∈ (MarkedLineTower l a : IntermediateField _ _)) :
    ((σ ⟨_, h⟩ : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = moebiusCoordinate al be ((σ Y : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) := by
  cases al with
  | some x =>
    cases be with
    | some b =>
      have e1 : (⟨_, h⟩ : MarkedLineTower l a) = (Y - cK x) / (Y - cK b) := Subtype.ext (by simp [moebiusCoordinate, coe_cK₂])
      rw [e1, map_div₀, map_sub, map_sub, deck_apply_cK, deck_apply_cK]
      simp [moebiusCoordinate, coe_cK₂]
    | none =>
      have e1 : (⟨_, h⟩ : MarkedLineTower l a) = Y - cK x := Subtype.ext (by simp [moebiusCoordinate, coe_cK₂])
      rw [e1, map_sub, deck_apply_cK]
      simp [moebiusCoordinate, coe_cK₂]
  | none =>
    cases be with
    | some b =>
      have e1 : (⟨_, h⟩ : MarkedLineTower l a) = 1 / (Y - cK b) := Subtype.ext (by simp [moebiusCoordinate, coe_cK₂])
      rw [e1, map_div₀, map_one, map_sub, deck_apply_cK]
      simp [moebiusCoordinate, coe_cK₂]
    | none =>
      have e1 : (⟨_, h⟩ : MarkedLineTower l a) = Y := Subtype.ext (by simp [moebiusCoordinate])
      rw [e1]
      simp [moebiusCoordinate]

end ChainInductionGaloisAction
end G
end PadicSections

namespace PadicSections
namespace G

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction

theorem normalisedChainInTower_of (h0 : PlacesOverPointsByValue) (hF : ChainStepPointsFinite) (hT : ChainStepRationalCoordinate) (hI : ChainStepMemTower) (hP : ChainStepPlaces) :
    NormalisedChainInTower := by
  intro k _ l n a hk hl hl0 hn ha z S hc
  have key : ∀ z S, Chain l a z S → Inv l a z S ∧
      ∀ (hz : z ∈ (MarkedLineTower l a : IntermediateField _ _)) (σ : MarkedLineGaloisGroup l a),
        Chain l a ((σ ⟨z, hz⟩ : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) S := by
    intro z S hc
    induction hc with
    | base =>
      have ht : algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈
          (MarkedLineTower l a : IntermediateField _ _) := (MarkedLineTower l a).algebraMap_mem _
      refine ⟨⟨ht, Set.finite_range a, ⟨⟨2, by omega⟩, (ha.2 _).2.2 rfl⟩, ?_,
        Subfield.subset_closure (Or.inr rfl), h0 k l n a hk hl hl0 hn ha ht⟩, fun hz σ => ?_⟩
      · rw [Set.ncard_range_of_injective ha.1, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn
      · have : (σ ⟨_, hz⟩ : MarkedLineTower l a) = ⟨_, hz⟩ := σ.commutes RatFunc.X
        rw [this]
        exact Chain.base
    | @step y z S al be hcy hal hbe hne hzl ih =>
      obtain ⟨hinv, hsig⟩ := ih
      have hz := hI k l n a hk hl hl0 hn ha y S hinv al be hal hbe hne z hzl
      obtain ⟨hy, hSf, hSn, hS3, hTy, hPy⟩ := hinv
      obtain ⟨hF1, hF2, hF3⟩ := hF k l S al be hk hl hl0 hSf hSn hS3 hal hbe hne
      refine ⟨⟨hz, hF1, hF2, hF3, hT k l y z al be hk hTy hne hzl,
        hP k l n a hk hl hl0 hn ha y S ⟨hy, hSf, hSn, hS3, hTy, hPy⟩ al be hal hbe hne z hzl hz⟩,
        fun hz' σ => ?_⟩
      have hm : moebiusCoordinate al be y ∈ (MarkedLineTower l a : IntermediateField _ _) := hzl ▸ pow_mem hz' l
      have hZ : (⟨z, hz'⟩ : MarkedLineTower l a) ^ l = ⟨_, hm⟩ := Subtype.ext (by simp [hzl])
      refine Chain.step (hsig hy σ) hal hbe hne ?_
      rw [← deck_apply_moebius σ al be ⟨y, hy⟩ hm, ← hZ, map_pow]
      rfl
  obtain ⟨⟨hz, hSf, hSn, hS3, hTz, hPl⟩, hsig⟩ := key z S hc
  exact ⟨hz, hSf, hSn, hS3, hTz, hPl, hsig hz⟩

end G
end PadicSections
