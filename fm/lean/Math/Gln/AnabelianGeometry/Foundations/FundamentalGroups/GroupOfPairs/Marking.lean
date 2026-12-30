import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FrobeniusOfTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.CuspsAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

set_option maxHeartbeats 1000000 in
theorem towerPair_marking_of_cuspsGenerateInertia (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) [IsTopologicalGroup (TowerAutPairGroup l a)]
    {c0 : Fin n → (towerPairProj l a).ker} (hcuspsGenInertia : CuspsGenerateInertia l a c0) {p : ℕ}
    {a' : Fin n → Option (kF (K := K) p)} (al' : MarkedLineGaloisGroup l a' ≃ₜ* MarkedLineGaloisGroup l a) (hM : SecMark l a' a al') (i : Fin n) :
    ∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) (AlgebraicClosure (RatFunc (kF (K := K) p))) l
        (ptS a'),
      twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) {lineCuspPlace a' i} _ W.1 ∧
      ∃ f : (towerPairProj l a).ker, (twStab W).map (al'.trans (deckEquivTowerPairKer l a)).toMulEquiv.toMonoidHom =
        MulAut.conj f • (Subgroup.zpowers (c0 i)).topologicalClosure := by
  unfold CuspsGenerateInertia at hcuspsGenInertia
  unfold SecMark at hM
  obtain ⟨W₀, hW₀, h0⟩ := hcuspsGenInertia i
  obtain ⟨W₁, hW₁, W₂, hW₂, h12⟩ := hM i
  have hcm : W₂.1.comap (algebraMap (RatFunc (HE.Cl K)) _) = W₀.1.comap (algebraMap (RatFunc (HE.Cl K)) _) := by
    obtain ⟨V₂, hV₂, e₂⟩ := hW₂
    obtain ⟨V₀, hV₀, e₀⟩ := hW₀
    rw [e₂, e₀, eq_lineCuspPlace_of_overPt a hV₂, eq_lineCuspPlace_of_overPt a hV₀]
  have h0' : (twStab W₀).map (deckEquivTowerPairKer l a).toMulEquiv.toMonoidHom =
      MulAut.conj (1 : (towerPairProj l a).ker) • (Subgroup.zpowers (c0 i)).topologicalClosure := by
    rw [map_one, one_smul]
    exact h0
  obtain ⟨y, hy⟩ := exists_map_twStab_eq_conj_smul (towerBase_ratFunc l hl hl0) (deckEquivTowerPairKer l a) _ h0' hcm
  refine ⟨W₁, by rw [singleton_lineCuspPlace]; exact hW₁, y, ?_⟩
  rw [← hy, ← h12, Subgroup.map_map]
  rfl

end HR
end G
end PadicSections
