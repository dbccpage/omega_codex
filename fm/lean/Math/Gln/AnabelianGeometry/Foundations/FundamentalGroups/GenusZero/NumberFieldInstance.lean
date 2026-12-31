import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

instance towerPairGroup_isTopologicalGroup {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    IsTopologicalGroup (TowerAutPairGroup l a) := isTopologicalGroup_towerAutPairGroup l a

def GaloisLiftsToTower : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → Fixed a →
    Function.Surjective (towerPairProj l a)

def GoodPlaceFrobeniusData (l : ℕ) {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K))
    (ze : ℕ → HE.Cl K) (c : Fin n → (towerPairProj l a).ker) (u : ValuationSubring (HE.Cl K)) : Prop :=
  (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (abar u a i) = abar u a i) ∧
  ∃ al : MarkedLineGaloisGroup l (abar u a) ≃ₜ* (towerPairProj l a).ker, Mark _ c l (abar u a) al ∧
    (∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a ⟨0, by omega⟩) Wb ∧
      ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (resOr u (ze b)) Wb (al.symm (c ⟨0, by omega⟩))) ∧
    ∀ g : HE.GK K, HE.FrobAt g u → ∃ e : TowerAutPairGroup l a, towerPairProj l a e = g ∧
      ∃ ph : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a), FixesLineCoordinate l (abar u a) ph ∧
        ActsAsPowOnConstants l (abar u a) (GenusZeroNumberField.nrm u) ph ∧ Rel _ l (abar u a) ph al e

def GenusZeroNumberFieldInstance : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a → ∀ ze : ℕ → HE.Cl K, IsCompatiblePrimitiveRootsOfUnity l ze →
    Function.Surjective (towerPairProj l a) ∧
    ∃ c : Fin n → (towerPairProj l a).ker, GenusZeroNumberField.Keeps (towerPairProj l a) c ∧
      (∃ al : MarkedLineGaloisGroup l a ≃ₜ* (towerPairProj l a).ker, Mark _ c l a al) ∧
      ∃ S : Set (ValuationSubring K), S.Finite ∧ InertiaInnerOutside (towerPairProj l a) S ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
        ∃ p : ℕ, Good p l u a ∧ GoodPlaceFrobeniusData l hn a ze c u

namespace GenusZeroSpecialisation

def Canon0 (l : ℕ) {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K))
    (ze : ℕ → HE.Cl K) (c : Fin n → (towerPairProj l a).ker) : Prop :=
  ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    Over l a (a ⟨0, by omega⟩) W ∧ ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b) W ((deckEquivTowerPairKer l a).symm (c ⟨0, by omega⟩))

structure InstLeaves : Prop where
  surj : GaloisLiftsToTower
  numberFieldCompatibility : ∀ (K : Type) [Field K] [NumberField K] (l n : ℕ) (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K))
    (ze : ℕ → HE.Cl K), l.Prime → PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze →
    ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 ∧ Canon0 l hn a ze c0
  keeps : ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (c0 : Fin n → (towerPairProj l a).ker),
    l.Prime → Fixed a → CuspsGenerateInertia l a c0 → GenusZeroNumberField.Keeps (towerPairProj l a) c0
  good : ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)),
    PtNorm a → Fixed a → ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ p : ℕ, Good p l u a
  inn : ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)),
    PtNorm a → Fixed a → ∃ S : Set (ValuationSubring K), S.Finite ∧ InertiaInnerOutside (towerPairProj l a) S
  atU : ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)) (ze : ℕ → HE.Cl K) (c0 : Fin n → (towerPairProj l a).ker),
    PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze → CuspsGenerateInertia l a c0 → Canon0 l hn a ze c0 →
    ∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → GoodPlaceFrobeniusData l hn a ze c0 u

theorem inertiaInnerOutside_mono {K : Type} [Field K] {E : Type} [Group E] (π : E →* HE.GK K)
    {S T : Set (ValuationSubring K)} (h : InertiaInnerOutside π S) (hST : S ⊆ T) : InertiaInnerOutside π T :=
  fun s hs hb e he => h s hs (fun hm => hb (hST hm)) e he

end GenusZeroSpecialisation

set_option maxHeartbeats 1000000 in
theorem genusZeroNumberFieldInstance_of (h : GenusZeroSpecialisation.InstLeaves) : GenusZeroNumberFieldInstance := by
  intro l n hl hn K _ _ a ha hf ze hze
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact hl.ne_zero
  obtain ⟨c0, hc0, hcan⟩ := h.numberFieldCompatibility K l n hn a ze hl ha hf hze
  obtain ⟨S1, hS1, hg⟩ := h.good l n hl K a ha hf
  obtain ⟨S2, hS2, hi⟩ := h.inn l n hl hn K a ha hf
  refine ⟨h.surj K l n a hl hf, c0, h.keeps K l n a c0 hl hf hc0, ?_, S1 ∪ S2, hS1.union hS2,
    GenusZeroSpecialisation.inertiaInnerOutside_mono _ hi Set.subset_union_right, fun u hu hb => ?_⟩
  · refine ⟨deckEquivTowerPairKer l a, fun i => ?_⟩
    obtain ⟨W, hW, hst⟩ := hc0 i
    refine ⟨W, hW, 1, ?_⟩
    have hJ : (deckEquivTowerPairKer l a).toMulEquiv.toMonoidHom = deckToTowerPairKer l a := MonoidHom.ext fun _ => rfl
    rw [map_one, one_smul, hJ]
    exact hst
  · obtain ⟨p, hp⟩ := hg u hu (fun hm => hb (Or.inl hm))
    exact ⟨p, hp, h.atU l n hl hn K a ze c0 ha hf hze hc0 hcan p u hp⟩

end G
end PadicSections
