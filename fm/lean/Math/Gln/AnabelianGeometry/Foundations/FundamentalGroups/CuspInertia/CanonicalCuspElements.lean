import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.CuspsAndInertia

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR B

def ExistsCanonicalCuspElements : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l n : ℕ) (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K))
    (ze : ℕ → HE.Cl K), l.Prime → PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze →
    ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 ∧ Canon0 l hn a ze c0

namespace CanonicalCuspElements

theorem gen {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} (hl : l.Prime)
    (hl0 : (l : HE.Cl K) ≠ 0) (ze : ℕ → HE.Cl K) (hze : IsCompatiblePrimitiveRootsOfUnity l ze)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    ∃ σ : MarkedLineGaloisGroup l a, twStab W = (Subgroup.zpowers σ).topologicalClosure ∧
      ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b) W σ := by
  have hb : twBase (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l :=
    towerBase_ratFunc l hl hl0
  have h := canonical_inertia_generators (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
    (ptS a) hb ze hze W
  obtain ⟨si, hsi, -⟩ := h.1
  refine ⟨si, h.2 si hsi, fun b => ⟨hsi.1, fun V hV t ht m y hy hv => hsi.2 V hV t ht b m y hy hv⟩⟩

end CanonicalCuspElements

theorem exists_canonical_cusp_elements : ExistsCanonicalCuspElements := by
  intro K _ _ l n hn a ze hl _ _ hze
  have : CharZero (HE.Cl K) := charZero_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact hl.ne_zero
  choose W hW using exists_towerPlace_over_point (K := K) l a
  choose σ hσ hcan using fun i => CanonicalCuspElements.gen (a := a) hl hl0 ze hze (W i)
  let m : MarkedLineGaloisGroup l a ≃* (towerPairProj l a).ker := MulEquiv.ofBijective _ (deckToTowerPairKer_bijective l a)
  let h : MarkedLineGaloisGroup l a ≃ₜ (towerPairProj l a).ker :=
    m.toEquiv.toHomeomorphOfContinuousOpen (continuous_deckToTowerPairKer l a) (isOpenMap_deckToTowerPairKer l a)
  refine ⟨fun i => deckToTowerPairKer l a (σ i), fun i => ⟨W i, hW i, ?_⟩, W ⟨0, by omega⟩, hW _, fun b => ?_⟩
  · rw [hσ i]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
      ← MonoidHom.map_zpowers, Subgroup.coe_map]
    exact h.image_closure _
  · have he : (deckEquivTowerPairKer l a).symm (deckToTowerPairKer l a (σ ⟨0, by omega⟩)) = σ ⟨0, by omega⟩ := by
      rw [← deckEquivTowerPairKer_apply, ContinuousMulEquiv.symm_apply_apply]
    rw [he]
    exact hcan _ b

end G
end PadicSections
