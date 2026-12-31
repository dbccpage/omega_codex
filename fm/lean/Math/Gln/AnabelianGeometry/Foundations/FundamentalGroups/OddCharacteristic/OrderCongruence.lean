import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerRelationBasic

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def PlaceRestrictionToLayerNeTop : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l),
      W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤

def KummerStepUnramifiedOrder : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : fixedLayer H) (w : maximalProLExtension k L A l), w ^ l = (f : maximalProLExtension k L A l) → ∀ (W : fullTowerPlace k L A l) (m₀ : ℤ),
      HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f ((l : ℤ) * m₀) →
      HasOrderAtValuationSubring (W.1.comap (fixedLayer (stabilizerIn₂ H w)).val.toRingHom)
        (⟨w, mem_fixedField_stabilizer H w⟩ : fixedLayer (stabilizerIn₂ H w)) m₀

def PrimeKummerStepPartner : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    towerPairHypotheses p l k L A k' L' A' al → isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l), TowerKummerRelation al z z' H 1 f f' →
    ∀ (w : maximalProLExtension k L A l) (w' : maximalProLExtension k' L' A' l), w ^ l = f → w' ^ l = f' →
      fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H w)) = fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) w')

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem algebraMap_layerConstant_mem_comap (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l) (c : fullTowerLayerConstants (fixedLayer H)) :
    algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈ W.1.comap (fixedLayer H).val.toRingHom := by
  obtain ⟨c0, hc0⟩ := c.2
  show ((c : fixedLayer H) : maximalProLExtension k L A l) ∈ W.1
  rw [← hc0]
  exact W.2.2 c0

def layerPlaceBelow (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l)
    (hW : W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤) : layerPlace H :=
  ⟨W.1.comap (fixedLayer H).val.toRingHom, algebraMap_layerConstant_mem_comap H W, hW⟩

theorem hasOrderAtValuation_congr_layer {E₁ E₂ : IntermediateField L (maximalProLExtension k L A l)} (h : E₁ = E₂) (W : fullTowerPlace k L A l)
    (x : maximalProLExtension k L A l) (h₁ : x ∈ E₁) (h₂ : x ∈ E₂) (m : ℤ)
    (hs : HasOrderAtValuationSubring (W.1.comap E₁.val.toRingHom) (⟨x, h₁⟩ : E₁) m) :
    HasOrderAtValuationSubring (W.1.comap E₂.val.toRingHom) (⟨x, h₂⟩ : E₂) m := by
  subst h
  exact hs

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem dvd_order_iff_partner {p : ℕ} (hNe : PlaceRestrictionToLayerNeTop) (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (h : towerPairHypotheses p l k L A k' L' A' al) (hK : TowerKummerRelationProps al z z') (hA : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (a : ℕ) (ha : 1 ≤ a)
    (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)) (hR : TowerKummerRelation al z z' H a f f') (W : fullTowerPlace k L A l)
    (m m' : ℤ) (hm : HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f m)
    (hm' : HasOrderAtValuationSubring ((be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) f' m') :
    ((l : ℤ) ∣ m ↔ (l : ℤ) ∣ m') := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have : NeZero l := ⟨hl.ne_zero⟩
  have hd : ∀ a f f', TowerKummerRelation al z z' H (a + 1) f f' → TowerKummerRelation al z z' H a f f' :=
    fun a => (hK.2.2 H hHo a).2.2.2.2.1
  have h1 := towerKummerRelation_level_one al z z' H hd a ha _ _ hR
  obtain ⟨u, hu⟩ := hA.2.2 H hHo
  obtain ⟨t, ht1, ht2, hft⟩ := hm
  obtain ⟨t', ht1', ht2', hft'⟩ := hm'
  have he := hu f f' h1 W (layerPlaceBelow H W (hNe p l k L A hp hl hlp hs H W))
    (layerPlaceBelow (partnerSubgroup₂ al H) (be W) (hNe p l k' L' A' hp hl hlp hs' _ (be W))) t t' m m' rfl rfl
    ⟨ht1, ht2⟩ ⟨ht1', ht2'⟩ hft hft'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, he]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (Units.mul_right_eq_zero u).1 h⟩


theorem pow_dvd_order_iff_partner {p : ℕ} (hNe : PlaceRestrictionToLayerNeTop) (hUnr : KummerStepUnramifiedOrder) (hDv : TowerHasPrimePowerRoots) (hSt : KummerStepLayer)
    (hPL : PrimeKummerStepPartner) (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (h : towerPairHypotheses p l k L A k' L' A' al) (hK : TowerKummerRelationProps al z z') (hA : TowerPlaceMatchingProps al z z' be) (j : ℕ) :
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ a, j ≤ a →
      ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)),
        TowerKummerRelation al z z' H a f f' → ∀ W : fullTowerPlace k L A l, ∀ m m' : ℤ,
          HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f m →
          HasOrderAtValuationSubring ((be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) f' m' →
              ((((l ^ j : ℕ) : ℤ) ∣ m) ↔ (((l ^ j : ℕ) : ℤ) ∣ m')) := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro H hHo a ha f f' hR W m m' hm hm'
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb := dvd_order_iff_partner hNe al z z' be h hK hA H hHo (b + 1) (by omega) f f' hR W m m' hm hm'
    have hdl : (l : ℤ) ∣ ((l ^ (j + 1) : ℕ) : ℤ) := by
      rw [pow_succ, Nat.cast_mul]; exact dvd_mul_left _ _
    by_cases hlm : (l : ℤ) ∣ m
    swap
    · have hlm' : ¬ (l : ℤ) ∣ m' := fun h => hlm (hb.2 h)
      exact iff_of_false (fun h => hlm (hdl.trans h)) (fun h => hlm' (hdl.trans h))
    obtain ⟨m₀', hm₀'⟩ := hb.1 hlm
    obtain ⟨m₀, rfl⟩ := hlm
    subst hm₀'
    have key : ∀ x : ℤ, (((l ^ (j + 1) : ℕ) : ℤ) ∣ (l : ℤ) * x ↔ ((l ^ j : ℕ) : ℤ) ∣ x) := by
      intro x
      rw [pow_succ, Nat.cast_mul, mul_comm, mul_dvd_mul_iff_left hl0]
    rw [key, key]
    have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
    obtain ⟨y, hy⟩ := hDv p l k L A hp hl hlp hs (f : maximalProLExtension k L A l) (b + 1)
    obtain ⟨y', hy'⟩ := hDv p l k' L' A' hp hl hlp hs' (f' : maximalProLExtension k' L' A' l) (b + 1)
    have hR₁ := towerKummerRelation_stabilizer_pow al z z' hK.1 hK.2.1 hl H b _ _ hR y y' hy hy'
    have hd : ∀ a f f', TowerKummerRelation al z z' H (a + 1) f f' → TowerKummerRelation al z z' H a f f' :=
      fun a => (hK.2.2 H hHo a).2.2.2.2.1
    have hR1 := towerKummerRelation_level_one al z z' H hd (b + 1) (by omega) _ _ hR
    have hw : (y ^ (l ^ b)) ^ l = (f : maximalProLExtension k L A l) := by rw [← pow_mul, ← pow_succ, hy]
    have hw' : (y' ^ (l ^ b)) ^ l = (f' : maximalProLExtension k' L' A' l) := by rw [← pow_mul, ← pow_succ, hy']
    have hpart := hPL p l k L A k' L' A' al z z' h hK.1 hK.2.1 H hHo f f' hR1
      (y ^ (l ^ b)) (y' ^ (l ^ b)) hw hw'
    have hs2 := hUnr p l k L A hp hl hlp hs H hHo f (y ^ (l ^ b)) hw W m₀ hm
    have hs1' := hUnr p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' f' (y' ^ (l ^ b)) hw' (be W)
      m₀' hm'
    have hwm' : y' ^ (l ^ b) ∈ fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H (y ^ (l ^ b)))) :=
      hpart ▸ mem_fixedField_stabilizer _ _
    have hs1 := hasOrderAtValuation_congr_layer hpart.symm (be W) _ (mem_fixedField_stabilizer _ _) hwm' m₀' hs1'
    have hop := (hSt p l k L A hp hl hlp hs H hHo 1 (y ^ (l ^ b)) f (by rw [pow_one]; exact hw)).1
    exact ih (stabilizerIn₂ H (y ^ (l ^ b))) hop b (by omega)
      ⟨_, mem_fixedField_stabilizer H _⟩ ⟨_, hwm'⟩ hR₁ W m₀ m₀' hs2 hs1

end

end G
end PadicSections

end
