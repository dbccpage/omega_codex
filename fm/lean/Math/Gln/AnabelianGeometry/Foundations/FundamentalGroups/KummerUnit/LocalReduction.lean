import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B

section Two
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem isOpen_partnerSubgroup (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) : IsOpen ((partnerSubgroup₂ al H : Subgroup _) : Set (fullTowerGaloisGroup k' L' A' l)) := by
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem mem_placeStabilizer_iff_of_matchesPlaces {al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l}
    {be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l} (hB : matchesPlacesByInertia al be) (W : fullTowerPlace k L A l)
    (g : fullTowerGaloisGroup k L A l) : al g ∈ twStab (be W) ↔ g ∈ twStab W := by
  rw [← hB.1 W]
  constructor
  · intro h
    obtain ⟨g₀, hg₀, he⟩ := Subgroup.mem_map.1 h
    have : g₀ = g := al.injective he
    exact this ▸ hg₀
  · intro h
    exact Subgroup.mem_map_of_mem _ h

theorem mul_ne_self_of_ne_one_of_ne_zero {F : Type} [Field F] {w y : F} (hw : w ≠ 1) (hy : y ≠ 0) : w * y ≠ y := by
  intro h
  apply hw
  have : (w - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hy

theorem root_ne_zero_of_pow_prime_eq {F : Type} [Field F] {l : ℕ} (hl : l.Prime) {y c : F} (hy : y ^ l = c)
    (hc : c ≠ 0) : y ≠ 0 := by
  rintro rfl; apply hc; rw [← hy, zero_pow hl.ne_zero]

theorem isPrimitiveRoot_proLTowerConstant_one {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) : IsPrimitiveRoot (proLTowerConstant k L A l (z 1)) l := by
  have h1 : IsPrimitiveRoot (z 1) l := by simpa using (hz 1).1
  exact h1.map_of_injective (f := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)) (RingHom.injective _)

theorem dvd_order_iff_of_kummerPair (hRo : TowerClosedUnderLthRoots) (hMo : StabilizerMovesRootOfOrderCoprime) (hFi : OrderCoprimeOfStabilizerMovesRoot) {p : ℕ}
    {al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l} {z : ℕ → k} {z' : ℕ → k'}
    {be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l} (hP : towerPairHypotheses p l k L A k' L' A' al)
    (hK : TowerKummerRelationProps al z z') (hB : matchesPlacesByInertia al be) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (W : fullTowerPlace k L A l) (V : layerPlace H)
    (V' : layerPlace (partnerSubgroup₂ al H)) (t : fixedLayer H) (t' : fixedLayer (partnerSubgroup₂ al H)) (f : fixedLayer H)
    (f' : fixedLayer (partnerSubgroup₂ al H)) (hR : TowerKummerRelation al z z' H 1 f f') (m m' : ℤ) (hV : liesOverLayerPlace H W V)
    (hV' : liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V') (ht : IsUnif V t) (ht' : IsUnif V' t')
    (hm : V.1.valuation f = V.1.valuation t ^ m) (hm' : V'.1.valuation f' = V'.1.valuation t' ^ m') :
    (l : ℤ) ∣ m ↔ (l : ℤ) ∣ m' := by
  obtain ⟨hp, hl, hlp, hS, hS', -, -⟩ := hP
  have hpo := isOpen_partnerSubgroup al H hH
  have hζ := isPrimitiveRoot_proLTowerConstant_one (L := L) (A := A) hK.1
  have hζ' := isPrimitiveRoot_proLTowerConstant_one (L := L') (A := A') hK.2.1
  obtain ⟨hf0, hf0', hKu⟩ := hR
  have hf0s : f ≠ 0 := fun h => hf0 (by rw [h]; rfl)
  have hf0s' : f' ≠ 0 := fun h => hf0' (by rw [h]; rfl)
  have hfix : ∀ g ∈ H, g (f : maximalProLExtension k L A l) = f := fun g hg =>
    (IntermediateField.mem_fixedField_iff _ _).1 f.2 g hg
  obtain ⟨y, hy⟩ := hRo p l k L A hp hl hlp hS (f : maximalProLExtension k L A l)
  obtain ⟨y', hy'⟩ := hRo p l k' L' A' hp hl hlp hS' (f' : maximalProLExtension k' L' A' l)
  have hy1 : y ^ (l ^ 1) = f := by rw [pow_one]; exact hy
  have hy1' : y' ^ (l ^ 1) = f' := by rw [pow_one]; exact hy'
  rw [← not_iff_not]
  constructor
  · intro hnm
    obtain ⟨g, hgH, hgW, hgy⟩ := hMo p l k L A hp hl hlp hS H hH W V t f y m hV ht hf0s hy hm hnm
    obtain ⟨i, hi⟩ := exists_map_root_eq_primitiveRoot_pow_mul hl hζ g.toRingEquiv hy hf0 (hfix g hgH)
    have hi' : g y = proLTowerConstant k L A l (z 1) ^ i * y := hi
    have h' := hKu g hgH y y' hy1 hy1' i hi'
    have hzi : ¬ l ∣ i := fun hd => hgy (by rw [hi', (hζ.pow_eq_one_iff_dvd i).2 hd, one_mul])
    have hmove : al g y' ≠ y' := by
      rw [h']
      exact mul_ne_self_of_ne_one_of_ne_zero (fun h1 => hzi ((hζ'.pow_eq_one_iff_dvd i).1 h1))
        (root_ne_zero_of_pow_prime_eq hl hy' hf0')
    exact hFi p l k' L' A' hp hl hlp hS' (partnerSubgroup₂ al H) hpo (be W) V' t' f' y' m' hV' ht' hf0s'
      hy' hm' (al g) (Subgroup.mem_map_of_mem _ hgH) ((mem_placeStabilizer_iff_of_matchesPlaces hB W g).2 hgW) hmove
  · intro hnm'
    obtain ⟨g', hg'H, hg'W, hg'y⟩ :=
      hMo p l k' L' A' hp hl hlp hS' (partnerSubgroup₂ al H) hpo (be W) V' t' f' y' m' hV' ht' hf0s' hy' hm' hnm'
    obtain ⟨g, hgH, rfl⟩ := Subgroup.mem_map.1 hg'H
    have hgW : g ∈ twStab W := (mem_placeStabilizer_iff_of_matchesPlaces hB W g).1 hg'W
    obtain ⟨i, hi⟩ := exists_map_root_eq_primitiveRoot_pow_mul hl hζ g.toRingEquiv hy hf0 (hfix g hgH)
    have hi' : g y = proLTowerConstant k L A l (z 1) ^ i * y := hi
    have h' := hKu g hgH y y' hy1 hy1' i hi'
    have hzi : ¬ l ∣ i := fun hd => hg'y (by
      show al g y' = y'
      rw [h', (hζ'.pow_eq_one_iff_dvd i).2 hd, one_mul])
    have hmove : g y ≠ y := by
      rw [hi']
      exact mul_ne_self_of_ne_one_of_ne_zero (fun h1 => hzi ((hζ.pow_eq_one_iff_dvd i).1 h1)) (root_ne_zero_of_pow_prime_eq hl hy hf0)
    exact hFi p l k L A hp hl hlp hS H hH W V t f y m hV ht hf0s hy hm g hgH hgW hmove

end Two


theorem valuation_mul_pow_eq_zpow_add {F : Type} [Field F] (V : ValuationSubring F) {t f T : F} {m m1 : ℤ}
    (n : ℕ) (hv0 : V.valuation t ≠ 0) (hf : V.valuation f = V.valuation t ^ m)
    (hT : V.valuation T = V.valuation t ^ m1) :
    V.valuation (f * T ^ n) = V.valuation t ^ (m + (n : ℤ) * m1) := by
  rw [map_mul, map_pow, hf, hT, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv0]
  congr 1; ring

section Three
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem kummerPair_orders_of_uniformizer (hRo : TowerClosedUnderLthRoots) (hMo : StabilizerMovesRootOfOrderCoprime) (hFi : OrderCoprimeOfStabilizerMovesRoot) {p : ℕ}
    {al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l} {z : ℕ → k} {z' : ℕ → k'}
    {be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l} (hP : towerPairHypotheses p l k L A k' L' A' al)
    (hK : TowerKummerRelationProps al z z') (hB : matchesPlacesByInertia al be) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (W : fullTowerPlace k L A l) (V : layerPlace H)
    (V' : layerPlace (partnerSubgroup₂ al H)) (t : fixedLayer H) (t' : fixedLayer (partnerSubgroup₂ al H)) (T : fixedLayer (partnerSubgroup₂ al H))
    (hV : liesOverLayerPlace H W V) (hV' : liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V') (ht : IsUnif V t)
    (ht' : IsUnif V' t') (hv0 : V.1.valuation t ≠ 0) (hv0' : V'.1.valuation t' ≠ 0)
    (hK1 : TowerKummerRelation al z z' H 1 t T) (m1 : ℤ) (hm1 : V'.1.valuation T = V'.1.valuation t' ^ m1)
    (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)) (hR : TowerKummerRelation al z z' H 1 f f') (m m' : ℤ)
    (hm : V.1.valuation f = V.1.valuation t ^ m) (hm' : V'.1.valuation f' = V'.1.valuation t' ^ m') :
    (m' : ZMod l) = (m1 : ZMod l) * m := by
  have hl := hP.2.1
  have hl0 : (0 : ℤ) < l := by exact_mod_cast hl.pos
  have habs : m ≤ (m.natAbs : ℤ) := Int.le_natAbs
  have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast hl.one_lt.le
  have hr0 : 1 ≤ ((m.natAbs : ℤ) + 1) * l - m := by nlinarith
  obtain ⟨n, hnz⟩ : ∃ n : ℕ, (n : ℤ) = ((m.natAbs : ℤ) + 1) * l - m :=
    ⟨(((m.natAbs : ℤ) + 1) * l - m).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn1 : 1 ≤ n := by omega
  have hmul := (hK.2.2 H hH 1).2.2.1
  have hpow : ∀ j : ℕ, 1 ≤ j →
      TowerKummerRelation al z z' H 1 ((t : maximalProLExtension k L A l) ^ j) ((T : maximalProLExtension k' L' A' l) ^ j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simpa using hK1
    | succ j hj ih =>
      rw [pow_succ, pow_succ]
      exact hmul _ (pow_mem t.2 j) _ t.2 _ (pow_mem T.2 j) _ T.2 ih hK1
  have hP2 : TowerKummerRelation al z z' H 1 ((f * t ^ n : fixedLayer H) : maximalProLExtension k L A l)
      ((f' * T ^ n : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) :=
    hmul _ f.2 _ (pow_mem t.2 n) _ f'.2 _ (pow_mem T.2 n) hR (hpow n hn1)
  have hO : V.1.valuation (f * t ^ n) = V.1.valuation t ^ (m + (n : ℤ) * 1) :=
    valuation_mul_pow_eq_zpow_add V.1 n hv0 hm (zpow_one _).symm
  have hO' : V'.1.valuation (f' * T ^ n) = V'.1.valuation t' ^ (m' + (n : ℤ) * m1) :=
    valuation_mul_pow_eq_zpow_add V'.1 n hv0' hm' hm1
  have hI := dvd_order_iff_of_kummerPair hRo hMo hFi hP hK hB H hH W V V' t t' (f * t ^ n) (f' * T ^ n) hP2
    _ _ hV hV' ht ht' hO hO'
  have hd1 : (l : ℤ) ∣ m + (n : ℤ) * 1 := by
    refine ⟨(m.natAbs : ℤ) + 1, ?_⟩
    rw [hnz]; ring
  have hd2 := hI.1 hd1
  have e1 : ((m' + (n : ℤ) * m1 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 hd2
  have e2 : ((m + (n : ℤ) * 1 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 hd1
  push_cast at e1 e2
  linear_combination e1 - (m1 : ZMod l) * e2

end Three

theorem localUnitExists_of (hRo : TowerClosedUnderLthRoots) (hMo : StabilizerMovesRootOfOrderCoprime) (hFi : OrderCoprimeOfStabilizerMovesRoot) (hOr : LayerFunctionHasOrder)
    (hUn : UniformizerNeZero) : LocalUnitExists := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP hK hB H hH W
  classical
  by_cases hex : ∃ (V : layerPlace H) (V' : layerPlace (partnerSubgroup₂ al H)) (t : fixedLayer H) (t' : fixedLayer (partnerSubgroup₂ al H)),
      liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V' ∧ IsUnif V t ∧ IsUnif V' t'
  swap
  · refine ⟨1, ?_⟩
    intro f f' hR V V' t t' m m' hV hV' ht ht' _ _
    exact absurd ⟨V, V', t, t', hV, hV', ht, ht'⟩ hex
  obtain ⟨V₀, V₀', t₀, t₀', hV₀, hV₀', ht₀, ht₀'⟩ := hex
  have hP' := hP
  obtain ⟨hp, hl, hlp, hS, hS', -, -⟩ := hP'
  have hpo := isOpen_partnerSubgroup al H hH
  have ht0 : t₀ ≠ 0 := hUn _ _ V₀ t₀ ht₀
  have ht0' : t₀' ≠ 0 := hUn _ _ V₀' t₀' ht₀'
  have ht0M : (t₀ : maximalProLExtension k L A l) ≠ 0 := fun h => ht0 (Subtype.ext h)
  obtain ⟨tt, htt, hK1⟩ := (hK.2.2 H hH 1).1 (t₀ : maximalProLExtension k L A l) t₀.2 ht0M
  obtain ⟨T, hTt⟩ : ∃ T : fixedLayer (partnerSubgroup₂ al H), (T : maximalProLExtension k' L' A' l) = tt := ⟨⟨tt, htt⟩, rfl⟩
  subst hTt
  have hK1' : TowerKummerRelation al z z' H 1 t₀ T := hK1
  have hT0 : T ≠ 0 := fun h => hK1.2.1 (by rw [h]; rfl)
  obtain ⟨m1, hm1⟩ := hOr p l k' L' A' hp hl hlp hS' (partnerSubgroup₂ al H) hpo V₀' t₀' T ht₀' hT0
  have hord1 : V₀.1.valuation t₀ = V₀.1.valuation t₀ ^ (1 : ℤ) := (zpow_one _).symm
  have hnd : ¬ (l : ℤ) ∣ m1 := by
    rw [← dvd_order_iff_of_kummerPair hRo hMo hFi hP hK hB H hH W V₀ V₀' t₀ t₀' t₀ T hK1' 1 m1 hV₀ hV₀'
      ht₀ ht₀' hord1 hm1]
    intro h
    have := Int.le_of_dvd one_pos h
    have h2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
    omega
  have : Fact l.Prime := ⟨hl⟩
  have hu0 : (m1 : ZMod l) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨Units.mk0 _ hu0, ?_⟩
  intro f f' hR V V' t t' m m' hV hV' ht ht' hm hm'
  have hVe : V = V₀ := Subtype.ext (hV.symm.trans hV₀)
  have hVe' : V' = V₀' := Subtype.ext (hV'.symm.trans hV₀')
  subst hVe hVe'
  have htv : V.1.valuation t = V.1.valuation t₀ := le_antisymm (ht₀.2 _ ht.1) (ht.2 _ ht₀.1)
  have htv' : V'.1.valuation t' = V'.1.valuation t₀' := le_antisymm (ht₀'.2 _ ht'.1) (ht'.2 _ ht₀'.1)
  rw [htv] at hm
  rw [htv'] at hm'
  have hv0 : V.1.valuation t₀ ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hv0' : V'.1.valuation t₀' ≠ 0 := (Valuation.ne_zero_iff _).2 ht0'
  have h := kummerPair_orders_of_uniformizer hRo hMo hFi hP hK hB H hH W V V' t₀ t₀' T hV hV' ht₀ ht₀' hv0 hv0'
    hK1' m1 hm1 f f' hR m m' hm hm'
  simpa only [Units.val_mk0] using h

end G
end PadicSections

end
