import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.OrderCongruence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerPlaces
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TwistedRelationProperties
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.CoprimeExponent
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem placeRestrictionToLayerNeTop_holds : PlaceRestrictionToLayerNeTop := by
  intro p l k L A _ _ _ _ _ _ _ _ hs H W
  exact (comap_place_contains_constants_ne_top hs.2.2.2.2.1 H W).2

theorem single_sub_single_principal_mod (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (hP : PicHyp k F) (N : ℕ) (hN1 : 1 ≤ N)
    (x x₀ : HPlace k F) : ∃ (f : F) (D E : HDiv k F), f ≠ 0 ∧ IsDivOf k F f D ∧
      D = Finsupp.single x 1 - Finsupp.single x₀ 1 + (N : ℤ) • E := by
  set X : HDiv k F := Finsupp.single x 1 - Finsupp.single x₀ 1 with hXdef
  have hX : X ∈ DegreeZeroDivisors k F := by
    show HDiv.deg X = 0
    rw [divisor_deg_eq_sum k F hF, hXdef, Finsupp.sum_sub_index (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]
  obtain ⟨y, hy⟩ := hP.div N hN1 (QuotientAddGroup.mk ⟨X, hX⟩)
  induction y using QuotientAddGroup.induction_on with
  | H Y =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨f, hf, hD⟩ := hy
    refine ⟨f, _, -(Y : HDiv k F), hf, hD, ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
    rw [smul_neg, ← natCast_zsmul]
    abel

theorem fixedLayer_single_sub_single_principal_mod (hLev : LayerFieldHypotheses) (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hs : fullTowerHypotheses p l k L A)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (k₀ : Type) [Field k₀]
    [Algebra k₀ (fixedLayer H)] (hk : isOntoLayerConstants H k₀) :
      (∀ f : fixedLayer H, f ≠ 0 → ∃ D, IsDivOf k₀ (fixedLayer H) f D) ∧
      (∀ f (D E : HDiv k₀ (fixedLayer H)), IsDivOf k₀ (fixedLayer H) f D → IsDivOf k₀ (fixedLayer H) f E → D = E) ∧
      (∀ f D, f ≠ 0 → IsDivOf k₀ (fixedLayer H) f D → D.sum (fun _ m => m) = 0) ∧
      (∀ (a : ℕ) (x x₀ : HPlace k₀ (fixedLayer H)), ∃ (f : fixedLayer H) (D E : HDiv k₀ (fixedLayer H)),
        f ≠ 0 ∧ IsDivOf k₀ (fixedLayer H) f D ∧
          D = Finsupp.single x 1 - Finsupp.single x₀ 1 + ((l ^ a : ℕ) : ℤ) • E) := by
  obtain ⟨hac, -, hPic, hF⟩ := hLev p l k L A hp hl hlp hs H hHo k₀ hk
  have : IsAlgClosed k₀ := hac
  refine ⟨fun f hf => (PadicSections.V.CBaseT_base k₀ _ hF).2.2.1 f hf,
    fun f D E hD hE => isDivOf_unique_of_isAlgClosed k₀ _ hF f D E hD hE, fun f D hf hD => ?_,
    fun a x x₀ => single_sub_single_principal_mod k₀ _ hF hPic (l ^ a) (Nat.one_le_pow _ _ hl.pos) x x₀⟩
  rw [← divisor_deg_eq_sum k₀ _ hF]
  exact PadicSections.K.deg_principal_eq_zero k₀ _ hF D ⟨f, hf, hD⟩

def placeOverLayerConstants {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (H : Subgroup (fullTowerGaloisGroup k L A l)) {k₀ : Type} [Field k₀] [Algebra k₀ (fixedLayer H)]
    (hk : isOntoLayerConstants H k₀) (P : HPlace k₀ (fixedLayer H)) : layerPlace H :=
  ⟨P.1, fun c => by
    obtain ⟨x, hx⟩ := (hk (algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c)).2 c.2
    rw [← hx]; exact P.2.1 x, P.2.2⟩

def PrimeKummerStepPartnerOnLayer : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    towerPairHypotheses p l k L A k' L' A' al → isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)),
      TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l) →
    ∀ (w : maximalProLExtension k L A l) (w' : maximalProLExtension k' L' A' l), w ^ l = (f : maximalProLExtension k L A l) →
      w' ^ l = (f' : maximalProLExtension k' L' A' l) →
      fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H w)) = fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) w')

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem prime_pow_dvd_order_iff_partner {p : ℕ} (hNe : PlaceRestrictionToLayerNeTop) (hUnr : KummerStepUnramifiedOrder) (hDv : TowerHasPrimePowerRoots) (hSt : KummerStepLayer)
    (hPL : PrimeKummerStepPartnerOnLayer) (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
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



theorem kummerExponent_supp (hLev : LayerFieldHypotheses) (hSu : LayerPlaceLiesUnder) (hUnr : KummerStepUnramifiedOrder) (hDv : TowerHasPrimePowerRoots)
    (hSt : KummerStepLayer) (hPL : PrimeKummerStepPartnerOnLayer) {p : ℕ} (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (h : towerPairHypotheses p l k L A k' L' A' al) (hK : TowerKummerRelationProps al z z') (hA : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
    [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))]
    (hk : isOntoLayerConstants H k₀) (hk' : isOntoLayerConstants (partnerSubgroup₂ al H) k₀')
    (β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)))
    (hβ : ∀ (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)), liesOverLayerPlaceOfConstants H W P →
      liesOverLayerPlaceOfConstants (partnerSubgroup₂ al H) (be W) (β P))
    (a j : ℕ) (hj : j ≤ a) (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H))
    (hR : TowerKummerRelation al z z' H a (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l))
    (D : HDiv k₀ (fixedLayer H)) (D' : HDiv k₀' (fixedLayer (partnerSubgroup₂ al H))) (P : HPlace k₀ (fixedLayer H))
    (hD : IsDivOf k₀ (fixedLayer H) f D) (hD' : IsDivOf k₀' (fixedLayer (partnerSubgroup₂ al H)) f' D') :
    ((((l ^ j : ℕ) : ℤ) ∣ D P) ↔ (((l ^ j : ℕ) : ℤ) ∣ D' (β P))) := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  obtain ⟨W, hW⟩ := hSu p l k L A hp hl hlp hs H hHo (placeOverLayerConstants H hk P)
  have hW' : W.1.comap (fixedLayer H).val.toRingHom = P.1 := hW
  have hβP : (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom = (β P).1 := hβ W P hW'
  have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
  obtain ⟨hac, -, -, hFk⟩ := hLev p l k L A hp hl hlp hs H hHo k₀ hk
  obtain ⟨hac', -, -, hFk'⟩ := hLev p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' k₀' hk'
  have : IsAlgClosed k₀ := hac
  have : IsAlgClosed k₀' := hac'
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hFk).1 P
  obtain ⟨t', ht'⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hFk').1 (β P)
  have hm : HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f (D P) := by
    rw [hW']; exact ⟨t, ht.1, ht.2, hD P t ht⟩
  have hm' : HasOrderAtValuationSubring ((be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) f' (D' (β P)) := by
    rw [hβP]; exact ⟨t', ht'.1, ht'.2, hD' (β P) t' ht'⟩
  exact prime_pow_dvd_order_iff_partner placeRestrictionToLayerNeTop_holds hUnr hDv hSt hPL al z z' be h hK hA j H hHo a hj f f' hR W
    _ _ hm hm'

theorem kummerExponent_base (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (z : ℕ → k) (z' : ℕ → k')
    (hl : l.Prime) (hK : TowerKummerRelationProps al z z') (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) (a u : ℕ) (hu : ¬ (l : ℤ) ∣ u) {k₀ k₀' : Type}
    [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)] [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))]
    (β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)))
    (hdiv : ∀ f f' (D : HDiv k₀ (fixedLayer H)) (D' : HDiv k₀' (fixedLayer (partnerSubgroup₂ al H))),
      poweredKummerRelation al z z' H a u f f' → IsDivOf k₀ (fixedLayer H) f D →
        IsDivOf k₀' (fixedLayer (partnerSubgroup₂ al H)) f' D' →
        ∃ N : HDiv k₀' (fixedLayer (partnerSubgroup₂ al H)), D' = divisorEquivOfPlaceEquiv β D + ((l ^ a : ℕ) : ℤ) • N) :
    IsKummerRelation (l ^ a) β (poweredKummerRelation al z z' H a u) := by
  obtain ⟨hz, hz', hKS⟩ := hK
  obtain ⟨htf, htb, hmulK, hpowK, -, -⟩ := hKS H hHo a
  obtain ⟨hu0, hcop⟩ := ne_zero_and_coprime_pow_of_not_dvd l u a hl hu
  obtain ⟨w, kk, hwu⟩ := exists_mul_eq_one_add_mul_of_coprime (l ^ a) u (pow_pos hl.pos a) hu0 hcop
  have hne : ∀ f f', poweredKummerRelation al z z' H a u f f' → f ≠ 0 ∧ f' ≠ 0 := by
    intro f f' h
    obtain ⟨h1, h2, -⟩ := h
    exact ⟨fun e => by simp [e] at h1, fun e => by simp [e, zero_pow hu0] at h2⟩
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdiv⟩
  · intro f hf
    have hf0 : (f : maximalProLExtension k L A l) ≠ 0 := fun e =>
      hf (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    obtain ⟨f'', hf''m, hR⟩ := htf f f.2 hf0
    have hf''0 : f'' ≠ 0 := hR.2.1
    refine ⟨(⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w, ?_⟩
    show TowerKummerRelation al z z' H a (f : maximalProLExtension k L A l)
      ((((⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w) ^ u :
        fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)
    have e : ((((⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w) ^ u :
        fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) = f'' * (f'' ^ kk) ^ (l ^ a) := by
      rw [← pow_mul, SubmonoidClass.coe_pow]
      show f'' ^ (w * u) = _
      rw [hwu, pow_add, pow_one, ← pow_mul, mul_comm (l ^ a) kk]
    rw [e]
    have h1 := towerKummerRelation_one_pow al z z' hz hz' hl H a
      (f'' ^ kk) (pow_mem hf''m kk) (pow_ne_zero _ hf''0)
    have h2 := hmulK _ f.2 1 (one_mem _) _ hf''m _ (pow_mem (pow_mem hf''m kk) _) hR h1
    rwa [mul_one] at h2
  · intro f' hf'
    have hF0 : ((f' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]
      exact pow_ne_zero _ (fun e => hf' (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm)))
    obtain ⟨f, hfm, hR⟩ := htb _ (f' ^ u).2 hF0
    exact ⟨⟨f, hfm⟩, hR⟩
  · intro f f' g g' h1 h2
    have h3 := hmulK _ f.2 _ g.2 _ (f' ^ u).2 _ (g' ^ u).2 h1 h2
    unfold poweredKummerRelation at *
    rw [mul_pow]
    exact h3
  · intro f f' h
    have h2 := towerKummerRelation_inv al z z' hz hz' hl _ a _ _ h
    unfold poweredKummerRelation
    rw [inv_pow]
    simpa using h2
  · intro f f' c hc h
    have hc0 : (c : maximalProLExtension k L A l) ≠ 0 := fun e =>
      hc (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    have h1 := towerKummerRelation_pow_one al z z' hz hz' hl H a (c : maximalProLExtension k L A l) c.2 hc0
    have h2 := hmulK _ f.2 _ (pow_mem c.2 _) _ (f' ^ u).2 1 (one_mem _) h h1
    unfold poweredKummerRelation
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rwa [mul_one] at h2
  · intro f f' c' hc' h
    have hc0 : ((c' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]
      exact pow_ne_zero _ (fun e => hc' (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm)))
    have h1 := towerKummerRelation_one_pow al z z' hz hz' hl H a _ (c' ^ u).2 hc0
    have h2 := hmulK _ f.2 1 (one_mem _) _ (f' ^ u).2 _ (pow_mem (c' ^ u).2 _) h h1
    unfold poweredKummerRelation
    have e : (f' * c' ^ (l ^ a)) ^ u = f' ^ u * (c' ^ u) ^ (l ^ a) := by ring
    rw [e, MulMemClass.coe_mul, SubmonoidClass.coe_pow (c' ^ u)]
    rwa [mul_one] at h2
  · intro f f' h
    have h0' : f' ≠ 0 := (hne f f' h).2
    have hK4 := hpowK f f.2 _ (f' ^ u).2 h
    rw [exists_pow_eq_subfield_iff, ← exists_pow_eq_pow_coprime_iff (l ^ a) u w kk hwu f' h0', exists_pow_eq_subfield_iff]
    exact hK4


theorem poweredKummerRelationExists_of (hLev : LayerFieldHypotheses) (hSu : LayerPlaceLiesUnder) (hUnr : KummerStepUnramifiedOrder) (hDv : TowerHasPrimePowerRoots)
    (hSt : KummerStepLayer) (hPL : PrimeKummerStepPartnerOnLayer) : PoweredKummerRelationExists := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 h hK hb hA H hHo k₀ k₀' _ _ _ _
    hk hk' β hβ a
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
  obtain ⟨hz, hz', hKS⟩ := id hK
  obtain ⟨htf, -, hmulK, -, -, -⟩ := hKS H hHo a
  obtain ⟨F2e, F2u, F2d, F2x⟩ := fixedLayer_single_sub_single_principal_mod hLev p l k L A hp hl hlp hs H hHo k₀ hk
  obtain ⟨F1e, F1u, F1d, -⟩ := fixedLayer_single_sub_single_principal_mod hLev p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' k₀' hk'
  let R : fixedLayer H → fixedLayer (partnerSubgroup₂ al H) → Prop := fun f f' =>
    TowerKummerRelation al z z' H a (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l)
  have hne : ∀ f f', R f f' → f ≠ 0 ∧ f' ≠ 0 := by
    intro f f' h
    obtain ⟨h1, h2, -⟩ := h
    exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
  have htot : ∀ f : fixedLayer H, f ≠ 0 → ∃ f', R f f' := by
    intro f hf
    have hf0 : (f : maximalProLExtension k L A l) ≠ 0 := fun e =>
      hf (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    obtain ⟨f'', hf''m, hR⟩ := htf f f.2 hf0
    exact ⟨⟨f'', hf''m⟩, hR⟩
  have hmul : ∀ f f' g g', R f f' → R g g' → R (f * g) (f' * g') := by
    intro f f' g g' h1 h2
    have h3 := hmulK _ f.2 _ g.2 _ f'.2 _ g'.2 h1 h2
    show TowerKummerRelation al z z' H a ((f * g : fixedLayer H) : maximalProLExtension k L A l)
      ((f' * g' : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact h3
  have hinv : ∀ f f', R f f' → R f⁻¹ f'⁻¹ := by
    intro f f' h
    have h2 := towerKummerRelation_inv al z z' hz hz' hl _ a _ _ h
    show TowerKummerRelation al z z' H a ((f⁻¹ : fixedLayer H) : maximalProLExtension k L A l)
      ((f'⁻¹ : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)
    simpa using h2
  have hsupp := fun j (hj : j ≤ a) f f' D D' P (hR : R f f') hD hD' =>
    kummerExponent_supp hLev hSu hUnr hDv hSt hPL al z z' be h hK hA H hHo k₀ k₀' hk hk' β hβ a j hj
      f f' hR D D' P hD hD'
  obtain ⟨u, hu, hcong⟩ := divisorCongruenceUnit_holds l a k₀ (fixedLayer H) k₀' (fixedLayer (partnerSubgroup₂ al H)) hl β R
    hne htot hmul hinv F2e F1e F2u F1u F2d F1d (F2x a) hsupp
  refine ⟨u, hu, kummerExponent_base al z z' hl hK H hHo a u hu β ?_⟩
  intro f f' D D' hS hD hD'
  obtain ⟨-, hcop⟩ := ne_zero_and_coprime_pow_of_not_dvd l u a hl hu
  have hic : IsCoprime ((l ^ a : ℕ) : ℤ) (u : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm).1 hcop)
  have hdvd : ∀ P', ((l ^ a : ℕ) : ℤ) ∣ D' P' - D (β.symm P') := by
    intro P'
    have hc := hcong f (f' ^ u) D (u • D') hS hD (CutNOPushA_pow hD' u) (β.symm P')
    rw [β.apply_symm_apply, Finsupp.smul_apply, nsmul_eq_mul, ← mul_sub] at hc
    exact hic.dvd_of_dvd_mul_left hc
  refine ⟨Finsupp.mapRange (fun x : ℤ => x / ((l ^ a : ℕ) : ℤ)) (by simp) (D' - divisorEquivOfPlaceEquiv β D), ?_⟩
  ext P'
  simp only [divisorEquivOfPlaceEquiv, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    Finsupp.sub_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hdvd P')]
  ring

end

end G
end PadicSections

end
