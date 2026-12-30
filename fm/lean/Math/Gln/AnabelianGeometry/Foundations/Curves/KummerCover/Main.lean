import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.PlaceValuations
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.ExponentAdjustment
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.ProductOfPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem radicalCoverSourceBase_proof : RadicalCoverSourceBase := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI D hD A hA
  classical
  obtain ⟨hSfin, hSpl, hram, hu, hcw, -, hkum⟩ := hD
  obtain ⟨hN1, -, hlac, hsc, hfar, hind, hrel⟩ := hA
  have hr : ∀ i, ∃ x : Cl K', x ^ A.N' = algebraMap K' (Cl K') (D.u i) := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (by omega)
  choose vv hvv using hr
  have hv0 : ∀ i, vv i ≠ 0 := fun i h => (hu i).1 (by
    have h2 := hvv i
    rw [h, zero_pow (by omega)] at h2
    exact (algebraMap K' (Cl K')).injective (by rw [← h2, map_zero]))
  let K2 : IntermediateField K' (Cl K') := IntermediateField.adjoin K' (Set.range vv)
  have hfd : FiniteDimensional K' K2 := by
    have : Finite (Set.range vv) := (Set.finite_range vv).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hmem : ∀ i, vv i ∈ K2 := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w : Fin D.r → K2 := fun i => ⟨vv i, hmem i⟩
  have hw0 : ∀ i, w i ≠ 0 := fun i h => hv0 i (congrArg Subtype.val h)
  have hint : ∀ x : K', ∀ m, 1 ≤ m → x ^ m = 1 → ∃ y : ka, algebraMap ka K' y = x :=
    fun x m hm h => hK.2.2 x (IsIntegral.of_pow (x := x) (n := m) (by omega)
      (by rw [h]; exact isIntegral_one)).isAlgebraic
  have hc1 := hc 1 le_rfl hp.one_lt
  have hcz : c ≠ 0 := by
    rintro rfl
    exact hc1 (zero_pow (pow_ne_zero _ hp.ne_zero))
  have hco : c ≠ 1 := by
    rintro rfl
    exact hc1 (one_pow _)
  let _ := Fintype.ofFinite F
  have hcF : (algebraMap F K' c) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hcz, map_one]
  obtain ⟨c0, hc0⟩ := hint _ _ (by have := Fintype.one_lt_card (α := F); omega) hcF
  have hcw' : ∀ ww, ∃ y : ka, algebraMap ka K' y = D.cw ww := fun ww => by
    obtain ⟨m, hm, h⟩ := hcw ww
    exact hint _ m hm h
  choose cw0 hcw0 using hcw'
  obtain ⟨t0, ht0, -⟩ := hK.2.1
  obtain ⟨W0, hW0t, hW0k⟩ := CoveringPlaceComap.exists_place_of_transcendental (ka := ka) (L := K2) (algebraMap K' K2 t0)
    ((transcendental_algebraMap_iff (algebraMap K' K2).injective).2 ht0)
  let S : Set (ValuationSubring K2) :=
    {v | v ≠ ⊤ ∧ v.comap (algebraMap K' K2) ∈ D.S} ∪ {W0}
  let hh : Idx A.J A.t → K2 := fun x =>
    Sum.elim (fun q => ∏ i0, w i0 ^ A.C q.1 q.2 i0) (fun i => ∏ i0, w i0 ^ A.A i i0) x
  let X : Src K2 := ⟨ka, c0, S, A.J, A.t, hh, cw0, A.la, A.s⟩
  refine ⟨K2, X, hfd, ?_, hfar, hind, ?_⟩
  · have hchK : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
    have hwv : ∀ v ∈ PlacesOverSubfield (K := K2) ka, v ∉ S → ∀ i0, v.valuation (w i0) = 1 := by
      intro v hv hvS i0
      have hpow : w i0 ^ A.N' = algebraMap K' K2 (D.u i0) := Subtype.ext (by
        simp only [w, IntermediateField.coe_pow]
        rw [hvv]; rfl)
      have hcomap : (v.comap (algebraMap K' K2)).valuation (D.u i0) = 1 := by
        by_cases htop : v.comap (algebraMap K' K2) = ⊤
        · rw [htop]; exact CoveringPlaceComap.valuation_top_apply_eq_one (hu i0).1
        · refine (hu i0).2 _ ⟨htop, fun x => ?_⟩ (fun hS => hvS (Or.inl ⟨hv.1, hS⟩))
          rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
          exact hv.2 x
      exact CoveringPlaceComap.valuation_eq_one_of_valuation_pow v (n := A.N') (by omega) (hw0 i0)
        (by rw [hpow]; exact CoveringPlaceComap.valuation_map_eq_one_of_comap₆ (algebraMap K' K2) v (hu i0).1 hcomap)
    refine ⟨(inferInstance : Finite ka), RingHom.charP (algebraMap ka K') (algebraMap ka K').injective p,
      ?_, ?_, ?_, ⟨W0, Or.inr rfl⟩, ?_, ?_, ?_, hlac, hsc⟩
    · intro h
      apply hcz
      apply (algebraMap F K').injective
      rw [map_zero, ← hc0]
      exact (show c0 = 0 from h) ▸ map_zero _
    · intro h
      apply hco
      apply (algebraMap F K').injective
      rw [map_one, ← hc0]
      exact (show c0 = 1 from h) ▸ map_one _
    · exact ((finite_places_above K' K2 hfd D.S hSfin).subset fun v hv => hv.2).union
        (Set.finite_singleton W0)
    · rintro v (⟨hvt, hvS⟩ | hv)
      · refine ⟨hvt, fun x => ?_⟩
        have hx := (hSpl hvS).2 x
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at hx
        exact hx
      · rw [Set.mem_singleton_iff] at hv
        subst hv
        exact ⟨hW0t, hW0k⟩
    · intro i
      refine ⟨?_, fun v hv hvS => ?_⟩
      · rcases i with ⟨jj, ww⟩ | i <;>
          simp only [X, hh, Sum.elim_inl, Sum.elim_inr] <;>
          exact Finset.prod_ne_zero_iff.2 fun i0 _ => zpow_ne_zero _ (hw0 i0)
      · rcases i with ⟨jj, ww⟩ | i <;>
          simp only [X, hh, Sum.elim_inl, Sum.elim_inr, map_prod, map_zpow₀, hwv v hv hvS, one_zpow,
            Finset.prod_const_one]
    · intro ww h
      obtain ⟨m, hm, hpm⟩ := hcw ww
      rw [← hcw0, show cw0 ww = 0 from h, map_zero, zero_pow (by omega)] at hpm
      exact zero_ne_one hpm
  · refine ⟨hfd, ?_, ?_, ?_⟩
    · show j (algebraMap F _ c) = ((algebraMap ka K2 c0 : K2) : Cl K')
      rw [hI.2.2.1 c, ← hc0, IsScalarTower.algebraMap_apply ka K' K2]
      rfl
    · intro ww hw hwS g _ hin
      have hcc : (ww.comap K2.val.toRingHom).comap (algebraMap K' K2) = below ww := by
        ext x; rfl
      refine hram ww hw (fun hb => hwS (Or.inl ⟨fun htop => ?_, ?_⟩)) g hin
      · apply (hSpl hb).1
        rw [← hcc, htop]
        ext x
        simp
      · rw [hcc]; exact hb
    · intro n hn ww y hy y' hy'
      have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
      have hqn : 2 ≤ Nat.card ka ^ n := le_trans hq (Nat.le_self_pow (by omega) _)
      have : NeZero (Nat.card ka ^ n - 1) := ⟨by omega⟩
      let E : Fin D.r → ℤ := fun i0 => ∑ jj, A.C jj ww i0 * ((Nat.card ka ^ (A.la jj n).val : ℕ) : ℤ) +
        ∑ i, A.A i i0 * ((A.s i ww n).val : ℤ)
      have ha : ((algebraMap ka K2 (cw0 ww) : K2) : Cl K') = algebraMap K' (Cl K') (D.cw ww) := by
        rw [← hcw0, IsScalarTower.algebraMap_apply ka K' K2]
        rfl
      have h1 := RadicalCoverProducts.mul_prod_pow_eq_mul_prod_zpow_sum vv hv0 (fun jj i0 => A.C jj ww i0) (fun i i0 => A.A i i0)
        (fun jj => Nat.card ka ^ (A.la jj n).val) (fun i => (A.s i ww n).val)
        (algebraMap K' (Cl K') (D.cw ww))
      have hcoe : ((algebraMap ka K2 (cw0 ww) * (∏ jj, hh (Sum.inl (jj, ww)) ^ (Nat.card ka ^ (A.la jj n).val)) *
          ∏ i, hh (Sum.inr i) ^ (A.s i ww n).val : K2) : Cl K') =
          algebraMap K' (Cl K') (D.cw ww) * ∏ i0, vv i0 ^ E i0 := by
        refine Eq.trans ?_ h1
        have hz : ∀ (i0 : Fin D.r) (z : ℤ), ((w i0 ^ z : K2) : Cl K') = vv i0 ^ z := fun i0 z => by
          rcases z with z | z
          · simp [w]
          · simp [w]
        simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow, ha, hh,
          Sum.elim_inl, Sum.elim_inr, hz]
      have hkey : y' ^ (Nat.card ka ^ n - 1) = algebraMap K' (Cl K') (D.cw ww) * ∏ i0, vv i0 ^ E i0 :=
        hy'.trans hcoe
      have hd : ∀ i0, ((Nat.card ka ^ n - 1 : ℕ) : ℤ) ∣ E i0 - (A.N' : ℤ) * ((D.e i0 ww n).val : ℤ) := by
        intro i0
        apply CoveringDivisibilityAdjust.dvd_sub_mul_val_of_cast_eq (Nat.card ka ^ n - 1) A.N' (E i0) (D.e i0 ww n)
        rw [hrel n hn ww i0]
        simp only [E]
        push_cast
        simp
      let V : Fin D.r → (Cl K')ˣ := fun i => Units.mk0 (vv i) (hv0 i)
      have hVc : ∀ z : Fin D.r → ℤ, ((∏ i, V i ^ z i : (Cl K')ˣ) : Cl K') = ∏ i, vv i ^ z i := fun z => by
        rw [Units.coe_prod]
        simp [V, Units.val_zpow_eq_zpow_val]
      obtain ⟨m, hm⟩ := CoveringDivisibilityAdjust.exists_root_adjust_exponents V E (fun i0 => (A.N' : ℤ) * ((D.e i0 ww n).val : ℤ))
        (Nat.card ka ^ n - 1) hd (algebraMap K' (Cl K') (D.cw ww)) y' (by rw [hVc]; exact hkey)
      have hP0 : ((∏ i, V i ^ (-m i) : (Cl K')ˣ) : Cl K') ≠ 0 := Units.ne_zero _
      have hPmem : ((∏ i, V i ^ (-m i) : (Cl K')ˣ) : Cl K') ∈ K2 := by
        rw [hVc]
        exact prod_mem fun i _ => zpow_mem (hmem i) _
      have hy0 : (y' * ((∏ i, V i ^ (-m i) : (Cl K')ˣ) : Cl K')) ^ (Nat.card ka ^ n - 1) =
          algebraMap K' (Cl K') (D.cw ww * ∏ i, D.u i ^ (D.e i ww n).val) := by
        rw [hm, hVc, map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, ← hvv, ← pow_mul, ← Nat.cast_mul, zpow_natCast]
      obtain ⟨ze, hze, hg⟩ := hkum n hn ww y hy _ hy0
      refine ⟨ze, hze, fun g hgK => ?_⟩
      have hgP := (IntermediateField.mem_fixingSubgroup_iff K2 g).1 hgK _ hPmem
      rw [hg g, ← mul_assoc, map_mul, hgP, mul_div_mul_right _ _ hP0]

theorem radicalCoverSource_of_ext (hE : KummerSourceExtension) : RadicalCoverSource := radicalCoverSource_of radicalCoverSourceBase_proof hE

end KummerReductionSourceData
end G
end PadicSections
