import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Gluing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RootStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.PrimePowerMinusOne
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.FrobeniusPowerSelection

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem localConclusionOfSource_of (hM : TameCoverOfLine.RootsMemTameExtension) : LocalConclusionOfSource := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' X hX hFar hInd hk hFr
  have : Fact p.Prime := ⟨hp⟩
  have hcp : c ^ (p ^ 1) ≠ c := hc 1 le_rfl hp.one_lt
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hcp (zero_pow (pow_ne_zero _ hp.ne_zero))
  have hc1 : c ≠ 1 := by
    rintro rfl; exact hcp (one_pow _)
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (Cl K') p := charP_of_injective_algebraMap (algebraMap K' (Cl K')).injective p
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  obtain ⟨f, hf1, hq⟩ := ConstantsRootsOfUnity.card_eq (p := p) X.k hp
  have hq' : qq X = p ^ f := hq
  have hqpos : 0 < qq X := by rw [hq']; exact pow_pos hp.pos f
  obtain ⟨h0, la, h00, hla, hprod⟩ := RangeProductSelection.sel X hX hFr
  have hj : ConstIso p j := hI.2.1
  have hPer : FrobeniusIteratePowers.Per (L := Cl K') (qq X) = kSet (K := K') p := by
    ext x; rw [hq']; exact (ConstantsRootsOfUnity.kSet_iff_per hf1 x).symm
  have hb : Set.BijOn (FrobeniusIteratePowers.phi (qq X) la) (kSet (K := K') p) (kSet (K := K') p) := by
    rw [← hPer]; exact FrobeniusIteratePowers.phi_bijOn hla
  refine ⟨fun x => FrobeniusIteratePowers.phi (qq X) la (j x), 1, ((h0 : K'') : Cl K'), ⟨hb.comp hj.1, ?_, ?_⟩,
    le_rfl, ?_, (le_sup_left : K'' ≤ K'' ⊔ _) h0.2, ?_⟩
  · show FrobeniusIteratePowers.phi (qq X) la (j 1) = 1
    rw [hj.2.1]; exact FrobeniusIteratePowers.phi_one hla
  · intro x hx y hy
    have hjx : j x ∈ FrobeniusIteratePowers.Per (L := Cl K') (qq X) := hPer ▸ hj.1.mapsTo hx
    have hjy : j y ∈ FrobeniusIteratePowers.Per (L := Cl K') (qq X) := hPer ▸ hj.1.mapsTo hy
    obtain ⟨hadd, hmul⟩ := hj.2.2 x hx y hy
    refine ⟨?_, ?_⟩
    · show FrobeniusIteratePowers.phi (qq X) la (j (x + y)) = FrobeniusIteratePowers.phi (qq X) la (j x) + FrobeniusIteratePowers.phi (qq X) la (j y)
      rw [hadd]; exact FrobeniusIteratePowers.phi_add hla p f hq' hjx hjy
    · show FrobeniusIteratePowers.phi (qq X) la (j (x * y)) = FrobeniusIteratePowers.phi (qq X) la (j x) * FrobeniusIteratePowers.phi (qq X) la (j y)
      rw [hmul]; exact FrobeniusIteratePowers.phi_mul hla hjx hjy
  · intro h; apply h00; exact_mod_cast h
  · intro n hn y hy w hw g hg hgK
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    obtain ⟨m, hm1, hdvd⟩ := ConstantsRootsOfUnity.dvd_pow_sub_one (f := f) hp hn
    rw [← hq'] at hdvd
    obtain ⟨d, hd⟩ := hdvd
    have hQ1 : 1 ≤ qq X ^ m - 1 := by
      have : ¬ p ∣ qq X ^ m - 1 := by rw [hq']; exact ConstantsRootsOfUnity.not_dvd_pow_sub_one hp hf1 hm1
      rcases Nat.eq_zero_or_pos (qq X ^ m - 1) with h | h
      · exact absurd (h ▸ dvd_zero p) this
      · exact h
    have hnd : ¬ p ∣ qq X ^ m - 1 := by rw [hq']; exact ConstantsRootsOfUnity.not_dvd_pow_sub_one hp hf1 hm1
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hd; omega
      · exact h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : Cl (RatFunc F)) hd0
    have hrQ : r ^ (qq X ^ m - 1) = ratFuncVariableInClosure := by rw [hd, mul_comm, pow_mul, hr, hy]
    have hrMV : r ∈ MaximalSolvablePrimeToPExtension₂ p c := hM p hp F c hc0 hc1 _ hQ1 hnd 0 r hrQ
    set yQ : MaximalSolvablePrimeToPExtension₂ p c := ⟨r, hrMV⟩ with hyQ
    obtain ⟨a, ha0, ha⟩ := hprod m
    have hpa : a ^ (qq X - 1) = 1 := by
      let _ : Fintype X.k := Fintype.ofFinite X.k
      rw [qq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one a ha0
    set A' : Cl K' := ((algebraMap X.k K'' a : K'') : Cl K') with hA'
    have hA1 : A' ^ (qq X - 1) = 1 := by
      rw [hA', ← IntermediateField.coe_pow, ← map_pow, hpa, map_one, IntermediateField.coe_one]
    have hA0 : A' ≠ 0 := by
      intro h; apply ha0
      have h2 : algebraMap X.k K'' a = 0 := by rw [hA'] at h; exact_mod_cast h
      exact (map_eq_zero_iff _ (algebraMap X.k K'').injective).mp h2
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq A' (lt_of_lt_of_le Nat.zero_lt_one hQ1)
    have hc'0 : c' ≠ 0 := by
      rintro rfl; exact hA0 (by rw [← hc', zero_pow (by omega)])
    have hq1' : ¬ p ∣ qq X - 1 := by
      have := ConstantsRootsOfUnity.not_dvd_pow_sub_one (m := 1) hp hf1 le_rfl
      rwa [pow_one, ← hq'] at this
    have hc'k : c' ∈ kSet (K := K') p :=
      ConstantsRootsOfUnity.kSet_of_pow_one hp (e := (qq X ^ m - 1) * (qq X - 1))
        (fun h => ((Nat.Prime.dvd_mul hp).mp h).elim hnd hq1') (by rw [pow_mul, hc', hA1])
    have hw0 : w ≠ 0 := by
      rintro rfl; apply h00; rw [zero_pow hn0] at hw; exact_mod_cast hw.symm
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ (qq X ^ (la m).val)) hd0
    have hv0 : v ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hv; exact hw0 (pow_eq_zero_iff (pow_ne_zero _ hqpos.ne') |>.mp hv.symm)
    have hy' : (c' * v) ^ (qq X ^ m - 1) =
        (((algebraMap X.k K'' (X.cw 0) * (∏ jj : Fin X.J, X.h (Sum.inl (jj, 0)) ^ (qq X ^ (X.la jj m).val)) *
          ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 m).val) : K'') : Cl K') := by
      rw [ha, IntermediateField.coe_mul, IntermediateField.coe_pow, ← hA', mul_pow, hc', hd,
        mul_comm n d, pow_mul, hv, ← pow_mul, mul_comm (qq X ^ (la m).val) n, pow_mul, hw]
    obtain ⟨ze, hze, hkum⟩ := hk.2.2.2 m hm1 0 yQ hrQ (c' * v) hy'
    have key := hkum g hgK
    have hzek : ze ∈ kSet (K := K') p := ConstantsRootsOfUnity.kSet_of_pow_one hp hnd hze
    have hze0 : ze ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hze; exact zero_ne_one hze
    have hgv : g (ze * (c' * v)) / (ze * (c' * v)) = g v / v := by
      rw [map_mul, map_mul, hg.2 ze hzek, hg.2 c' hc'k, mul_div_mul_left _ _ hze0,
        mul_div_mul_left _ _ hc'0]
    have hzz0 : (ratFuncVariableInClosure : Cl (RatFunc F)) ≠ 0 := by
      rw [ratFuncVariableInClosure]; exact (map_ne_zero _).mpr RatFunc.X_ne_zero
    have hthQ : ((th g yQ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ^ (qq X ^ m - 1) = ratFuncVariableInClosure := by
      have h1 : yQ ^ (qq X ^ m - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) RatFunc.X := by
        apply Subtype.ext; rw [SubmonoidClass.coe_pow]; exact hrQ
      rw [← SubmonoidClass.coe_pow, ← map_pow, h1, AlgEquiv.commutes]; rfl
    set u : Cl (RatFunc F) := ((th g yQ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / (yQ : Cl (RatFunc F)) with hu
    have huQ : u ^ (qq X ^ m - 1) = 1 := by
      rw [hu, div_pow, hthQ, show (yQ : Cl (RatFunc F)) ^ (qq X ^ m - 1) = ratFuncVariableInClosure from hrQ]; exact div_self hzz0
    have huk : u ∈ kSet (K := RatFunc F) p := ConstantsRootsOfUnity.kSet_of_pow_one hp hnd huQ
    have hyd : y = yQ ^ d := by
      apply Subtype.ext; rw [SubmonoidClass.coe_pow]; exact hr.symm
    have htd : ((th g y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / (y : Cl (RatFunc F)) = u ^ d := by
      rw [hyd, map_pow, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, div_pow]
    have hgf : g ((h0 : K'') : Cl K') = ((h0 : K'') : Cl K') := by
      have := (mem_fixingSubgroup_iff _).mp hgK _ h0.2
      exact this
    set t : Cl K' := g w / w with ht
    have htn : t ^ n = 1 := by
      rw [ht, div_pow, ← map_pow, hw, hgf]; exact div_self (by exact_mod_cast h00)
    have htq : t ^ (qq X ^ m) = t := by
      have h1 : 1 ≤ qq X ^ m := Nat.one_le_pow _ _ hqpos
      rw [← Nat.sub_add_cancel h1, pow_add, hd, pow_mul, htn, one_pow, one_mul, pow_one]
    have hvd : (g v / v) ^ d = t ^ (qq X ^ (la m).val) := by
      rw [div_pow, ← map_pow, hv, map_pow, ht, div_pow]
    show FrobeniusIteratePowers.phi (qq X) la (j (((th g y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / (y : Cl (RatFunc F)))) ^ 1 = t
    rw [pow_one, htd, ConstantsRootsOfUnity.constIso_pow hj huk d, key, hgv, hvd]
    exact FrobeniusIteratePowers.phi_pow hla hm1 htq

end KummerReductionSourceData
end G
end PadicSections
