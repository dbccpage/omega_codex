import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlacesAbove
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ExponentCongruence

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem kummerSourceExtension_of (hI : RescalingKeepsIndependence) (hF : RescalingFarExplicitShift) : KummerSourceExtension := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hIn K2 X hX hFar hInd apply_eq_root_pow_mul K3 hle hfd T hT hTtop
  obtain ⟨hXfin, hXch, hc0, hc1, hSfin, hSne, hSPl, hh, hcw, hla, hs⟩ := hX
  have := hXfin
  have := hXch
  have := hfd
  let _ : Fintype X.k := Fintype.ofFinite _
  have hq2 : 2 ≤ qq X := Finite.one_lt_card
  have hpow : ∀ x : X.k, x ^ qq X = x := fun x => by
    rw [qq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  have hmemk : ∀ x : X.k, ((IntermediateField.inclusion hle).toRingHom.comp (algebraMap X.k K2)) x ∈
      algebraicClosure ka K3 := by
    intro x
    rw [mem_algebraicClosure_iff]
    refine ⟨Polynomial.X ^ qq X - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero ka (by omega), ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X]
    rw [← map_pow, hpow, sub_self]
  let ι : X.k →+* algebraicClosure ka K3 := RingHom.codRestrict
    ((IntermediateField.inclusion hle).toRingHom.comp (algebraMap X.k K2)) (algebraicClosure ka K3) hmemk
  have hk3f : Finite (algebraicClosure ka K3) := FiniteExtensionFunctionField₂.finite_algebraicClosure_of_isFunField₂ (E := K') hK
  have hk3F : B.IsFunField (algebraicClosure ka K3) K3 := FiniteExtensionFunctionField₂.isFunField_algebraicClosure_of_finite (E := K') hK
  let _ : Algebra X.k (algebraicClosure ka K3) := ι.toAlgebra
  have : Module.Finite X.k (algebraicClosure ka K3) := Module.Finite.of_finite
  obtain ⟨f, hfdef⟩ : ∃ f, f = Module.finrank X.k (algebraicClosure ka K3) := ⟨_, rfl⟩
  have hcard : Nat.card (algebraicClosure ka K3) = qq X ^ f := by
    rw [hfdef]; exact Module.natCard_eq_pow_finrank
  have hf1 : 1 ≤ f := by rw [hfdef]; exact Module.finrank_pos
  have hQ2 : 2 ≤ Nat.card (algebraicClosure ka K3) := Finite.one_lt_card
  have hpowCardEq : ∀ x : algebraicClosure ka K3, x ^ Nat.card (algebraicClosure ka K3) = x := by
    intro x
    let _ := Fintype.ofFinite (algebraicClosure ka K3)
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  obtain ⟨la', hla'c, hla'F, hla'e⟩ := hF (qq X) hq2 f hf1 X.J X.la hla hFar
  have hLinearIndependentTriple := hI (qq X) hq2 f hf1 X.t X.s hs hInd
  let S3 : Set (ValuationSubring K3) :=
    {v | v ≠ ⊤ ∧ v.comap (IntermediateField.inclusion hle).toRingHom ∈ X.S} ∪ T
  let X3 : Src K3 :=
    { k := algebraicClosure ka K3
      c := ι X.c
      S := S3
      J := X.J
      t := X.t
      h := Sum.elim
        (fun jw => IntermediateField.inclusion hle (X.h (Sum.inl jw) ^ (qq X ^ (X.la jw.1 f).val)))
        (fun i => IntermediateField.inclusion hle (X.h (Sum.inr i)))
      cw := fun w => ι (X.cw w)
      la := la'
      s := fun i w n =>
        (ZMod.cast (X.s i w (f * n)) : ZMod (Nat.card (algebraicClosure ka K3) ^ n - 1)) }
  have hN : ∀ n, Nat.card (algebraicClosure ka K3) ^ n - 1 = qq X ^ (f * n) - 1 := fun n => by
    rw [hcard, ← pow_mul]
  have hPl : ∀ v : ValuationSubring K3, v ≠ ⊤ → v ∈ PlacesOverSubfield (K := K3) (algebraicClosure ka K3) :=
    fun v hv => ⟨hv, fun x => ValuationExtensionAbove.valuationSubring_mem_of_pow_eq_self v hQ2 (by rw [← map_pow, hpowCardEq])⟩
  have hplaceSetFinite : S3.Finite := by
    refine Set.Finite.union ?_ hT
    refine (hSfin.biUnion fun u _ => ValuationExtensionAbove.finite_valuationSubrings_above K3 (u.comap (algebraMap K' K2))).subset ?_
    rintro v ⟨-, hv⟩
    exact Set.mem_biUnion hv (ValuationExtensionAbove.comap_inclusion_comap_algebraMap hle v).symm
  have hplaceSetNonempty : S3.Nonempty := by
    obtain ⟨u, hu⟩ := hSne
    obtain ⟨W, hW⟩ := ValuationExtensionAbove.exists_valuationSubring_comap_eq₁₄ (IntermediateField.inclusion hle).toRingHom u
    refine ⟨W, Or.inl ⟨fun hWt => (hSPl hu).1 ?_, by rw [hW]; exact hu⟩⟩
    rw [← hW, hWt]; ext x; simp
  have hplaceSetSubset : S3 ⊆ PlacesOverSubfield (K := K3) (algebraicClosure ka K3) := by
    rintro v (⟨hv, -⟩ | hv)
    · exact hPl v hv
    · exact hPl v (hTtop v hv)
  have key : ∀ i', ∀ v ∈ PlacesOverSubfield (K := K3) (algebraicClosure ka K3), v ∉ S3 →
      v.valuation (IntermediateField.inclusion hle (X.h i')) = 1 := by
    intro i' v hv hvS
    have hyp506 := ValuationExtensionAbove.ne_top2 hle v hv.1
    have hv2S : v.comap (IntermediateField.inclusion hle).toRingHom ∉ X.S :=
      fun h => hvS (Or.inl ⟨hv.1, h⟩)
    have hcomapPlaceMem : v.comap (IntermediateField.inclusion hle).toRingHom ∈ PlacesOverSubfield (K := K2) X.k :=
      ⟨hyp506, fun x => ValuationExtensionAbove.valuationSubring_mem_of_pow_eq_self _ hq2 (by rw [← map_pow, hpow])⟩
    exact ValuationExtensionAbove.valuation_ringHom_eq_one_of_comap (IntermediateField.inclusion hle).toRingHom v (hh i').1
      ((hh i').2 _ hcomapPlaceMem hv2S)
  have hunit : ∀ i, X3.h i ≠ 0 ∧
      ∀ v ∈ PlacesOverSubfield (K := K3) (algebraicClosure ka K3), v ∉ S3 → v.valuation (X3.h i) = 1 := by
    intro i
    rcases i with ⟨jj, w⟩ | i
    · refine ⟨?_, fun v hv hvS => ?_⟩
      · exact (map_ne_zero _).2 (pow_ne_zero _ (hh _).1)
      · show v.valuation (IntermediateField.inclusion hle
          (X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj f).val))) = 1
        rw [map_pow, map_pow, key _ v hv hvS, one_pow]
    · exact ⟨(map_ne_zero _).2 (hh _).1, fun v hv hvS => key _ v hv hvS⟩
  have hAx : SrcAx p X3 :=
    ⟨hk3f, charP_of_injective_algebraMap (algebraMap X.k (algebraicClosure ka K3)).injective p, hk3F,
      (map_ne_zero ι).2 hc0, fun h => hc1 (ι.injective (h.trans (map_one ι).symm)), hplaceSetFinite, hplaceSetNonempty,
      hplaceSetSubset, hunit, fun w => (map_ne_zero ι).2 (hcw w), hla'c,
      ExtensionExponentPowers.cast_cast_eq_cast_of_dvd hq2 hf1 X.s hs _ hcard⟩
  have hKum3 : KummerClassPullback th j K3 X3 := by
    refine ⟨hfd, apply_eq_root_pow_mul.2.1, ?_, ?_⟩
    · intro w hw hwS g hg hin
      refine apply_eq_root_pow_mul.2.2.1 w hw (fun h2 => hwS (Or.inl ⟨ValuationExtensionAbove.comap_val_ne_top K3 w hw, ?_⟩)) g
        (IntermediateField.fixingSubgroup_antitone hle hg) hin
      show (w.comap K3.val.toRingHom).comap (IntermediateField.inclusion hle).toRingHom ∈ X.S
      rw [ValuationExtensionAbove.comap_val_comap_inclusion hle]; exact h2
    · intro n hn w y hy y' hy'
      have hNn := hN n
      have hfn : 1 ≤ f * n := by nlinarith
      have hval : ∀ i, (X3.s i w n).val = (X.s i w (f * n)).val := fun i =>
        ExtensionExponentPowers.zmod_val_cast_of_eq hNn _
      have hcong : ∀ jj : Fin X.J, ((qq X ^ (X.la jj f).val *
          Nat.card (algebraicClosure ka K3) ^ (la' jj n).val : ℕ) :
            ZMod (Nat.card (algebraicClosure ka K3) ^ n - 1)) =
          ((qq X ^ (X.la jj (f * n)).val : ℕ) : ZMod (Nat.card (algebraicClosure ka K3) ^ n - 1)) :=
        fun jj => ExtensionExponentPowers.natCast_pow_mul_pow_eq_zmod hcard (hla'e jj n hn)
      obtain ⟨u, hu0, hu⟩ := ExtensionExponentPowers.exists_prod_pow_eq_mul_pow_of_zmod_eq (fun jj : Fin X.J => X.h (Sum.inl (jj, w)))
        (fun jj => (hh _).1) _ _ hcong
      let RX : K2 := algebraMap X.k K2 (X.cw w) *
        (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj (f * n)).val)) *
          ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w (f * n)).val
      have hR : RX * u ^ (Nat.card (algebraicClosure ka K3) ^ n - 1) = algebraMap X.k K2 (X.cw w) *
          (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj f).val *
            Nat.card (algebraicClosure ka K3) ^ (la' jj n).val)) *
          ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w (f * n)).val := by
        simp only [RX]; rw [hu]; ring
      have h3eq : algebraMap (algebraicClosure ka K3) K3 (ι (X.cw w)) *
          (∏ jj : Fin X.J, X3.h (Sum.inl (jj, w)) ^
            (Nat.card (algebraicClosure ka K3) ^ (la' jj n).val)) *
          ∏ i : Fin X.t, X3.h (Sum.inr i) ^ (X3.s i w n).val =
          IntermediateField.inclusion hle (RX * u ^ (Nat.card (algebraicClosure ka K3) ^ n - 1)) := by
        rw [hR]
        simp only [map_mul, map_prod, map_pow]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun jj _ => ?_
          show (IntermediateField.inclusion hle (X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj f).val))) ^ _ = _
          rw [map_pow, ← pow_mul]
        · refine Finset.prod_congr rfl fun i _ => ?_
          show (IntermediateField.inclusion hle (X.h (Sum.inr i))) ^ _ = _
          rw [hval i]
      have hy'2 : y' ^ (Nat.card (algebraicClosure ka K3) ^ n - 1) =
          (((RX * u ^ (Nat.card (algebraicClosure ka K3) ^ n - 1) : K2)) : Cl K') :=
        hy'.trans (congrArg (fun z : K3 => (z : Cl K')) h3eq)
      have hu' : ((u : K2) : Cl K') ≠ 0 := by simpa using hu0
      have hyX : (y' / ((u : K2) : Cl K')) ^ (qq X ^ (f * n) - 1) = ((RX : K2) : Cl K') := by
        rw [← hNn, div_pow, hy'2]
        push_cast
        rw [mul_div_assoc, div_self (pow_ne_zero _ hu'), mul_one]
      have hyy : (y : Cl (RatFunc F)) ^ (qq X ^ (f * n) - 1) = fF c w := by
        rw [← hNn]; exact hy
      obtain ⟨ze, hze, hg⟩ := apply_eq_root_pow_mul.2.2.2 (f * n) hfn w y hyy (y' / ((u : K2) : Cl K')) hyX
      refine ⟨ze, ?_, fun g hgm => ?_⟩
      · show ze ^ (Nat.card (algebraicClosure ka K3) ^ n - 1) = 1
        rw [hNn]; exact hze
      · have hgm2 := IntermediateField.fixingSubgroup_antitone hle hgm
        have hgu : g ((u : K2) : Cl K') = ((u : K2) : Cl K') :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgm2 _ u.2
        rw [hg g hgm2]
        have hy'eq : y' = y' / ((u : K2) : Cl K') * ((u : K2) : Cl K') := (div_mul_cancel₀ y' hu').symm
        conv_rhs => rw [hy'eq]
        rw [← mul_assoc, map_mul g (ze * (y' / ((u : K2) : Cl K'))) ((u : K2) : Cl K'), hgu,
          mul_div_mul_right _ _ hu']
  refine ⟨X3, f, hf1, hcard, hAx, hla'F, ExtensionExponentPowers.exponentsIndependent_cast_of_eq_pow X.s _ hcard hLinearIndependentTriple, hKum3, rfl, rfl, rfl,
    fun jj w => ?_, fun i => rfl⟩
  show ((IntermediateField.inclusion hle (X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj f).val)) : K3) :
    Cl K') = ((X.h (Sum.inl (jj, w)) : K2) : Cl K') ^ (qq X ^ (X.la jj f).val)
  rfl

end KummerReductionSourceData
end G
end PadicSections
