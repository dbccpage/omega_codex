import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.LocalCharacterNorm

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem localChar_eq_comp_residue_norm (hNm : NormResidueCongruence) {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka]
    [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    {H : Subgroup (HE.GK K)} (hHo : IsOpen (H : Set (HE.GK K)))
    (hHi : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ H)
    {ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)} [Finite ka'] (hK' : B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    {l : ℕ} [Fact l.Prime] {r0 : ℕ} {j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K}
    {pi : B.HPlace ka K → Kˣ} {pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ}
    {M : Finset (B.HPlace ka K)} {M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))}
    {ch : Ide ka K →* (PadicAlgCl l)ˣ} {ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* (PadicAlgCl l)ˣ}
    {et : HE.GK K → PadicAlgCl l} (hH : IsHecke M ch)
    (hOK : IsTwistedNormPullbackLocal ka' r0 j pi pi' M M' ch ch' et) (hpi' : ∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    {x : B.HPlace ka K} {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)} (hxy : placeLiesOver₃ x y) (hy : y ∈ M')
    (hfin : {y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) | placeLiesOver₃ x y'}.Finite)
    [Fintype (PlaceResidueField ka K x)] [Fintype (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y)]
    [Algebra (PlaceResidueField ka K x) (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y)]
    (halg : ∀ z, algebraMap (PlaceResidueField ka K x) (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y) z =
      residueFieldMapOver₃ (show y.1.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) = x.1 from hxy) z)
    (r : (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y)ˣ) :
    ch' (localUnitIdeleOfResidue y r) = ch (localUnitIdeleOfResidue x
      (Units.map (Algebra.norm (PlaceResidueField ka K x) : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y →* PlaceResidueField ka K x) r)) := by
  have hxy' : y.1.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) = x.1 := hxy
  have hK'b := base_holds ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) hK'
  obtain ⟨a, ha⟩ := hK'b.2.2.2.2.2.2.2.1 hfin.toFinset
    (fun V => if V = y then resLift y (r : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y) else 1)
    (fun V => (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) 1 (fun V _ => hpi' V)
  have hclose : ∀ V ∈ hfin.toFinset, V.1.valuation
      (a - (if V = y then resLift y (r : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y) else 1)) < 1 :=
    fun V hV => lt_of_le_of_lt (ha V hV) (by rw [zpow_one]; exact (hpi' V).1)
  have hay : y.1.valuation (a - resLift y (r : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y)) < 1 := by
    simpa using hclose y (hfin.mem_toFinset.2 hxy)
  have hao : ∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), placeLiesOver₃ x y' → y' ≠ y → y'.1.valuation (a - 1) < 1 :=
    fun y' h1 h2 => by simpa [h2] using hclose y' (hfin.mem_toFinset.2 h1)
  have hva : y.1.valuation a = 1 := valuation_eq_one_of_valuation_sub_lt_one₂ y (valuation_resLift_unit₂ y r) hay
  have ha0 : a ≠ 0 := by intro h; rw [h, map_zero] at hva; exact zero_ne_one hva
  have hres : residueUnit₂ y a = r := resU_of_close y r hay
  have hX : IsLocU y (ideleSingleAtPlace y (Units.mk0 a ha0)) := ideleSingleAtPlace_isLocU y _ (by simpa using hva)
  have h1 : ch' (ideleSingleAtPlace y (Units.mk0 a ha0)) = ch' (localUnitIdeleOfResidue y r) := by
    rw [isLocU_eq hOK.1.1 y _ hX, ideleSingleAtPlace_val, Units.val_mk0, hres]
  have hcardf : Nat.card (IsLocalRing.ResidueField y.1) = Nat.card (IsLocalRing.ResidueField x.1) ^
      Module.finrank (PlaceResidueField ka K x) (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y) := by
    simp only [Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank
  have hN := hNm p hp ka K hK H hHo hHi ka' hK' x y hxy a hva hao _ hcardf
  have hvs : y.1.valuation (a ^ (∑ i ∈ Finset.range (Module.finrank (PlaceResidueField ka K x) (PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y)),
      Nat.card (IsLocalRing.ResidueField x.1) ^ i)) = 1 := by rw [map_pow, hva, one_pow]
  have hvN : y.1.valuation (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (Algebra.norm K a)) = 1 :=
    valuation_eq_one_of_valuation_sub_lt_one₂ y hvs hN
  have hvNx : x.1.valuation (Algebra.norm K a) = 1 := (valuation_eq_one_iff_valuation_algebraMap_eq_one hxy' _).2 hvN
  have hN0 : Algebra.norm K a ≠ 0 := by intro h; rw [h, map_zero] at hvNx; exact zero_ne_one hvNx
  have hY : IsLocU x (ideleSingleAtPlace x (Units.mk0 _ hN0)) := ideleSingleAtPlace_isLocU x _ (by simpa using hvNx)
  have h2 : ch' (ideleSingleAtPlace y (Units.mk0 a ha0)) = ch (ideleSingleAtPlace x (Units.mk0 _ hN0)) :=
    hOK.2 y hy x hxy a hva hao _ hX (by rw [ideleSingleAtPlace_val, Units.val_mk0]) _ hY
      (by rw [ideleSingleAtPlace_val, Units.val_mk0])
  have h3 : ch (ideleSingleAtPlace x (Units.mk0 _ hN0)) = ch (localUnitIdeleOfResidue x (residueUnit₂ x (Algebra.norm K a))) := by
    rw [isLocU_eq hH x _ hY, ideleSingleAtPlace_val, Units.val_mk0]
  have h4 : residueUnit₂ x (Algebra.norm K a) =
      Units.map (Algebra.norm (PlaceResidueField ka K x) : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y →* PlaceResidueField ka K x) r := by
    apply Units.ext
    apply (residueFieldMapOver₃ hxy').injective
    rw [Units.coe_map]
    have e := halg (Algebra.norm (PlaceResidueField ka K x) (r : PlaceResidueField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) y))
    rw [FiniteField.algebraMap_norm_eq_pow_sum] at e
    rw [← e, coe_residueUnit_eq_residue x hvNx, residueFieldMapOver₃_residue, ← hres, coe_residueUnit_eq_residue y hva, ← map_pow,
      residue_eq_iff_valuation_sub_lt_one₅]
    simpa [valuationRingMapOver_val] using hN
  rw [← h1, h2, h3, h4]

end FunctionFieldLFunctionRoots
end G
end PadicSections
