import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.CharacterFactorisation
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueNormStatement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.UnitWithGivenNorm
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.CongruentUnits
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FinitelyManyPlacesOver
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.WeakApproximation

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem conductorOfNormPullback_of (hNm : NormResidueCongruence) : ConductorOfNormPullback := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK'
    r hcard hfin j pi' hpi' hNC M1 ch1 hH1 hM1 hLoc x y hxy
  have hK := hEnv.1
  constructor
  · intro hy
    have hyM1 : y ∈ M1 := (Finset.mem_filter.1 hy).1
    obtain ⟨v, hvM, hvy⟩ := (hM1 y).1 hyM1
    have hvx : v = x := Subtype.ext (hvy.symm.trans hxy)
    rw [hNC]
    exact hvx ▸ hvM
  · intro hx
    obtain ⟨Y, hLocalQuotientScheme, hY1⟩ := (Finset.mem_filter.1 hx).2
    have hxM : x ∈ M := by rw [hNC] at hx; exact hx
    have hyM1 : y ∈ M1 := (hM1 y).2 ⟨x, hxM, hxy⟩
    refine Finset.mem_filter.2 ⟨hyM1, ?_⟩
    have hHo : IsOpen ((preimageSubgroupGalois N C : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
      refine Subgroup.isOpen_mono (fun z hz => ?_) hNo
      show QuotientGroup.mk' N z ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz]
      exact C.one_mem
    have hHi : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ preimageSubgroupGalois N C := by
      intro w hw i hi
      show QuotientGroup.mk' N i ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff i).2 (hNi w hw i hi)]
      exact C.one_mem
    have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
    have : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) p :=
      charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).injective p
    have : CharP ka' p := inferInstance
    have hfd : FiniteDimensional K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) := by
      apply Module.finite_of_finrank_pos
      rw [hfin]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hQx := card_residueField_eq_card_pow_deg hp hK x
    have hQy := card_residueField_eq_card_pow_deg hp hK' y
    have : Finite (IsLocalRing.ResidueField x.1) :=
      Nat.finite_of_card_ne_zero (by rw [hQx]; exact pow_ne_zero _ Nat.card_pos.ne')
    have : Finite (IsLocalRing.ResidueField y.1) :=
      Nat.finite_of_card_ne_zero (by rw [hQy]; exact pow_ne_zero _ Nat.card_pos.ne')
    obtain ⟨M2, hM2⟩ := cFDOverFinL_holds p hp ka K hK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hfd ka' hK' {x}
    have hover : ∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y' → y' ∈ M2 := by
      intro y' h
      exact (hM2 y').2 ⟨x, Finset.mem_singleton_self x, h⟩
    let P : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C) → Prop := fun a =>
      ∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y' → y' ≠ y → y'.1.valuation (a - 1) < 1
    have hap : ∀ c : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C), ∃ a, y.1.valuation (a - c) < 1 ∧ P a := by
      intro c
      obtain ⟨a, ha⟩ := WeakApproximationPlaces.approx hK' M2 (fun V => if V = y then c else 1)
        (fun V => (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) 1 (fun V _ => hpi' V)
      have hlt : ∀ V ∈ M2, V.1.valuation (a - if V = y then c else 1) < 1 := by
        intro V hV
        have h1 := ha V hV
        rw [zpow_one] at h1
        exact lt_of_le_of_lt h1 (hpi' V).1
      refine ⟨a, ?_, fun y' h hne => ?_⟩
      · have := hlt y (hover y hxy)
        rwa [if_pos rfl] at this
      · have := hlt y' (hover y' h)
        rwa [if_neg hne] at this
    have hn : ∀ f : ℕ, Nat.card (IsLocalRing.ResidueField y.1) =
        Nat.card (IsLocalRing.ResidueField x.1) ^ f → ∀ a, y.1.valuation a = 1 → P a →
        y.1.valuation (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) (Algebra.norm K a) -
          a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x.1) ^ i)) < 1 :=
      fun f hf a ha hPa => hNm p hp ka K hK (preimageSubgroupGalois N C) hHo hHi ka' hK' x y hxy a ha hPa f hf
    obtain ⟨a, hay, hPa, hnb⟩ := key_exists_unit_norm_congr x.1 y.1 hxy P hap (Algebra.norm K) hn
      (((Y : B.HPlace ka K → Kˣ) x : K)) hLocalQuotientScheme.2
    have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at hay; exact zero_ne_one hay
    have hN1 : x.1.valuation (Algebra.norm K a) = 1 := by
      have e : Algebra.norm K a = ((Y : B.HPlace ka K → Kˣ) x : K) +
          (Algebra.norm K a - ((Y : B.HPlace ka K → Kˣ) x : K)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hLocalQuotientScheme.2]; exact hnb), hLocalQuotientScheme.2]
    have hNa0 : Algebra.norm K a ≠ 0 := fun h => by rw [h, map_zero] at hN1; exact zero_ne_one hN1
    have hXY : ch1 (singleIdele y (Units.mk0 a ha0)) =
        ch (singleIdele x (Units.mk0 (Algebra.norm K a) hNa0)) :=
      hLoc y hyM1 x hxy a hay hPa _ (singleIdele_isLocU y _ hay)
        (by rw [singleIdele_apply]; rfl) _ (singleIdele_isLocU x _ hN1)
        (by rw [singleIdele_apply]; rfl)
    have hYY : ch (singleIdele x (Units.mk0 (Algebra.norm K a) hNa0)) = ch Y :=
      hecke_eq_of_localUnits_congruent M ch hH x Y _ hLocalQuotientScheme (singleIdele_isLocU x _ hN1)
        (by rw [singleIdele_apply]; exact hnb)
    exact ⟨_, singleIdele_isLocU y _ hay, by rw [hXY, hYY]; exact hY1⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
