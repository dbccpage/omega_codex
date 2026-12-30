import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.MonomialSpan
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ReductionMap
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.PrimitiveElements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.FractionRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ValuationRing

noncomputable section

universe u

namespace PadicSections
namespace V

open MvPolynomial

namespace TableGaussData

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E}
  (D : TableGaussData E F O)

local notation "ψ" => TableRingEvalHom (RingHom.comp (algebraMap E F) (algebraMap O E)) D.c D.x D.om D.rel
local notation "ρ" => TableRingReduction (IsLocalRing.residue O) D.m D.c

theorem alg_ne (q : D.ReducedTableRing) (hq : q ≠ 0) : algebraMap D.ReducedTableRing (FractionRing D.ReducedTableRing) q ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective D.ReducedTableRing (FractionRing D.ReducedTableRing))).2 hq

theorem isUnit_reduction_of_mem_denominators (y : D.S) : IsUnit (((algebraMap D.ReducedTableRing (FractionRing D.ReducedTableRing)).comp ρ) y) := by
  have := D.dom
  rw [isUnit_iff_ne_zero, RingHom.comp_apply]
  exact D.alg_ne _ y.2

def localizationResidueMap : Localization D.S →+* FractionRing D.ReducedTableRing :=
  IsLocalization.lift (S := Localization D.S) D.isUnit_reduction_of_mem_denominators

def eJ : Localization D.S ≃+* D.j.range :=
  RingEquiv.ofBijective D.j.rangeRestrict
    ⟨fun _ _ hab => D.j_inj (congrArg Subtype.val hab), D.j.rangeRestrict_surjective⟩

def res : D.A →+* FractionRing D.ReducedTableRing := D.localizationResidueMap.comp D.eJ.symm.toRingHom

theorem j_mem (l : Localization D.S) : D.j l ∈ D.A := ⟨l, rfl⟩

theorem res_eq (l : Localization D.S) (z : F) (hz : z ∈ D.A) (hzl : D.j l = z) :
    D.res ⟨z, hz⟩ = D.localizationResidueMap l := by
  subst hzl
  have e : D.eJ.symm ⟨D.j l, hz⟩ = l := (RingEquiv.symm_apply_eq _).2 rfl
  change D.localizationResidueMap (D.eJ.symm ⟨D.j l, hz⟩) = D.localizationResidueMap l
  rw [e]

theorem mul_localizationResidueMap_mk (r : MulTableRing O D.m D.c) (s : D.S) :
    algebraMap D.ReducedTableRing (FractionRing D.ReducedTableRing) (ρ s) * D.localizationResidueMap (IsLocalization.mk' _ r s) =
      algebraMap D.ReducedTableRing (FractionRing D.ReducedTableRing) (ρ r) :=
  ((IsLocalization.lift_mk'_spec (S := Localization D.S) (hg := D.isUnit_reduction_of_mem_denominators) r
    (D.localizationResidueMap (IsLocalization.mk' _ r s)) s).1 rfl).symm

theorem localizationResidueMap_algebraMap (r : MulTableRing O D.m D.c) :
    D.localizationResidueMap (algebraMap _ (Localization D.S) r) = algebraMap D.ReducedTableRing (FractionRing D.ReducedTableRing) (ρ r) :=
  IsLocalization.lift_eq _ _

end TableGaussData


theorem table_gauss_valuation : MulTableGaussValuation.{u} := by
  intro E _ O F _ _ m c x om h hind hgen hdom hindk
  let D : TableGaussData E F O := ⟨m, c, x, om, h, hind, hgen, hdom, hindk⟩
  have := hdom
  have hx : x ∈ D.A := by
    have h1 := D.psi_mem (Ideal.Quotient.mk _ (X none))
    rw [tableRingEvalHom_X] at h1
    exact h1
  have hom : ∀ i, om i ∈ D.A := by
    intro i
    have h1 := D.psi_mem (Ideal.Quotient.mk _ (X (some i)))
    rw [tableRingEvalHom_X] at h1
    exact h1
  refine ⟨D.A, hx, hom, D.res, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      by_contra hne
      have hinv : e⁻¹ ∈ O := (O.mem_or_inv_mem e).resolve_left hne
      have he0 : e ≠ 0 := fun h0 => hne (h0 ▸ O.zero_mem)
      obtain ⟨l, hl⟩ := he
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective D.S l
      change D.j (IsLocalization.mk' _ r s) = _ at hl
      rw [D.j_mk'] at hl
      have hs0 := D.psi_ne s s.2
      have hr0 : TableRingEvalHom _ D.c D.x D.om D.rel r ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hl
        exact he0 ((map_eq_zero (algebraMap E F)).1 hl.symm)
      have h1 : TableRingEvalHom _ D.c D.x D.om D.rel s =
          TableRingEvalHom _ D.c D.x D.om D.rel ((⟨e⁻¹, hinv⟩ : O) • r) := by
        rw [tableRingEvalHom_smul, RingHom.comp_apply]
        change _ = algebraMap E F e⁻¹ * _
        rw [map_inv₀, ← hl]
        field_simp
      have h2 := tableRingEvalHom_inj D.rel D.ind h1
      have hu : ¬IsUnit (⟨e⁻¹, hinv⟩ : O) := by
        intro hu
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
        have hw' : e⁻¹ * (w : E) = 1 := congrArg Subtype.val hw
        rw [inv_mul_eq_one₀ he0] at hw'
        exact hne (hw' ▸ w.2)
      have h3 : TableRingReduction (IsLocalRing.residue O) D.m D.c (s : MulTableRing O D.m D.c) = 0 := by
        rw [h2, tableRingReduction_smul,
          (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hu), zero_smul]
      exact s.2 h3
    · intro he
      have h1 := D.psi_mem (algebraMap O _ ⟨e, he⟩)
      rw [tableRingEvalHom_alg] at h1
      exact h1
  · intro z
    rcases eq_zero_or_eq_mul_tableRingEvalHom_div D.rel D.gen D.linearIndependentResidueField z with rfl | ⟨e, r, s, hr, hs, rfl⟩
    · exact ⟨0, by simp⟩
    · refine ⟨e, ?_⟩
      rw [mul_div_assoc, map_mul, D.val_of r s hr hs, mul_one]
  · intro y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D.ReducedTableRing) y
    obtain ⟨a', rfl⟩ := tableRingReduction_surj (IsLocalRing.residue O) D.m D.c
      IsLocalRing.residue_surjective a
    obtain ⟨b', rfl⟩ := tableRingReduction_surj (IsLocalRing.residue O) D.m D.c
      IsLocalRing.residue_surjective b
    have hb' : TableRingReduction (IsLocalRing.residue O) D.m D.c b' ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbS : b' ∈ D.S := hb'
    refine ⟨⟨D.j (IsLocalization.mk' _ a' (⟨b', hbS⟩ : D.S)), D.j_mem _⟩, ?_⟩
    rw [D.res_eq _ _ _ rfl, eq_div_iff (D.alg_ne _ hb'), mul_comm]
    exact D.mul_localizationResidueMap_mk a' ⟨b', hbS⟩
  · rintro ⟨z, hz⟩
    refine Iff.trans ?_ (D.A.valuation_lt_one_iff ⟨z, hz⟩)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    obtain ⟨l, hl⟩ := id hz
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective D.S l
    dsimp only at hl
    subst hl
    constructor
    · intro h0 hu
      have h1 := hu.map D.res
      rw [h0] at h1
      exact not_isUnit_zero h1
    · intro hnu
      by_contra h0
      apply hnu
      rw [D.res_eq _ _ hz rfl] at h0
      have hr : TableRingReduction (IsLocalRing.residue O) D.m D.c r ≠ 0 := by
        intro hr0
        apply h0
        have h1 := D.mul_localizationResidueMap_mk r s
        rw [hr0, map_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left (D.alg_ne _ s.2)
      have e : (⟨D.j (IsLocalization.mk' _ r s), hz⟩ : D.A) =
          ⟨_, D.mem_of r s s.2⟩ := Subtype.ext (D.j_mk' r s)
      rw [e]
      exact D.isUnit_of r s hr s.2
  · intro e he h1
    rw [D.res_eq (algebraMap _ _ (algebraMap O _ ⟨e, he⟩)) _ h1
      (by rw [D.j_alg, tableRingEvalHom_alg]; rfl), D.localizationResidueMap_algebraMap, tableRingReduction_alg]
    exact (IsScalarTower.algebraMap_apply _ _ _ _).symm
  · rw [D.res_eq (algebraMap _ _ (Ideal.Quotient.mk _ (X none))) _ hx
      (by rw [D.j_alg, tableRingEvalHom_X]; rfl), D.localizationResidueMap_algebraMap, tableRingReduction_X]
    rfl
  · intro i
    rw [D.res_eq (algebraMap _ _ (Ideal.Quotient.mk _ (X (some i)))) _ (hom i)
      (by rw [D.j_alg, tableRingEvalHom_X]; rfl), D.localizationResidueMap_algebraMap, tableRingReduction_X]
    rfl
  · rintro p ⟨a, ha⟩
    have hev : MulTableEval ((algebraMap E F).comp (algebraMap O E)) x om p =
        TableRingEvalHom _ D.c D.x D.om D.rel (∑ b ∈ p.support, p b • MulTableMonomial O m c b) := by
      rw [tableRingEvalHom_sum]
      unfold MulTableEval
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hr := tableRingReduction_unit D.linearIndependentResidueField p.support p a (Finsupp.mem_support_iff.2 ha.ne_zero) ha
    rw [hev]
    exact ⟨D.psi_mem _, D.val_psi _ hr⟩

end V
end PadicSections
