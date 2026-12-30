import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.ClassMap

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F] {l : ℕ}

theorem rootDivisorClassHom_surj (hex : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) :
    Function.Surjective (rootDivisorClassHom (l := l) hex hdeg hl) := by
  intro y
  obtain ⟨E, hE⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y : Pic0Tors k F l).1
  have ht := (Multiplicative.toAdd y : Pic0Tors k F l).2
  change l • (Multiplicative.toAdd y : Pic0Tors k F l).1 = 0 at ht
  rw [← hE, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at ht
  obtain ⟨g, hg, hgE⟩ := ht
  refine ⟨⟨Units.mk0 g hg, ⟨(E : HDiv k F), hgE⟩⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  show rootDivisorClass hdeg hl _ = _
  rw [rootDivisorClass_eq hex hdeg hl _ (E := (E : HDiv k F)) hgE E.2, ← hE]

variable [IsAlgClosed k]

theorem rootDivisorClassHom_ker (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F)
    (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hl : 0 < l) :
    (rootDivisorClassHom (l := l) (hB k F hF).2.1 hdeg hl).ker = (twPow F l).subgroupOf (divisibleDivisorUnits k F l) := by
  have hex := (hB k F hF).2.1
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h1
    have h0 : rootDivisorClass hdeg hl f = 0 := congrArg (fun z => (Multiplicative.toAdd z).1) h1
    unfold rootDivisorClass at h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨h, hh, hhE⟩ := h0
    have hq : IsDivOf k F (((f : Fˣ) : F) * (h ^ l)⁻¹) 0 := by
      have := PadicSections.K.HyperellipticPrincipalDivisors.div_mul (rootDivisor_spec f) (PadicSections.K.HyperellipticPrincipalDivisors.div_inv (isDivOf_pow_nsmul₇ hhE l))
      rwa [add_neg_cancel] at this
    obtain ⟨c, hc⟩ := exists_const_of_isDivOf_zero hB hF hq
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hl
    have hhl : h ^ l ≠ 0 := pow_ne_zero _ hh
    have hne : algebraMap k F d * h ≠ 0 := by
      refine mul_ne_zero ?_ hh
      intro h0
      have : algebraMap k F c = 0 := by rw [← hd, map_pow, h0, zero_pow hl.ne']
      rw [hc] at this
      exact mul_ne_zero (f : Fˣ).ne_zero (inv_ne_zero hhl) this
    refine ⟨Units.mk0 _ hne, ?_⟩
    apply Units.ext
    show (algebraMap k F d * h) ^ l = ((f : Fˣ) : F)
    rw [mul_pow, ← map_pow, hd, hc, mul_assoc, inv_mul_cancel₀ hhl, mul_one]
  · rintro ⟨h, hfh⟩
    obtain ⟨D, hD⟩ := (hB k F hF).2.2.1 (h : F) h.ne_zero
    have hfD : IsDivOf k F (((f : Fˣ)) : F) (l • D) := by
      rw [← hfh]
      show IsDivOf k F (((h ^ l : Fˣ)) : F) (l • D)
      rw [Units.val_pow_eq_pow_val]; exact isDivOf_pow_nsmul₇ hD l
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show rootDivisorClass hdeg hl f = 0
    have hD0 : D ∈ DegreeZeroDivisors k F := by
      change degHom k F D = 0; exact hdeg D ⟨h, h.ne_zero, hD⟩
    rw [rootDivisorClass_eq hex hdeg hl f (E := D) hfD hD0, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    exact ⟨h, h.ne_zero, hD⟩

theorem card_divisibleDivisorUnits_quot_eq_picTorsion (hB : PadicSections.V.CurveBasicProperties.{0}) (hD : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (hF : IsFunField k F)
    (hl : 0 < l) :
    Nat.card (divisibleDivisorUnits k F l ⧸ (twPow F l).subgroupOf (divisibleDivisorUnits k F l)) =
      Nat.card (Pic0Tors k F l) := by
  have hdeg := hD k F hF
  rw [← rootDivisorClassHom_ker hB hF hdeg hl]
  exact Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective _
    (rootDivisorClassHom_surj (hB k F hF).2.1 hdeg hl)).toEquiv.trans Multiplicative.toAdd)

end G
end PadicSections

end
