import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelGroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.SumLaw
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.AlgebraicIndependence

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K)

abbrev unitsModKummerTrivial (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) : Type :=
  Additive (D.Omˣ ⧸ kummerTrivialUnits p l D hOm h1 h3)

def kummerClassOfUnit (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ) :
    unitsModKummerTrivial p l D hOm h1 h3 :=
  Additive.ofMul (QuotientGroup.mk x)

theorem kummerClassOfUnit_zero (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ) :
    kummerClassOfUnit p l D hOm h1 h3 x = 0 ↔ x ∈ kummerTrivialUnits p l D hOm h1 h3 := by
  unfold kummerClassOfUnit
  rw [← ofMul_one, Additive.ofMul.apply_eq_iff_eq, QuotientGroup.eq_one_iff]

theorem kummerClassOfUnit_mul (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) (x y : D.Omˣ) :
    kummerClassOfUnit p l D hOm h1 h3 (x * y) = kummerClassOfUnit p l D hOm h1 h3 x + kummerClassOfUnit p l D hOm h1 h3 y := rfl

theorem kummerClassOfUnit_zpow (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ)
    (c : ℤ) : kummerClassOfUnit p l D hOm h1 h3 (x ^ c) = c • kummerClassOfUnit p l D hOm h1 h3 x := by
  unfold kummerClassOfUnit
  rw [QuotientGroup.mk_zpow, ofMul_zpow]

theorem noZeroSMulDivisors_unitsModKummerTrivial (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h2 : kummerKerGaloisSubgroupHyp p l D)
    (h3 : kummerKerLevelIndepHyp p l D) : NoZeroSMulDivisors ℤ (unitsModKummerTrivial p l D hOm h1 h3) := by
  constructor
  intro c d hcd
  by_cases hc : c = 0
  · left; exact hc
  right
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
  have h0 : kummerClassOfUnit p l D hOm h1 h3 (u ^ c) = 0 := by rw [kummerClassOfUnit_zpow]; exact hcd
  rw [kummerClassOfUnit_zero] at h0
  have hN : u ^ c.natAbs ∈ kummerTrivialUnits p l D hOm h1 h3 := by
    rcases Int.natAbs_eq c with e | e
    · rw [e, zpow_natCast] at h0; exact h0
    · rw [e, zpow_neg, zpow_natCast] at h0; exact (Subgroup.inv_mem_iff _).1 h0
  have hu := mem_kummerTrivialUnits_of_pow_mem p l D hOm h1 h2 h3 u c.natAbs (Int.natAbs_pos.2 hc) hN
  exact (kummerClassOfUnit_zero p l D hOm h1 h3 u).2 hu

theorem mem_kummerTrivialUnits_of_mem_algebraicConstants (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D) (x : D.Omˣ)
    (hx : (x : D.Om) ∈ HE.algebraicConstants p D) : x ∈ kummerTrivialUnits p l D hOm h1 h3 := by
  obtain ⟨m, hxm⟩ := hOm.2.2.1 (x : D.Om)
  exact ⟨m, hxm, fun g hg => (h1 m g hg).2.2.2 _ hxm hx x.ne_zero⟩

def kummerPrimeFieldTwoValueDatum [CharP D.Om p] (hp : p.Prime) (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D)
    (h3 : kummerKerLevelIndepHyp p l D) : KummerUnitHomTrivialOnConstants (⊥ : Subfield D.Om) D.Om (unitsModKummerTrivial p l D hOm h1 h3) where
  ka := kummerClassOfUnit p l D hOm h1 h3
  map_mul := kummerClassOfUnit_mul p l D hOm h1 h3
  const := by
    intro c hc
    have : Fact p.Prime := ⟨hp⟩
    have : ExpChar D.Om p := ExpChar.prime hp
    rw [kummerClassOfUnit_zero]
    apply mem_kummerTrivialUnits_of_mem_algebraicConstants
    have hle : (⊥ : Subfield D.Om) ≤ RingHom.eqLocusField (frobenius D.Om p) (RingHom.id D.Om) :=
      bot_le
    have hc' := hle c.2
    refine ⟨1, le_rfl, ?_⟩
    show (c : D.Om) ^ p ^ 1 = c
    rw [pow_one]
    exact hc'

theorem twoValueLaw_primeFieldTwoValueDatum [CharP D.Om p] (hp : p.Prime) (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D)
    (h2 : kummerKerGaloisSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D)
    (hP0 : ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t) :
    TwoValueLaw (kummerPrimeFieldTwoValueDatum p l D hp hOm h1 h3) := by
  intro z hz1 hz
  change kummerClassOfUnit p l D hOm h1 h3 z ≠ 0 at hz
  change kummerClassOfUnit p l D hOm h1 h3 _ = 0 ∨ kummerClassOfUnit p l D hOm h1 h3 _ = kummerClassOfUnit p l D hOm h1 h3 z
  by_cases hk : (z : D.Om) ∈ HE.algebraicConstants p D
  · exact absurd ((kummerClassOfUnit_zero p l D hOm h1 h3 z).2 (mem_kummerTrivialUnits_of_mem_algebraicConstants p l D hOm h1 h3 z hk)) hz
  obtain ⟨m, hzm⟩ := hOm.2.2.1 (z : D.Om)
  have hz1m : (z : D.Om) - 1 ∈ D.Omm m := (D.Omm m).sub_mem hzm (D.Omm m).one_mem
  rcases hP0 m _ hzm hk with h0 | h0 | h0
  · exact absurd ((kummerClassOfUnit_zero p l D hOm h1 h3 z).2 ⟨m, hzm, h0⟩) hz
  · left
    exact (kummerClassOfUnit_zero p l D hOm h1 h3 _).2 ⟨m, hz1m, h0⟩
  · right
    have hu : Units.mk0 _ hz1 * z⁻¹ ∈ kummerTrivialUnits p l D hOm h1 h3 := by
      refine ⟨m, ?_, ?_⟩
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact (D.Omm m).mul_mem hz1m ((D.Omm m).inv_mem hzm)
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv]
        exact h0
    rw [← kummerClassOfUnit_zero, kummerClassOfUnit_mul] at hu
    have hinv : kummerClassOfUnit p l D hOm h1 h3 z⁻¹ = - kummerClassOfUnit p l D hOm h1 h3 z := by
      have := kummerClassOfUnit_mul p l D hOm h1 h3 z z⁻¹
      rw [mul_inv_cancel, (kummerClassOfUnit_zero p l D hOm h1 h3 1).2 (Subgroup.one_mem _)] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    rw [hinv] at hu
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hu)

theorem exists_bound_linearIndependent_kummerClassOfUnit [CharP D.Om p] (hp : p.Prime) (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D)
    (h2 : kummerKerGaloisSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D)
    (hP0 : ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t) (hA4 : AlgebraicIndependentCardBound) :
    ∃ B : ℕ, ∀ (r : ℕ) (x : Fin r → D.Omˣ),
      LinearIndependent ℤ (fun i => kummerClassOfUnit p l D hOm h1 h3 (x i)) → r ≤ B := by
  have := noZeroSMulDivisors_unitsModKummerTrivial p l D hOm h1 h2 h3
  obtain ⟨s, hs⟩ := hOm.2.2.2.2.1 0
  refine ⟨s.card, fun r x hli => ?_⟩
  have hI := algebraicIndependenceOfUnits_of_leaves sum_law_of_two_value_law independence_of_sum_law (kummerPrimeFieldTwoValueDatum p l D hp hOm h1 h3)
    (twoValueLaw_primeFieldTwoValueDatum p l D hp hOm h1 h2 h3 hP0) r x hli
  refine hA4 D.Om s (fun y => ?_) r _ hI
  obtain ⟨m, hym⟩ := hOm.2.2.1 y
  obtain ⟨P, hP, hPc, hPe⟩ := hOm.2.2.2.2.2.1 m y hym
  exact ⟨P, hP, fun i => by rw [hs]; exact hPc i, hPe⟩

end G
end PadicSections
