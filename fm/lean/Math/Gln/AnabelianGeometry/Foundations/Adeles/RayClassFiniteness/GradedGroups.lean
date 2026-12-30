import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.Invariance

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section grp

variable {Γ : Type} [CommGroup Γ]

def gradingMonoidHom (dg : Γ → ℤ) (hadd : ∀ g h, dg (g * h) = dg g + dg h) : Γ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (dg x)
  map_one' := by
    have h := hadd 1 1
    rw [mul_one] at h
    have : dg 1 = 0 := by omega
    rw [this]; rfl
  map_mul' x y := by rw [hadd]; rfl

theorem degree_inv_of_additive (dg : Γ → ℤ) (hadd : ∀ g h, dg (g * h) = dg g + dg h) (x : Γ) :
    dg x⁻¹ = -dg x := by
  have := (gradingMonoidHom dg hadd).map_inv x
  exact congrArg Multiplicative.toAdd this

theorem degree_zpow_of_additive (dg : Γ → ℤ) (hadd : ∀ g h, dg (g * h) = dg g + dg h) (x : Γ) (k : ℤ) :
    dg (x ^ k) = k * dg x := by
  have := (gradingMonoidHom dg hadd).map_zpow x k
  have h2 := congrArg Multiplicative.toAdd this
  simpa [gradingMonoidHom, toAdd_zpow, mul_comm] using h2

theorem finite_quotient_setOf_degree_eq (H : Subgroup Γ) (dg : Γ → ℤ) (t : Γ) (hadd : ∀ g h, dg (g * h) = dg g + dg h)
    (ht : dg t = 1) (hH : ∀ h ∈ H, dg h = 0) (hfin : Finite (Γ ⧸ (H ⊔ Subgroup.zpowers t))) (j : ℤ) :
    {q : Γ ⧸ H | dg (Quotient.out q) = j}.Finite := by
  refine Set.Finite.of_finite_image (f := fun q : Γ ⧸ H =>
    (QuotientGroup.mk (Quotient.out q) : Γ ⧸ (H ⊔ Subgroup.zpowers t))) (Set.toFinite _) ?_
  intro q1 h1 q2 h2 he
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hm := QuotientGroup.eq.1 he
  obtain ⟨h, hh, z, hz, hhz⟩ := Subgroup.mem_sup.1 hm
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hd := congrArg dg hhz
  rw [hadd, hadd, degree_inv_of_additive dg hadd, hH h hh, degree_zpow_of_additive dg hadd, ht, h1, h2] at hd
  have hk : k = 0 := by omega
  rw [hk, zpow_zero, mul_one] at hhz
  rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
  exact QuotientGroup.eq.2 (hhz ▸ hh)

theorem finsum_quotient_degree_mul_right {R : Type} [AddCommMonoid R] (H : Subgroup Γ) (dg : Γ → ℤ)
    (hadd : ∀ g h, dg (g * h) = dg g + dg h) (hH : ∀ h ∈ H, dg h = 0) (g : Γ → R)
    (hg : ∀ x, ∀ h ∈ H, g (x * h) = g x) (w : Γ) (hw : dg w = 0) (j : ℤ) :
    (∑ᶠ (q : Γ ⧸ H) (_ : dg (Quotient.out q) = j), g (Quotient.out q * w)) =
      ∑ᶠ (q : Γ ⧸ H) (_ : dg (Quotient.out q) = j), g (Quotient.out q) := by
  symm
  rw [← finsum_comp_equiv (Equiv.mulRight (QuotientGroup.mk w : Γ ⧸ H))]
  refine finsum_congr fun q => ?_
  simp only [Equiv.coe_mulRight]
  set y := Quotient.out (q * (QuotientGroup.mk w : Γ ⧸ H))
  have hy : (QuotientGroup.mk y : Γ ⧸ H) = QuotientGroup.mk (Quotient.out q * w) := by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  have hm := QuotientGroup.eq.1 hy.symm
  set h := (Quotient.out q * w)⁻¹ * y
  have hyh : y = Quotient.out q * w * h := (mul_inv_cancel_left _ _).symm
  rw [hyh, hg _ h hm, hadd, hH h hm, add_zero, hadd, hw, add_zero]

end grp


section fin

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem raySubgroup_le_principalCongruenceIdeles_zero (N : B.HDiv ka K) : RaySubgroupOfDivisor N ≤ principalMulCongruenceIdeles ka K 0 := by
  refine sup_le (Subgroup.closure_le _ |>.2 fun h hh => Subgroup.subset_closure (Or.inl hh))
    (Subgroup.closure_le _ |>.2 fun h hh => Subgroup.subset_closure (Or.inr ⟨hh.1, fun v hv => ?_⟩))
  simp at hv

theorem principalCongruenceIdeles_zero_le_sup (N : B.HDiv ka K) : principalMulCongruenceIdeles ka K 0 ≤ RaySubgroupOfDivisor N ⊔ UnitIdelesOneModDivisor 0 := by
  refine Subgroup.closure_le _ |>.2 fun h hh => ?_
  rcases hh with hc | ⟨hu, -⟩
  · exact le_sup_left (a := RaySubgroupOfDivisor N) (le_sup_left (a := Subgroup.closure _) (Subgroup.subset_closure hc))
  · refine le_sup_right (a := RaySubgroupOfDivisor N) (Subgroup.subset_closure ⟨hu, fun v t _ => ?_⟩)
    simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [show ideleComponentFamily h v = ((h : B.HPlace ka K → Kˣ) v : K) from rfl, hu v, map_one, max_self]

theorem finite_ide_quot_raySubgroup_sup_basePointIdele (d : AD l ka K) (hok : IdeleDivisorFiniteness.IsBasicWhittakerData d) (N : B.HDiv ka K) (hN : 0 ≤ N) :
    Finite (Ide ka K ⧸ (RaySubgroupOfDivisor N ⊔ Subgroup.zpowers (basePointIdele d))) := by
  set A := RaySubgroupOfDivisor N ⊔ Subgroup.zpowers (basePointIdele d)
  set Bq := principalMulCongruenceIdeles ka K 0 ⊔ Subgroup.zpowers (basePointIdele d)
  set C := A ⊔ UnitIdelesOneModDivisor 0
  have hka : Finite ka := hok.2.2.2.1
  have hB0 : Finite (Ide ka K ⧸ Bq) := IdeleDivisorFiniteness.ideleClassQuotient_finite l ka K d hok 0 le_rfl
  have hAB : A ≤ Bq := sup_le_sup_right (raySubgroup_le_principalCongruenceIdeles_zero N) _
  have hBC : Bq ≤ C := sup_le ((principalCongruenceIdeles_zero_le_sup N).trans (sup_le_sup_right le_sup_left _))
    (le_sup_right.trans le_sup_left)
  have hUA : UnitIdelesOneModDivisor N ≤ A := le_sup_right.trans le_sup_left
  have hUfin := finite_unitIdeles_quot_of_baseP hok.2.2.2.2.2.2.2.2.2.2.2.2.2 hN
  let φ : UnitIdelesOneModDivisor (0 : B.HDiv ka K) →* C := Subgroup.inclusion (le_sup_right : UnitIdelesOneModDivisor 0 ≤ C)
  have hle : (UnitIdelesOneModDivisor N).subgroupOf (UnitIdelesOneModDivisor 0) ≤ (A.subgroupOf C).comap φ := by
    intro u hu
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at hu ⊢
    exact hUA hu
  have hsurj : Function.Surjective (QuotientGroup.map _ _ φ hle) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H c =>
      obtain ⟨a, ha, u, hu, hc⟩ := Subgroup.mem_sup.1 c.2
      refine ⟨QuotientGroup.mk ⟨u, hu⟩, ?_⟩
      rw [QuotientGroup.map_mk]
      refine QuotientGroup.eq.2 ?_
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      have : ((φ ⟨u, hu⟩ : C) : Ide ka K) = u := rfl
      rw [this, ← hc, mul_comm a u, inv_mul_cancel_left]
      exact ha
  have hCA : Finite (C ⧸ A.subgroupOf C) := Finite.of_surjective _ hsurj
  have hi1 : (A.subgroupOf C).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hi2 : C.index ≠ 0 := by
    have := Subgroup.index_dvd_of_le hBC
    have hB : Bq.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    intro h0; rw [h0] at this; exact hB (Nat.eq_zero_of_zero_dvd this)
  have hA : A.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (hAB.trans hBC)]
    exact mul_ne_zero hi1 hi2
  have : A.FiniteIndex := ⟨hA⟩
  exact Subgroup.finite_quotient_of_finiteIndex

end fin

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
