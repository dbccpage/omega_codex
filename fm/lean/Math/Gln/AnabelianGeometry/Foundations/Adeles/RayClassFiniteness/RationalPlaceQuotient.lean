import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Finiteness
import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.GradedGroups
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.MovingDivisorStatement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots.IdeleDivisorFiniteness

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_ide_quot_principalCongruence_sup_zpowers (hka : Finite ka) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (x0 : B.HPlace ka K) (hx0 : x0.deg = 1) (hFin : DivisorPlaceFiniteness ka K) (hB : FunctionFieldBasicProperties ka K) (M : B.HDiv ka K) :
    Finite (Ide ka K ⧸ (principalMulCongruenceIdeles ka K M ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1)))) := by
  obtain ⟨hu, -, -, -, hdivex, -, hres, -, hidv⟩ := hB
  obtain ⟨-, hcls, -⟩ := hFin
  obtain ⟨S0, hS0⟩ := hcls 0
  let f := M.support
  have : ∀ w : f, Finite (PlaceResidueField ka K w.1) := fun w =>
    Nat.finite_of_card_ne_zero (by rw [(hres w.1).2]; exact pow_ne_zero _ Nat.card_pos.ne')
  let N := principalMulCongruenceIdeles ka K M ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1))
  let Φ : (S0 × (∀ w : f, (PlaceResidueField ka K w.1)ˣ)) → Ide ka K ⧸ N := fun p =>
    QuotientGroup.mk (piE pi (p.1 : B.HDiv ka K) * residueLiftIdele f p.2)
  apply Finite.of_surjective Φ
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨Dx, hx⟩ := hidv x
  set n := Dx.deg with hn
  have htn : IsIdDiv (piE pi (Finsupp.single x0 1) ^ n) (Finsupp.single x0 n) := by
    have := isIdDiv_zpow (ideleDivisor₂_isPiE hpi (Finsupp.single x0 1)) n
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  have hD0 : (Dx - Finsupp.single x0 n).deg = 0 := by
    have := PadicSections.K.RiemannRochDimensionChain.deg_add (Dx - Finsupp.single x0 n) (Finsupp.single x0 n)
    rw [sub_add_cancel, PadicSections.K.RiemannRochDimensionChain.deg_single _ hx0] at this
    linarith
  obtain ⟨D', hD'S, hprin⟩ := hS0 _ hD0
  obtain ⟨a, ha0, haD⟩ := hprin
  let cst := principalIdeleOfFunction hu (Units.mk0 a ha0) _ haD
  have hcst : IsIdDiv cst (Dx - Finsupp.single x0 n - D') := by
    intro V t ht; exact haD V t ht
  let w := (piE pi (Finsupp.single x0 1) ^ n * cst * piE pi D')⁻¹ * x
  have hw : IsIdDiv w 0 := by
    have := ideleDivisor₂_isMul (ideleDivisor₂_isInv (ideleDivisor₂_isMul (ideleDivisor₂_isMul htn hcst) (ideleDivisor₂_isPiE hpi D'))) hx
    convert this using 1
    abel
  have hw1 : ∀ v : B.HPlace ka K, v.1.valuation ((w : B.HPlace ka K → Kˣ) v : K) = 1 := by
    intro v; obtain ⟨t, ht⟩ := hu v; rw [hw v t ht]; simp
  let r : ∀ w' : f, (PlaceResidueField ka K w'.1)ˣ := fun w' => (exists_resLift_valuation_mul_inv_sub_one_lt w'.1 _ (hw1 w'.1)).choose
  let u := (residueLiftIdele f r)⁻¹ * w
  have hu1 : u ∈ principalMulCongruenceIdeles ka K M := by
    apply Subgroup.subset_closure
    right
    have hval : ∀ v : B.HPlace ka K, ((u : B.HPlace ka K → Kˣ) v : K) =
        ((w : B.HPlace ka K → Kˣ) v : K) * (((residueLiftIdele f r : Ide ka K) : B.HPlace ka K → Kˣ) v : K)⁻¹ := by
      intro v
      simp only [u, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      ring
    have huv : ∀ (v : B.HPlace ka K) (hv : v ∈ f), (((residueLiftIdele f r : Ide ka K) : B.HPlace ka K → Kˣ) v : K) =
        resLift v ((r ⟨v, hv⟩ : (PlaceResidueField ka K v)ˣ) : PlaceResidueField ka K v) := by
      intro v hv
      simp only [residueLiftIdele, dif_pos hv, Units.val_mk0]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [hval]
      by_cases hv : v ∈ f
      · rw [huv v hv, map_mul, map_inv₀, hw1 v,
          ((exists_resLift_valuation_mul_inv_sub_one_lt v _ (hw1 v)).choose_spec).2, inv_one, mul_one]
      · simp only [residueLiftIdele, dif_neg hv, Units.val_one, inv_one, mul_one]
        exact hw1 v
    · have hvf : v ∈ f := Finsupp.mem_support_iff.2 hv.ne'
      rw [hval, huv v hvf]
      exact ((exists_resLift_valuation_mul_inv_sub_one_lt v _ (hw1 v)).choose_spec).1
  refine ⟨(⟨D', hD'S⟩, r), ?_⟩
  have hx' : x = piE pi (Finsupp.single x0 1) ^ n * cst * piE pi D' * (residueLiftIdele f r * u) := by
    simp only [u, mul_inv_cancel_left, w]
  have h1 : (QuotientGroup.mk (piE pi (Finsupp.single x0 1) ^ n) : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  have h2 : (QuotientGroup.mk cst : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (Subgroup.subset_closure
      (Or.inl ⟨Units.mk0 a ha0, fun _ => rfl⟩)))
  have h3 : (QuotientGroup.mk u : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left hu1)
  show QuotientGroup.mk _ = QuotientGroup.mk x
  rw [hx']
  simp only [QuotientGroup.mk_mul, h1, h2, h3, one_mul, mul_one]


theorem finite_ide_quot_raySubgroup_sup_zpowers_piE (hka : Finite ka) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (x0 : B.HPlace ka K) (hx0 : x0.deg = 1) (hFin : DivisorPlaceFiniteness ka K) (hB : FunctionFieldBasicProperties ka K) (N : B.HDiv ka K) (hN : 0 ≤ N) :
    Finite (Ide ka K ⧸ (RaySubgroupOfDivisor N ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1)))) := by
  set A := RaySubgroupOfDivisor N ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1))
  set Bq := principalMulCongruenceIdeles ka K 0 ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1))
  set C := A ⊔ UnitIdelesOneModDivisor 0
  have hB0 : Finite (Ide ka K ⧸ Bq) := finite_ide_quot_principalCongruence_sup_zpowers hka pi hpi x0 hx0 hFin hB 0
  have hAB : A ≤ Bq := sup_le_sup_right (raySubgroup_le_principalCongruenceIdeles_zero N) _
  have hBC : Bq ≤ C := sup_le ((principalCongruenceIdeles_zero_le_sup N).trans (sup_le_sup_right le_sup_left _))
    (le_sup_right.trans le_sup_left)
  have hUA : UnitIdelesOneModDivisor N ≤ A := le_sup_right.trans le_sup_left
  have hUfin := finite_unitIdeles_quot_of_baseP hB hN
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
    have hB' : Bq.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    intro h0; rw [h0] at this; exact hB' (Nat.eq_zero_of_zero_dvd this)
  have hA : A.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (hAB.trans hBC)]
    exact mul_ne_zero hi1 hi2
  have : A.FiniteIndex := ⟨hA⟩
  exact Subgroup.finite_quotient_of_finiteIndex

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
