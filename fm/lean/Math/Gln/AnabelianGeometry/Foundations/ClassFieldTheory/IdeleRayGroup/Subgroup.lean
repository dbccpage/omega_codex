import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.RationalPlaceQuotient
import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.UnitIdeles
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.CongruenceSubgroups
noncomputable section
open scoped Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots.IdeleDivisorFiniteness FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def RaySubgroup (pi : B.HPlace ka K → Kˣ) (x0 : B.HPlace ka K) (N : B.HDiv ka K) : Subgroup (Ide ka K) :=
  RaySubgroupOfDivisor N ⊔ Subgroup.zpowers (piE pi (Finsupp.single x0 1))

theorem finite_quotient_raySubgroup [Finite ka] (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (x0 : B.HPlace ka K) (hFin : DivisorPlaceFiniteness ka K) (hB : FunctionFieldBasicProperties ka K) (N : B.HDiv ka K) (hN : 0 ≤ N) :
    Finite (Ide ka K ⧸ RaySubgroup pi x0 N) := by
  have hU := finite_unitIdeles_quot_of_baseP hB hN
  obtain ⟨hu, -, -, -, hdivex, -, hres, -, hidv⟩ := hB
  obtain ⟨-, hcls, -⟩ := hFin
  choose Sn hSn using hcls
  let S0 := (Finset.Ico (0 : ℤ) x0.deg).biUnion Sn
  let Φ : (S0 × (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor N).subgroupOf (UnitIdelesOneModDivisor 0))) → Ide ka K ⧸ RaySubgroup pi x0 N := fun p =>
    QuotientGroup.mk (piE pi (p.1 : B.HDiv ka K) * (p.2.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1)
  apply Finite.of_surjective Φ
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨Dx, hx⟩ := hidv x
  have hd : (0 : ℤ) < x0.deg := by exact_mod_cast (hres x0).1
  set n := Dx.deg / x0.deg with hn
  have htn : IsIdDiv (piE pi (Finsupp.single x0 1) ^ n) (Finsupp.single x0 n) := by
    have := isIdDiv_zpow (ideleDivisor₂_isPiE hpi (Finsupp.single x0 1)) n
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  have hD0 : (Dx - Finsupp.single x0 n).deg = Dx.deg % x0.deg := by
    have := PadicSections.K.RiemannRochDimensionChain.deg_add (Dx - Finsupp.single x0 n) (Finsupp.single x0 n)
    have h2 : B.HDiv.deg (Finsupp.single x0 n : B.HDiv ka K) = n * x0.deg := by
      simp [B.HDiv.deg]
    rw [sub_add_cancel, h2] at this
    have h3 := Int.emod_add_ediv_mul Dx.deg x0.deg
    linarith
  obtain ⟨D', hD'S, a, ha0, haD⟩ := hSn _ _ hD0
  have hD' : D' ∈ S0 := Finset.mem_biUnion.2 ⟨_, Finset.mem_Ico.2
    ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, hD'S⟩
  let cst := principalIdeleOfFunction hu (Units.mk0 a ha0) _ haD
  have hcst : IsIdDiv cst (Dx - Finsupp.single x0 n - D') := by
    intro V t ht; exact haD V t ht
  let w := (piE pi (Finsupp.single x0 1) ^ n * cst * piE pi D')⁻¹ * x
  have hw : IsIdDiv w 0 := by
    have := ideleDivisor₂_isMul (ideleDivisor₂_isInv (ideleDivisor₂_isMul (ideleDivisor₂_isMul htn hcst) (ideleDivisor₂_isPiE hpi D'))) hx
    convert this using 1
    abel
  have hw1 : IsUnitAtAllPlaces w := by
    intro v; obtain ⟨t, ht⟩ := hu v; rw [hw v t ht]; simp
  have hw0 : w ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := by
    refine mem_UD_iff.2 ⟨hw1, fun v t _ => ?_⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [show ideleComponentFamily w v = ((w : B.HPlace ka K → Kˣ) v : K) from rfl, hw1 v, map_one, max_self]
  refine ⟨(⟨D', hD'⟩, QuotientGroup.mk ⟨w, hw0⟩), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((UnitIdelesOneModDivisor N).subgroupOf (UnitIdelesOneModDivisor 0)) (⟨w, hw0⟩ : UnitIdelesOneModDivisor (0 : B.HDiv ka K))
  simp only [Φ, hh]
  refine QuotientGroup.eq.2 ?_
  have e : (piE pi D' * ((⟨w, hw0⟩ * h : UnitIdelesOneModDivisor (0 : B.HDiv ka K)) : Ide ka K))⁻¹ * x =
      (cst * (h.1.1)⁻¹) * piE pi (Finsupp.single x0 1) ^ n := by
    simp only [Subgroup.coe_mul, w]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [e]
  refine Subgroup.mul_mem_sup (Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨Units.mk0 a ha0, fun v => rfl⟩)
    (inv_mem (Subgroup.mem_subgroupOf.1 h.2))) ⟨n, rfl⟩

theorem exists_congruent_one_of_mem_raySubgroup {pi : B.HPlace ka K → Kˣ} {x0 : B.HPlace ka K} {N : B.HDiv ka K} {x : Ide ka K}
    (hx : x ∈ RaySubgroup pi x0 N) : ∃ a : K, a ≠ 0 ∧ ∀ v, v ≠ x0 →
      v.1.valuation (a * (x.1 v : K)) = 1 ∧ Og v (a * (x.1 v : K) - 1) (N v) := by
  obtain ⟨y, hy, z, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hx
  obtain ⟨c, hc, u, hu, rfl⟩ := Subgroup.mem_sup.1 hy
  have hc' : ∃ a : Kˣ, ∀ v, (c : B.HPlace ka K → Kˣ) v = a := by
    clear hx hy
    induction hc using Subgroup.closure_induction with
    | mem x h => exact h
    | one => exact ⟨1, fun _ => rfl⟩
    | mul x y _ _ h1 h2 =>
      obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
      exact ⟨a * b, fun v => by simp [ha, hb]⟩
    | inv x _ h => obtain ⟨a, ha⟩ := h; exact ⟨a⁻¹, fun v => by simp [ha]⟩
  obtain ⟨a, ha⟩ := hc'
  obtain ⟨h1, h2⟩ := mem_UD_iff.1 hu
  refine ⟨(a : K)⁻¹, by simp, fun v hv => ?_⟩
  have e : (a : K)⁻¹ * ((c * u * piE pi (Finsupp.single x0 1) ^ n).1 v : K) = (u.1 v : K) := by
    simp [ha, piE, Finsupp.single_eq_of_ne hv]
  simp only [] 
  rw [e]
  exact ⟨h1 v, h2 v⟩

end PadicSections.G.FunctionFieldLanglands.B2
