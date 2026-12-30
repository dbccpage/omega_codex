import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DegreesAndAutomorphisms

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA

open PadicSections.B Polynomial

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

theorem integral (σ : FY ≃+* FY) (h : ℕ) (hh : 0 < h) (hσ : σ ^ h = 1)
    (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ f = f) (x : FY) :
    IsIntegral F' x := by
  classical
  let G : Subgroup (FY ≃+* FY) := Subgroup.zpowers σ
  have hfo : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.2 ⟨h, hh, hσ⟩
  have : Finite G := hfo.finite_zpowers
  let _ : Fintype G := Fintype.ofFinite G
  have hlift : (prodXSubSMul G FY x) ∈ Polynomial.lifts (algebraMap F' FY) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact (hfix _).2 (prodXSubSMul.coeff G FY x ⟨σ, Subgroup.mem_zpowers σ⟩ n)
  obtain ⟨q, hq, -, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift
    (prodXSubSMul.monic G FY x)
  refine ⟨q, hmon, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq]
  exact prodXSubSMul.eval G FY x

theorem comap_ne_top (hint : ∀ x : FY, IsIntegral F' x) (Q : HPlace K FY) :
    Q.1.comap (algebraMap F' FY) ≠ ⊤ := by
  intro htop
  apply Q.2.2
  rw [eq_top_iff]
  intro x _
  have hmem : ∀ c : F', algebraMap F' FY c ∈ Q.1.toSubring := fun c => by
    have : c ∈ Q.1.comap (algebraMap F' FY) := htop ▸ ValuationSubring.mem_top c
    exact ValuationSubring.mem_comap.1 this
  obtain ⟨p, hp, hpx⟩ := hint x
  let f : F' →+* Q.1.toSubring := (algebraMap F' FY).codRestrict Q.1.toSubring hmem
  have hI : IsIntegral Q.1.toLocalSubring.toSubring x := by
    refine ⟨p.map f, hp.map f, ?_⟩
    exact (Polynomial.eval₂_map (p := p) (f := f) (g := algebraMap Q.1.toSubring FY) (x := x)).trans hpx
  exact LocalSubring.mem_of_isMax_of_isIntegral Q.1.isMax_toLocalSubring hI

def res (hint : ∀ x : FY, IsIntegral F' x) (Q : HPlace K FY) : HPlace K F' :=
  ⟨Q.1.comap (algebraMap F' FY), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact Q.2.1 c,
    comap_ne_top hint Q⟩

theorem res_val (hint : ∀ x : FY, IsIntegral F' x) (Q : HPlace K FY) :
    (res hint Q).1 = Q.1.comap (algebraMap F' FY) := rfl

theorem exists_above (P : HPlace K F') :
    ∃ Q : HPlace K FY, Q.1.comap (algebraMap F' FY) = P.1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap F' FY).comp P.1.subtype)
  have key : ∀ x : F', algebraMap F' FY x ∈ A → x ∈ P.1 := by
    intro x hx
    by_contra hxP
    have hx0 : x ≠ 0 := fun h0 => hxP (h0 ▸ P.1.zero_mem)
    have hinv : x⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem x).resolve_left hxP
    let y : P.1 := ⟨x⁻¹, hinv⟩
    have hu : IsUnit (((algebraMap F' FY).comp P.1.subtype).codRestrict A.toSubring hA y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F' FY x, hx⟩, Subtype.ext ?_⟩
      change algebraMap F' FY x⁻¹ * algebraMap F' FY x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hy
    have hz' : x⁻¹ * (z : F') = 1 := congrArg Subtype.val hz
    have : (z : F') = x := by
      have := congrArg (fun w => x * w) hz'
      simpa [← mul_assoc, mul_inv_cancel₀ hx0] using this
    exact hxP (this ▸ z.2)
  have hcomap : A.comap (algebraMap F' FY) = P.1 := by
    ext x
    rw [ValuationSubring.mem_comap]
    exact ⟨key x, fun hx => hA ⟨x, hx⟩⟩
  refine ⟨⟨A, fun c => ?_, fun htop => ?_⟩, hcomap⟩
  · rw [IsScalarTower.algebraMap_apply K F' FY]
    exact hA ⟨_, P.2.1 c⟩
  · apply P.2.2
    rw [eq_top_iff]
    intro x _
    exact key x (htop ▸ ValuationSubring.mem_top _)

end YFixQuotA
end H
end PadicSections
