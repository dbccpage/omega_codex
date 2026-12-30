import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.CofiniteUnits
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
namespace ValuationRingExtension
open PadicSections.B
open ArtinSchreierPicard (Val)
variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra Ω F] [Algebra F K]
theorem exists_over (Q : HPlace Ω F) : ∃ U : ValuationSubring K, U.comap (algebraMap F K) = Q.1 := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap F K).comp Q.1.subtype)
  refine ⟨A, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hz
    by_contra hzQ
    have hi : z⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem z).resolve_left hzQ
    have hz0 : z ≠ 0 := by rintro rfl; exact hzQ (zero_mem _)
    have hu : IsUnit (((algebraMap F K).comp Q.1.subtype).codRestrict A.toSubring hA ⟨z⁻¹, hi⟩) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K z, hz⟩, Subtype.ext ?_⟩
      simp only [RingHom.codRestrict_apply, RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
        Subring.coe_mul, Subring.coe_one]
      rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit _ hu)
    have : (w : F) = z := by
      have h1 := congrArg Subtype.val hw
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      field_simp at h1; exact h1.symm ▸ rfl
    exact hzQ (this ▸ w.2)
  · intro hz; exact hA ⟨z, hz⟩
end ValuationRingExtension

namespace ValuationRingExtension
open PadicSections.B
open ArtinSchreierPicard (Val)
variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra Ω F] [Algebra F K] [Algebra Ω K] [IsScalarTower Ω F K]
theorem lt_comap (U : ValuationSubring K) (Q : HPlace Ω F) (hU : U.comap (algebraMap F K) = Q.1) (y : F) :
    Q.1.valuation y < 1 ↔ U.valuation (algebraMap F K y) < 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  rw [CompositePlace.lt_one_iff Q.1 hy, CompositePlace.lt_one_iff U ((_root_.map_ne_zero _).2 hy), ← map_inv₀, ← hU, ValuationSubring.mem_comap]
theorem const_mem (U : ValuationSubring K) (Q : HPlace Ω F) (hU : U.comap (algebraMap F K) = Q.1) (c : Ω) : algebraMap Ω K c ∈ U := by
  have : algebraMap F K (algebraMap Ω F c) ∈ U := by
    have h := Q.2.1 c; rw [← hU, ValuationSubring.mem_comap] at h; exact h
  rwa [← IsScalarTower.algebraMap_apply] at this
theorem res_ex [IsAlgClosed Ω] (hF : IsFunField Ω F) (Q : HPlace Ω F) (U : ValuationSubring K)
    (hU : U.comap (algebraMap F K) = Q.1) {a : K} (ha : a ∈ U) (halg : IsAlgebraic F a) :
    ∃ c : Ω, U.valuation (a - algebraMap Ω K c) < 1 := by
  obtain ⟨p, hp0, hpa⟩ := halg
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image p.support (fun i => Q.1.valuation (p.coeff i)) (Polynomial.nonempty_support_iff.2 hp0)
  have hc0 : p.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0
  set c : ℕ → F := fun i => p.coeff i / p.coeff i0
  have hcQ : ∀ i, c i ∈ Q.1 := by
    intro i
    by_cases hi : i ∈ p.support
    · rw [← Q.1.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    · simp only [c, Polynomial.notMem_support_iff.1 hi, zero_div]; exact zero_mem _
  choose r hr using fun i => ZeroSetFiniteness.val_ex hF Q (hcQ i)
  set N := p.natDegree + 1
  set pb : Polynomial Ω := ∑ i ∈ Finset.range N, C (r i) * X ^ i
  have hri0 : r i0 = 1 := by
    refine CompositePlace.val_uniq Q.1 Q.2.1 (hr i0) ?_
    show Q.1.valuation (c i0 - algebraMap Ω F 1) < 1
    simp only [c, div_self hc0, map_one, sub_self, map_zero, zero_lt_one]
  have hi0N : i0 < N := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hi0)
  have hpb0 : pb ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff i0) h
    simp only [pb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.2 hi0N) (fun j _ hj => if_neg hj.symm), if_pos rfl, hri0] at this
    exact one_ne_zero this
  have hsum0 : ∑ i ∈ Finset.range N, algebraMap F K (c i) * a ^ i = 0 := by
    have : aeval a p = ∑ i ∈ Finset.range N, algebraMap F K (p.coeff i) * a ^ i := by
      rw [aeval_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    have h2 : ∑ i ∈ Finset.range N, algebraMap F K (c i) * a ^ i = algebraMap F K (p.coeff i0)⁻¹ * aeval a p := by
      rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [c, div_eq_inv_mul, map_mul]; ring
    rw [h2, hpa, mul_zero]
  have hpba : U.valuation (aeval a pb) < 1 := by
    have e : aeval a pb = -∑ i ∈ Finset.range N, (algebraMap F K (c i) - algebraMap Ω K (r i)) * a ^ i := by
      rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib, hsum0, zero_sub, neg_neg]
      simp only [pb, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rw [e, Valuation.map_neg]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul]
    have h1 : U.valuation (algebraMap F K (c i) - algebraMap Ω K (r i)) < 1 := by
      rw [IsScalarTower.algebraMap_apply Ω F K, ← map_sub]; exact (lt_comap U Q hU _).1 (hr i)
    have h2 : U.valuation (a ^ i) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ((U.valuation_le_one_iff _).2 ha)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  have hsplit := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := pb))).symm
  have hev : aeval a pb = algebraMap Ω K pb.leadingCoeff * (pb.roots.map fun ω => a - algebraMap Ω K ω).prod := by
    conv_lhs => rw [hsplit]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun ω _ => by simp
  have hl : U.valuation (algebraMap Ω K pb.leadingCoeff) = 1 :=
    CompositePlace.cunit U (const_mem U Q hU) (Polynomial.leadingCoeff_ne_zero.2 hpb0)
  rw [hev, map_mul, hl, one_mul, map_multiset_prod, Multiset.map_map] at hpba
  by_contra hno
  push Not at hno
  refine lt_irrefl (1 : U.ValueGroup) ?_
  calc (1 : U.ValueGroup) = (pb.roots.map ((U.valuation : K → _) ∘ fun ω => a - algebraMap Ω K ω)).prod := by
        symm; apply Multiset.prod_eq_one
        intro x hx
        obtain ⟨ω, -, rfl⟩ := Multiset.mem_map.1 hx
        refine le_antisymm ?_ (hno ω)
        simp only [Function.comp_apply]
        exact (U.valuation_le_one_iff _).2 (sub_mem ha (const_mem U Q hU ω))
    _ < 1 := hpba
end ValuationRingExtension

namespace ValuationRingExtension
open PadicSections.B
variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra Ω F] [Algebra F K] [Algebra Ω K] [IsScalarTower Ω F K]
theorem good_U [IsAlgClosed Ω] [Algebra.IsAlgebraic F K] (hF : IsFunField Ω F) (Q : HPlace Ω F) :
    ∃ U : ValuationSubring K, U.comap (algebraMap F K) = Q.1 ∧ U ≠ ⊤ ∧ (∀ c : Ω, algebraMap Ω K c ∈ U) ∧
      ∀ a ∈ U, ∃ c : Ω, U.valuation (a - algebraMap Ω K c) < 1 := by
  obtain ⟨U, hU⟩ := exists_over (K := K) Q
  refine ⟨U, hU, fun ht => Q.2.2 ?_, const_mem U Q hU, fun a ha => res_ex hF Q U hU ha (Algebra.IsAlgebraic.isAlgebraic a)⟩
  rw [← hU, ht]; rfl
end ValuationRingExtension
end PadicSections.G.LocalCurveModels
