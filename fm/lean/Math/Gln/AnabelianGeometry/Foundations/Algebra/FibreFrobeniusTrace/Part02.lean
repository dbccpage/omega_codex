import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.WittResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsW3

open Polynomial KummerReductionSourceData WittFunctionFieldModel OmExR WResA FibPtsW FibPtsW2

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem card_fix (F : ℕ) (hF : F ≠ 0) :
    Nat.card {x : AlgebraicClosure k // x ^ (p ^ F) = x} = p ^ F := by
  have := charP_cl (p := p) (k := k)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hg0 : (X ^ p ^ F - X : (AlgebraicClosure k)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ hF hp
  have key := card_rootSet_eq_natDegree (K := AlgebraicClosure k)
    (galois_poly_separable p (p ^ F) (dvd_pow_self p hF) :
      (X ^ p ^ F - X : (AlgebraicClosure k)[X]).Separable)
    (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hF hp] at key
  refine (Nat.card_congr ?_).trans ((Nat.card_eq_fintype_card).trans key)
  refine Equiv.subtypeEquivRight (fun x => ?_)
  rw [mem_rootSet_of_ne hg0]
  simp [sub_eq_zero]

variable (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F) (κ : ℕ)

def truncatedWittResidueMap₂ (hκ : 1 ≤ κ) : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ →+* AlgebraicClosure k :=
  Ideal.Quotient.lift _ (wittResidueMap om hadd Q F hQ) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, wittResidueMap_prime, zero_pow (by omega), mul_zero])

theorem truncatedWittResidueMap_mk (hκ : 1 ≤ κ) (w : TeichmullerWittSubring k om Q) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ (Ideal.Quotient.mk _ w) = wittResidueMap om hadd Q F hQ w :=
  Ideal.Quotient.lift_mk _ _ _

theorem truncatedWitt_prime_pow_eq_zero : ((p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)) ^ κ = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem truncatedWittResidueMap_eq_zero_iff_mem_span (hF : 1 ≤ F) (hκ : 1 ≤ κ) (r : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ r = 0 ↔ r ∈ Ideal.span {(p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)} := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncatedWittResidueMap_mk, wittResidueMap_eq_zero_iff_exists_prime_mul om hadd Q F hQ hF]
  constructor
  · rintro ⟨v, rfl⟩
    rw [map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    have h2 : Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om Q) ^ κ}) (w - c' * p) = 0 := by
      rw [map_sub, map_mul, map_natCast, hc, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
    refine ⟨c' + d * p ^ (κ - 1), ?_⟩
    have e : (p : TeichmullerWittSubring k om Q) ^ κ = p * p ^ (κ - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e] at hd
    linear_combination -hd

theorem unit_of (hF : 1 ≤ F) (hκ : 1 ≤ κ) (r : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)
    (h : truncatedWittResidueMap₂ om hadd Q F hQ κ hκ r ≠ 0) : IsUnit r := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncatedWittResidueMap_mk] at h
  set x := wittResidueMap om hadd Q F hQ w with hx
  obtain ⟨v, hv⟩ := decomp om hadd Q F hQ hF w
  have hxi : x⁻¹ ^ Q = x⁻¹ := by rw [inv_pow, hx, wittResidueMap_pow_eq_self]
  set u : TeichmullerWittSubring k om Q := ⟨om.om x⁻¹, teichmuller_mem_of_pow_eq_self om Q F hQ _ hxi⟩
  have hu : w * u = 1 + p * (v * u) := by
    rw [hv]
    have : (⟨om.om x, teichmuller_mem_of_pow_eq_self om Q F hQ _ (wittResidueMap_pow_eq_self om hadd Q F hQ w)⟩ : TeichmullerWittSubring k om Q) * u = 1 := by
      apply Subtype.ext
      change om.om x * om.om x⁻¹ = 1
      rw [← om.mul, mul_inv_cancel₀ h, WResF.teichmullerMap_one₆]
    rw [add_mul, this]
    ring
  have hn : IsNilpotent ((p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) * Ideal.Quotient.mk _ (v * u)) :=
    ⟨κ, by rw [mul_pow, truncatedWitt_prime_pow_eq_zero, zero_mul]⟩
  have h1 : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om Q) ^ κ}) w *
      Ideal.Quotient.mk _ u) := by
    rw [← map_mul, hu, map_add, map_one, map_mul, map_natCast]
    exact hn.isUnit_one_add
  exact isUnit_of_mul_isUnit_left h1

theorem truncatedWittResidueMap_ne_zero_of_isUnit (hκ : 1 ≤ κ) (r : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) (h : IsUnit r) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ r ≠ 0 := (h.map _).ne_zero

include hadd hQ in
theorem nontriv (hκ : 1 ≤ κ) : Nontrivial (TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (truncatedWittResidueMap₂ om hadd Q F hQ κ hκ) h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩

include hadd hQ in
theorem isLocal (hF : 1 ≤ F) (hκ : 1 ≤ κ) : IsLocalRing (TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) := by
  have := nontriv om hadd Q F hQ κ hκ
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hu
  have hz : ∀ r, r ∈ nonunits _ → truncatedWittResidueMap₂ om hadd Q F hQ κ hκ r = 0 := fun r hr => by
    by_contra h
    exact hr (unit_of om hadd Q F hQ κ hF hκ r h)
  exact truncatedWittResidueMap_ne_zero_of_isUnit om hadd Q F hQ κ hκ _ hu (by rw [map_add, hz a ha, hz b hb, add_zero])

theorem maxIdeal (hF : 1 ≤ F) (hκ : 1 ≤ κ) :
    @IsLocalRing.maximalIdeal _ _ (isLocal om hadd Q F hQ κ hF hκ) =
      Ideal.span {(p : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)} := by
  letI := isLocal om hadd Q F hQ κ hF hκ
  ext r
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← truncatedWittResidueMap_eq_zero_iff_mem_span om hadd Q F hQ κ hF hκ]
  constructor
  · intro h
    by_contra h2
    exact h (unit_of om hadd Q F hQ κ hF hκ r h2)
  · intro h hu
    exact truncatedWittResidueMap_ne_zero_of_isUnit om hadd Q F hQ κ hκ r hu h

theorem isLocalHom (hF : 1 ≤ F) (hκ : 1 ≤ κ) : IsLocalHom (truncatedWittResidueMap₂ om hadd Q F hQ κ hκ) :=
  ⟨fun r hr => unit_of om hadd Q F hQ κ hF hκ r hr.ne_zero⟩

theorem card_res (hF : 1 ≤ F) (hκ : 1 ≤ κ) :
    @Nat.card (@IsLocalRing.ResidueField _ _ (isLocal om hadd Q F hQ κ hF hκ)) = Q := by
  letI := isLocal om hadd Q F hQ κ hF hκ
  letI := isLocalHom om hadd Q F hQ κ hF hκ
  set f := IsLocalRing.ResidueField.lift (truncatedWittResidueMap₂ om hadd Q F hQ κ hκ)
  have hrange : Set.range f = {x | x ^ Q = x} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨r', rfl⟩ := IsLocalRing.residue_surjective r
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r'
      change (f (IsLocalRing.residue _ _)) ^ Q = f (IsLocalRing.residue _ _)
      rw [IsLocalRing.ResidueField.lift_residue_apply, truncatedWittResidueMap_mk]
      exact wittResidueMap_pow_eq_self om hadd Q F hQ w
    · intro hx
      refine ⟨IsLocalRing.residue _ (Ideal.Quotient.mk _ ⟨om.om x, teichmuller_mem_of_pow_eq_self om Q F hQ x hx⟩), ?_⟩
      rw [IsLocalRing.ResidueField.lift_residue_apply, truncatedWittResidueMap_mk, wittResidueMap_teichmuller]
  rw [← Nat.card_range_of_injective f.injective, hrange, hQ]
  have := card_fix (p := p) (k := k) F (by omega)
  rw [← hQ] at this ⊢
  exact this

end FibPtsW3
end G
end PadicSections
