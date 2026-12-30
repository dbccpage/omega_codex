import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.MaximalIdeal
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem one_le_norm_of_isUnit_wittRing (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (d : TeichmullerWittSubring k om (Nat.card k)) (hd : IsUnit d) : 1 ≤ ‖(d : PadicAlgCl p)‖ := by
  obtain ⟨hn, -, -⟩ := wittRing_norm_le_one_and_isUnit_or_dvd k om
  obtain ⟨u, rfl⟩ := hd
  have h1 : (u : TeichmullerWittSubring k om (Nat.card k)) * ((u⁻¹ : (TeichmullerWittSubring k om (Nat.card k))ˣ) : TeichmullerWittSubring k om (Nat.card k)) = 1 :=
    u.mul_inv
  have h2 := congrArg (fun y : TeichmullerWittSubring k om (Nat.card k) => ‖(y : PadicAlgCl p)‖) h1
  simp only [Subring.coe_mul, Subring.coe_one, norm_mul, norm_one] at h2
  have h3 := hn _ ((u⁻¹ : (TeichmullerWittSubring k om (Nat.card k))ˣ) : TeichmullerWittSubring k om (Nat.card k)).2
  have h4 := hn _ (u : TeichmullerWittSubring k om (Nat.card k)).2
  nlinarith [norm_nonneg ((u : TeichmullerWittSubring k om (Nat.card k)) : PadicAlgCl p),
    norm_nonneg ((((u⁻¹ : (TeichmullerWittSubring k om (Nat.card k))ˣ) : TeichmullerWittSubring k om (Nat.card k))) : PadicAlgCl p)]

def TeichmullerModP (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) :
    k →+* (TeichmullerWittSubring k om (Nat.card k) ⧸ Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))}) where
  toFun a := Ideal.Quotient.mk _ ⟨_, teichmuller_mem_wittRing_card k om a⟩
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _)]
    congr 1
    exact Subtype.ext (by simp [teichmuller_om_one])
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (by simp [om.mul])
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk _)]
    congr 1
    exact Subtype.ext (by simp [om.zero])
  map_add' a b := by
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨-, -, hloc⟩ := wittRing_norm_le_one_and_isUnit_or_dvd k om
    set d : TeichmullerWittSubring k om (Nat.card k) := ⟨_, teichmuller_mem_wittRing_card k om (a + b)⟩ -
      (⟨_, teichmuller_mem_wittRing_card k om a⟩ + ⟨_, teichmuller_mem_wittRing_card k om b⟩) with hd
    rcases hloc d with h | h
    · exfalso
      have h1 := one_le_norm_of_isUnit_wittRing k om d h
      have h2 := hadd (algebraMap k (AlgebraicClosure k) a) (algebraMap k (AlgebraicClosure k) b)
      rw [← map_add] at h2
      have h3 : (d : PadicAlgCl p) = om.om (algebraMap k (AlgebraicClosure k) (a + b)) -
          om.om (algebraMap k (AlgebraicClosure k) a) - om.om (algebraMap k (AlgebraicClosure k) b) := by
        rw [hd]; push_cast; ring
      rw [h3] at h1
      linarith
    · exact h

end Hzk
end G
end PadicSections
