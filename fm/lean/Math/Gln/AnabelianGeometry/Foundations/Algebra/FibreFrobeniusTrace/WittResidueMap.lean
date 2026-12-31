import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Part01

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsW2

open Polynomial KummerReductionSourceData WittFunctionFieldModel OmExR WResA FibPtsW

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem charP_cl : CharP (AlgebraicClosure k) p :=
  charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p

def wittResidueMap (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F) :
    TeichmullerWittSubring k om Q →+* AlgebraicClosure k :=
  (RingEquiv.ofBijective (psi om hadd).rangeRestrict
    ⟨fun a b h => (psi om hadd).injective (congrArg Subtype.val h),
      (psi om hadd).rangeRestrict_surjective⟩).symm.toRingHom.comp
    ((rho om Q).codRestrict _ (fun w => by
      obtain ⟨x, -, hx⟩ := rho_mem om hadd Q F hQ w
      exact ⟨x, hx⟩))

variable (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F)

theorem psi_wittResidueMap (w : TeichmullerWittSubring k om Q) : psi om hadd (wittResidueMap om hadd Q F hQ w) = rho om Q w := by
  have := (RingEquiv.ofBijective (psi om hadd).rangeRestrict
    ⟨fun a b h => (psi om hadd).injective (congrArg Subtype.val h),
      (psi om hadd).rangeRestrict_surjective⟩).apply_symm_apply
      ((rho om Q).codRestrict _ (fun w => by
        obtain ⟨x, -, hx⟩ := rho_mem om hadd Q F hQ w
        exact ⟨x, hx⟩) w)
  exact congrArg Subtype.val this

theorem wittResidueMap_teichmuller (x : AlgebraicClosure k) (h : om.om x ∈ TeichmullerWittSubring k om Q) :
    wittResidueMap om hadd Q F hQ ⟨om.om x, h⟩ = x :=
  (psi om hadd).injective (by rw [psi_wittResidueMap]; rfl)

theorem wittResidueMap_pow_eq_self (w : TeichmullerWittSubring k om Q) : wittResidueMap om hadd Q F hQ w ^ Q = wittResidueMap om hadd Q F hQ w := by
  obtain ⟨x, hx, hx2⟩ := rho_mem om hadd Q F hQ w
  have : wittResidueMap om hadd Q F hQ w = x := (psi om hadd).injective (by rw [psi_wittResidueMap, hx2])
  rw [this, hQ]
  exact (mem_frobeniusPowerFixedSubring F x).1 hx

theorem wittResidueMap_eq_zero_iff_norm_lt_one (w : TeichmullerWittSubring k om Q) : wittResidueMap om hadd Q F hQ w = 0 ↔ ‖(w : PadicAlgCl p)‖ < 1 := by
  rw [← rho_eq_zero, ← psi_wittResidueMap om hadd Q F hQ, map_eq_zero_iff _ (psi om hadd).injective]

theorem wittResidueMap_prime : wittResidueMap om hadd Q F hQ (p : TeichmullerWittSubring k om Q) = 0 := by
  have := charP_cl (p := p) (k := k)
  rw [map_natCast]
  exact CharP.cast_eq_zero _ p

include hQ in
theorem teichmuller_mem_of_pow_eq_self (x : AlgebraicClosure k) (hx : x ^ Q = x) : om.om x ∈ TeichmullerWittSubring k om Q :=
  Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)

theorem wittResidueMap_eq_zero_iff_exists_prime_mul (hF : 1 ≤ F) (w : TeichmullerWittSubring k om Q) :
    wittResidueMap om hadd Q F hQ w = 0 ↔ ∃ v : TeichmullerWittSubring k om Q, w = (p : TeichmullerWittSubring k om Q) * v := by
  constructor
  · intro h
    exact divp om Q F hQ hF w ((wittResidueMap_eq_zero_iff_norm_lt_one om hadd Q F hQ w).1 h)
  · rintro ⟨v, rfl⟩
    rw [map_mul, wittResidueMap_prime, zero_mul]

theorem decomp (hF : 1 ≤ F) (w : TeichmullerWittSubring k om Q) :
    ∃ v : TeichmullerWittSubring k om Q, w = ⟨om.om (wittResidueMap om hadd Q F hQ w),
      teichmuller_mem_of_pow_eq_self om Q F hQ _ (wittResidueMap_pow_eq_self om hadd Q F hQ w)⟩ + (p : TeichmullerWittSubring k om Q) * v := by
  obtain ⟨v, hv⟩ := (wittResidueMap_eq_zero_iff_exists_prime_mul om hadd Q F hQ hF (w - ⟨om.om (wittResidueMap om hadd Q F hQ w),
      teichmuller_mem_of_pow_eq_self om Q F hQ _ (wittResidueMap_pow_eq_self om hadd Q F hQ w)⟩)).1 (by
    rw [map_sub, wittResidueMap_teichmuller, sub_self])
  exact ⟨v, by rw [← hv]; ring⟩

end FibPtsW2
end G
end PadicSections
