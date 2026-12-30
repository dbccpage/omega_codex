import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittSubring_le₂ (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    W0 X om ≤ TeichmullerWittSubring X.k om (qq X) := by
  unfold W0 TeichmullerWittSubring
  apply Subring.closure_mono
  rintro x (hx | hx)
  · exact Or.inl hx
  · right
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨algebraMap X.k (AlgebraicClosure X.k) X.c, ?_, rfl⟩
    have := hX.1
    haveI : Fintype X.k := Fintype.ofFinite _
    show _ = _
    rw [← map_pow, qq, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem coe_padicInt_mem_wittRing (X : Src K) (om : TeichmullerMapData X.k p) (x : ℤ_[p]) :
    ((x : ℚ_[p]) : PadicAlgCl p) ∈ W0 X om :=
  Subring.subset_closure (Or.inl ⟨x, Set.mem_univ _, rfl⟩)

theorem norm_le_one_of_mem_wittRing (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (x : PadicAlgCl p)
    (hx : x ∈ W0 X om) : ‖x‖ ≤ 1 :=
  WittIntegralReciprocalRoots.wittVectorsIntegral_holds p X.k om (qq X) x (wittSubring_le₂ X hX om hx)

theorem norm_prime_padicAlgCl_lt_one₄ : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : ((p : ℚ_[p]) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast _ _
  rw [← this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem not_isUnit_natCast_p_witt (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ¬ IsUnit (p : W0 X om) := by
  rintro ⟨u, hu⟩
  have h1 : (p : W0 X om) * ((u⁻¹ : (W0 X om)ˣ) : W0 X om) = 1 := by rw [← hu]; exact u.mul_inv
  have h2 := congrArg (fun y : W0 X om => (y : PadicAlgCl p)) h1
  simp only [Subring.coe_mul, Subring.coe_one, Subring.coe_natCast] at h2
  have h3 := norm_le_one_of_mem_wittRing X hX om _ ((u⁻¹ : (W0 X om)ˣ) : W0 X om).2
  have h4 := norm_prime_padicAlgCl_lt_one₄ (p := p)
  have h5 := congrArg norm h2
  rw [norm_mul, norm_one] at h5
  nlinarith [norm_nonneg (p : PadicAlgCl p),
    norm_nonneg ((((u⁻¹ : (W0 X om)ˣ) : W0 X om)) : PadicAlgCl p)]

end Hzk
end G
end PadicSections
