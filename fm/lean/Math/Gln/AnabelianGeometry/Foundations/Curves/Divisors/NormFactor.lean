import Gln.AnabelianGeometry.Foundations.Curves.Divisors.ValueAtRationalPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace PlaceValueFactorization

open FunctionFieldLFunctionRoots₂ PlaceValueExistence

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem vl_mul_of_mem (hL : B.IsFunField k L) (x : B.HPlace k L) (f g : L) (hf : f ∈ x.1) (hg : g ∈ x.1) :
    vl x (f * g) = vl x f * vl x g := by
  have hd := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hL x
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_one_of_deg_one x hd f hf
  obtain ⟨b, hb⟩ := exists_valuation_sub_lt_one_of_deg_one x hd g hg
  exact placeValue_mul₆ x f g a b ha hb

theorem placeValue_one₆ (x : B.HPlace k L) : vl x 1 = 1 :=
  vl_eq_of_valuation_sub_lt_one x 1 1 (by simp)

theorem factor_gen (hL : B.IsFunField k L) (x : B.HPlace k L) {m : ℕ} {R : Type} [CommRing R]
    [Algebra k R] (γ : Fin m → R) (H P : L) (e : Fin m → L) (hHP : H * P ∈ x.1) (he : ∀ i, e i ∈ x.1) :
    (∑ j : Option (Fin m), vl x (Option.elim j H (fun i => H * e i) * P) • Option.elim j (1 : R) γ) =
      vl x (H * P) • (1 + ∑ i, vl x (e i) • γ i) := by
  rw [Fintype.sum_option, smul_add, Finset.smul_sum]
  have hs : ∀ i, vl x (Option.elim (some i) H (fun i => H * e i) * P) • Option.elim (some i) (1 : R) γ =
      vl x (H * P) • vl x (e i) • γ i := by
    intro i
    show vl x (H * e i * P) • γ i = _
    rw [show H * e i * P = (H * P) * e i by ring, vl_mul_of_mem hL x _ _ hHP (he i), mul_smul]
  rw [Finset.sum_congr rfl fun i _ => hs i]
  rfl

end PlaceValueFactorization
end G
end PadicSections
