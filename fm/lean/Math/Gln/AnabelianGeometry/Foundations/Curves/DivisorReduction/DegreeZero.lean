import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.RationalPoints

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem isDivOf_pow_nsmul₈ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {f : F} {D : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f D) : ∀ n : ℕ, B.IsDivOf Ω F (f ^ n) (n • D)
  | 0 => by
    intro V t ht; simp
  | n + 1 => by
    rw [pow_succ, succ_nsmul]
    exact PadicSections.G.DivisorAutomorphismAction.isDivOf_mul (isDivOf_pow_nsmul₈ hD n) hD

theorem deg_mapDomain_places {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) (rp : B.HPlace Ω F → B.HPlace Ω F) (D : B.HDiv Ω F) :
    B.HDiv.deg (Finsupp.mapDomain rp D) = B.HDiv.deg D := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun V _ => ?_
  rw [place_deg_eq_one_of_isFunField hF, place_deg_eq_one_of_isFunField hF]

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₄ {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) {D : B.HDiv Ω F} (h0 : ∀ V, 0 ≤ D V) (hd : B.HDiv.deg D = 0) :
    D = 0 := by
  ext V
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hpos : 0 < D V := lt_of_le_of_ne (h0 V) (Ne.symm hne)
  have hmem : V ∈ D.support := Finsupp.mem_support_iff.2 hne
  unfold B.HDiv.deg Finsupp.sum at hd
  have hnn : ∀ W ∈ D.support, 0 ≤ D W * (W.deg : ℤ) := fun W _ => by
    rw [place_deg_eq_one_of_isFunField hF]; simpa using h0 W
  have hsum : ∑ W ∈ D.support, D W * (W.deg : ℤ) = 0 := hd
  have := Finset.single_le_sum hnn hmem
  rw [hsum, place_deg_eq_one_of_isFunField hF] at this
  simp at this
  omega

end PadicSections.G.ThetaVarieties
