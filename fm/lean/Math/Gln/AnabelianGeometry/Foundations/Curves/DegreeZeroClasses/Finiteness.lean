import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.PolynomialCondition

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem commonReducedMemberExists_holds (hJ : PolynomialDescriptionOfConditions) (hW : GeneralReducedMembers) (hL : RiemannRochSpaceZeroRankOne) :
    CommonReducedMemberExists := by
  classical
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF B hB hgB D hD0 hDi
  have hS : IsOddCharFunctionField p k F := ⟨inferInstance, inferInstance, hp, hp2, hFF⟩
  obtain ⟨g, hg, hgd⟩ := hgB
  have hp1 : 1 < p := hp.one_lt
  set G : HDiv k F := B - (n : ℤ) • D with hG
  have : FiniteDimensional k (LSp G) := (hg.1 G).1
  set S := (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i) with hSdef
  have key := fun i (hi : i ∈ S) =>
    OFin_key (hJ p k F hS) hG (Module.finBasis k (LSp G)) i
      (Nat.div_lt_of_lt_mul (by
        simp only [hSdef, Finset.mem_filter, Finset.mem_range] at hi
        nlinarith [hi.1]))
      (by
        simp only [hSdef, Finset.mem_filter, Finset.mem_range] at hi
        exact hDi i hi.2.1 hi.1 hi.2.2)
  choose! H hH1 hH2 using key
  have hNpos : 0 < Module.finrank k (LSp G) := by
    obtain ⟨A, hA0, ⟨f, hf0, hfE⟩, -⟩ := hDi 1 one_pos (by omega) (Nat.Prime.not_dvd_one hl)
    have hAE : A = (A - B + (n : ℤ) • D) + G := by rw [hG]; abel
    have hfL : f ∈ LSp G := mem_riemannRochSpace_of_isDivOf_add_nonneg hfE (by rw [← hAE]; exact hA0)
    exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨f, hfL⟩, fun h => hf0 (congrArg Subtype.val h)⟩
  set b := Module.finBasis k (LSp G) with hb
  let i0 : Fin (Module.finrank k (LSp G)) := ⟨0, hNpos⟩
  let Φ := MvPolynomial.X (R := k) i0 *
    ∏ i ∈ S, MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun _ => 1)) (H i)
  have hΦ : Φ ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_)
    obtain ⟨s, hs⟩ := hH1 i hi
    apply hs
    rw [← eval_bind_sumElim_X_one, h0, map_zero]
  have hsm : ((n : ℤ) • D).deg = 0 := by
    show degHom k F ((n : ℤ) • D) = 0
    rw [map_zsmul]
    show (n : ℤ) • D.deg = 0
    rw [hD0, smul_zero]
  have hdegG : G.deg = B.deg := by
    rw [hG, hDiv_deg_sub₃, hsm, sub_zero]
  obtain ⟨x, E, hxΦ, hE, hred, hZ⟩ :=
    hW p k F hS g hg G (by rw [hdegG]; exact hgd) _ b Φ hΦ B.support
  rw [coe_sum_smul_basis_eq_JLin] at hE
  rw [map_mul, map_prod, MvPolynomial.eval_X] at hxΦ
  have hx0 : x i0 ≠ 0 := left_ne_zero_of_mul hxΦ
  have hpr := right_ne_zero_of_mul hxΦ
  have hf0 : LinearSystemMember (fun j => (b j : F)) x ≠ 0 := by
    intro h0
    rw [← coe_sum_smul_basis_eq_JLin] at h0
    have h1 : ∑ j, x j • b j = 0 := (Submodule.coe_eq_zero).1 h0
    exact hx0 (Fintype.linearIndependent_iff.1 b.linearIndependent x h1 i0)
  refine ⟨E + G, ⟨?_, hB.1, ?_, ?_⟩, ?_, ?_⟩
  · intro V
    rcases hred V with h | h <;> simp [h]
  · intro V
    by_cases hV : V ∈ B.support
    · have h1 := hZ V hV
      have h2 := hB.2 V
      simp only [Finsupp.coe_add, Pi.add_apply] at h1 ⊢
      omega
    · have h3 : B V = 0 := by
        by_contra h
        exact hV (Finsupp.mem_support_iff.2 h)
      have h4 := hred V
      simp only [Finsupp.coe_add, Pi.add_apply] at h4 ⊢
      omega
  · intro h0
    have h1 := congrArg HDiv.deg h0
    rw [hDiv_deg_add₃, deg_eq_zero_of_isDivOf₄ hg hf0 hE, hdegG, zero_add] at h1
    have h2 := (hg.1 0).2
    rw [hL p k F hS] at h2
    have h3 : (0 : HDiv k F).deg = 0 := map_zero (degHom k F)
    rw [h3] at h2
    change B.deg = (0 : HDiv k F).deg at h1
    rw [h3] at h1
    omega
  · have : E + G - B + (n : ℤ) • D = E := by rw [hG]; abel
    rw [this]
    exact ⟨_, hf0, hE⟩
  · intro i hi0 hin hli
    have hiS : i ∈ S := by
      simp only [hSdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨hin, hi0, hli⟩
    exact hH2 i hiS x E hf0 hE (by
      rw [← eval_bind_sumElim_X_one]
      exact Finset.prod_ne_zero_iff.1 hpr i hiS)

end G
end PadicSections
end
