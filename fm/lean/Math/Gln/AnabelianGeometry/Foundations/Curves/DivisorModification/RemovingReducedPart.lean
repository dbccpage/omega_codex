import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReducedPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Assembly

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem exact_form_remove_reduced_divisor (p : ℕ) (h1 : ExactFormRemovePoint p) {k F : Type} [Field k] [Field F] [Algebra k F]
    (hs : IsOddCharFunctionField p k F) (R : HDiv k F) :
    ∀ G : HDiv k F, (∀ V, R V = 0 ∨ (R V = 1 ∧ (p : ℤ) ∣ G V)) →
      (HasExactFormDivisorGe (k := k) (G - R) ↔ HasExactFormDivisorGe (k := k) G) := by
  classical
  induction R using Finsupp.induction with
  | zero => intro G _; simp
  | single_add a b f ha hb ih =>
    intro G hc
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
    have hca := hc a
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hfa, add_zero] at hca
    have hb1 : b = 1 := by rcases hca with h | h; exact absurd h hb; exact h.1
    have hpa : (p : ℤ) ∣ G a := by rcases hca with h | h; exact absurd h hb; exact h.2
    subst hb1
    have hc' : ∀ V, f V = 0 ∨ (f V = 1 ∧ (p : ℤ) ∣ ((G - Finsupp.single a 1 : HDiv k F) V)) := by
      intro V
      by_cases hV : V = a
      · subst hV; exact Or.inl hfa
      · have h0 : (Finsupp.single a (1 : ℤ)) V = 0 := by
          rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
        have := hc V
        simp only [Finsupp.coe_add, Pi.add_apply, h0, zero_add] at this
        simpa [Finsupp.coe_sub, Pi.sub_apply, h0] using this
    have e : G - (Finsupp.single a 1 + f) = (G - Finsupp.single a 1) - f := by abel
    rw [e, ih _ hc']
    exact h1 k F hs G a hpa

theorem exactFormRemoveReducedPart_of_removePoint (p : ℕ) (h1 : ExactFormRemovePoint p) : ExactFormRemoveReducedPart p := by
  intro k F _ _ _ hs D R hR
  refine exact_form_remove_reduced_divisor p h1 hs R _ ?_
  intro V
  rcases hR V with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

theorem goodPairDeleteCommonPart_of_removePoint (p l n : ℕ) (h1 : ExactFormRemovePoint p) : GoodPairDeleteCommonPart p l n := by
  intro k F _ _ _ hs A₁ B₁ C D hC
  unfold NoExactFormTriple
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [not_iff_not]
  set e : ℕ := p * i / n
  have hX : ((p * i : ℕ) : ℤ) • D + (e : ℤ) • (A₁ + C) - ((e + 1 : ℕ) : ℤ) • (B₁ + C) =
      (((p * i : ℕ) : ℤ) • D + (e : ℤ) • A₁ - ((e + 1 : ℕ) : ℤ) • B₁) - C := by
    push_cast
    simp only [smul_add, add_smul, one_smul]
    abel
  rw [hX]
  refine exact_form_remove_reduced_divisor p h1 hs C _ ?_
  intro V
  rcases hC V with h | ⟨h, hA, hB⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, hA, hB, smul_eq_mul]
    push_cast
    exact ⟨i * D V, by ring⟩

theorem goodPairClassInvariance_of_pthPowerInvariance (p l n : ℕ) (h0 : ExactFormPthPowerInvariance p) : GoodPairClassInvariance p l n := by
  intro k F _ _ _ hs A B D D₂ hD
  have key : ∀ (G : HDiv k F) (m : ℤ), HasExactFormDivisorGe (k := k) (G + (p : ℤ) • (m • (D - D₂))) ↔
      HasExactFormDivisorGe (k := k) G := by
    intro G m
    obtain ⟨u, hu, hdu⟩ := (Prin k F).zsmul_mem hD m
    exact h0 k F hs G _ u hu hdu
  have hGood : ∀ A' B' : HDiv k F, NoExactFormTriple p l n A' B' D ↔ NoExactFormTriple p l n A' B' D₂ := by
    intro A' B'
    unfold NoExactFormTriple
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
    rw [not_iff_not]
    have e : ((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • A' - ((p * i / n + 1 : ℕ) : ℤ) • B' =
        (((p * i : ℕ) : ℤ) • D₂ + ((p * i / n : ℕ) : ℤ) • A' - ((p * i / n + 1 : ℕ) : ℤ) • B') +
          (p : ℤ) • ((i : ℤ) • (D - D₂)) := by
      ext V
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact key _ _
  refine ⟨hGood A B, ?_, ?_⟩
  · unfold WTh
    have e : (p : ℤ) • D = (p : ℤ) • D₂ + (p : ℤ) • ((1 : ℤ) • (D - D₂)) := by
      ext V
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact key _ _
  · unfold HasNoGoodReducedPair
    refine forall_congr' fun A' => forall_congr' fun B' => forall_congr' fun _ => ?_
    have hn := (Prin k F).zsmul_mem hD (n : ℤ)
    have e : A' - B' + (n : ℤ) • D = (A' - B' + (n : ℤ) • D₂) + (n : ℤ) • (D - D₂) := by
      ext V
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hP : A' - B' + (n : ℤ) • D ∈ Prin k F ↔ A' - B' + (n : ℤ) • D₂ ∈ Prin k F := by
      rw [e]
      exact ⟨fun h => by simpa using (Prin k F).sub_mem h hn, fun h => (Prin k F).add_mem h hn⟩
    rw [hP, hGood A' B']

end G
end PadicSections
