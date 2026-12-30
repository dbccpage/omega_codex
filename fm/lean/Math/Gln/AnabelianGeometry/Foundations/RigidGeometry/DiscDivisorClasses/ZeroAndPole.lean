import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Span
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ConstantReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def TwoPointFunctionExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (P P' : HPlace Ω F) (w : M.SpecialFibrePlace), M.Gd w → (∀ j, X.w j ≠ w) → M.PlaceReducesTo₂ P w → M.PlaceReducesTo₂ P' w → P ≠ P' →
        ∃ (f : F) (E : HDiv Ω F), IsPrincipalDivisorOf f E ∧ E P' = 1 ∧ E P = -1 ∧
          (∀ R, R ≠ P → R ≠ P' → (∀ j, ¬ M.PlaceReducesTo₂ R (X.w j)) → E R = 0) ∧
          ∀ j, (E.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) = 0
namespace DiscDivisorSpan
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
private def sup (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
theorem disc_divisor_class_mem_span (hM2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (E : HDiv Ω F)
    (hs : ∀ R ∈ E.support, ∃ j, M.PlaceReducesTo₂ R (X.w j))
    (hd : ∀ j, (E.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) = 0) :
    (QuotientAddGroup.mk E : Pic Ω F) ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)} := by
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  have hj : ∀ R, ∃ j, (R ∈ E.support → M.PlaceReducesTo₂ R (X.w j)) := fun R => by
    by_cases h : R ∈ E.support
    · obtain ⟨j, hj⟩ := hs R h; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose jR hjR using hj
  have huniq : ∀ R ∈ E.support, ∀ j, M.PlaceReducesTo₂ R (X.w j) ↔ j = jR R := by
    intro R hR j
    constructor
    · intro h
      have := ConstantReductionOnComponent.disc_eq_of_over hM2 X (jR R) R (X.w j) (hjR R hR) h
      exact X.pl.2.1 this
    · intro h; rw [h]; exact hjR R hR
  let S := AddSubgroup.closure {x : Pic Ω F | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)}
  have hgen : ∀ R ∈ E.support, df R (Q (jR R) 0) ∈ S := by
    intro R hR
    have hov := hjR R hR
    generalize jR R = J at hov ⊢
    obtain ⟨c, hc, hRc⟩ := DiscParameterValuation.ovr X Q hQ J R hov
    rw [hRc]
    exact AddSubgroup.subset_closure ⟨J, c, hc, rfl⟩
  have hE : (QuotientAddGroup.mk E : Pic Ω F) = ∑ R ∈ E.support, E R • df R (Q (jR R) 0) +
      ∑ j, (E.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) • (QuotientAddGroup.mk (Finsupp.single (Q j 0) 1) : Pic Ω F) := by
    have hd0 : ∀ j, (E.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) = ∑ R ∈ E.support, if jR R = j then E R else 0 := by
      intro j
      simp only [Finsupp.sum]
      apply Finset.sum_congr rfl
      intro R hR
      by_cases h : jR R = j
      · rw [if_pos ((huniq R hR j).2 h.symm), if_pos h]
      · rw [if_neg (fun h' => h ((huniq R hR j).1 h').symm), if_neg h]
    simp only [hd0, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, ← QuotientAddGroup.mk'_apply, map_sum]
    apply Finset.sum_congr rfl
    intro R _
    simp only [QuotientAddGroup.mk'_apply, df]
    rw [← smul_add, ← QuotientAddGroup.mk_add, sub_add_cancel, ← QuotientAddGroup.mk_zsmul, ← Finsupp.smul_single_one]
  rw [hE]
  refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun R hR => AddSubgroup.zsmul_mem _ (hgen R hR) _) ?_
  simp only [hd, zero_smul, Finset.sum_const_zero]
  exact AddSubgroup.zero_mem _
end DiscDivisorSpan
theorem discPointDifferenceSpan_isAwayFromConstantTerms : M2 → TwoPointFunctionExists → DiscPointDifferenceSpan := by
  intro hM2 hF l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hF l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD P P' w hw hP hP' => ?_⟩
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  by_cases hj : ∃ j, X.w j = w
  · obtain ⟨j, rfl⟩ := hj
    obtain ⟨c, hc, rfl⟩ := DiscParameterValuation.ovr X Q hQ j P hP
    obtain ⟨c', hc', rfl⟩ := DiscParameterValuation.ovr X Q hQ j P' hP'
    have e : df (Q j c) (Q j c') = df (Q j c) (Q j 0) - df (Q j c') (Q j 0) := by
      simp only [df, ← QuotientAddGroup.mk_sub]
      congr 1
      abel
    rw [e]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨j, c, hc, rfl⟩) (AddSubgroup.subset_closure ⟨j, c', hc', rfl⟩)
  push Not at hj
  by_cases hPP : P = P'
  · subst hPP
    have : df P P = 0 := by simp [df]
    rw [this]; exact AddSubgroup.zero_mem _
  obtain ⟨f, E, hDv, hE1, hE2, hE3, hE4⟩ := h0 k' hk r X Q hQ D fn hD P P' w hw hj hP hP' hPP
  let E0 : HDiv Ω F := E - Finsupp.single P' 1 + Finsupp.single P 1
  have hnotP : ∀ j, ¬ M.PlaceReducesTo₂ P (X.w j) := fun j h => hj j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j P w h hP).symm
  have hnotP' : ∀ j, ¬ M.PlaceReducesTo₂ P' (X.w j) := fun j h => hj j (ConstantReductionOnComponent.disc_eq_of_over hM2 X j P' w h hP').symm
  have hs : ∀ R ∈ E0.support, ∃ j, M.PlaceReducesTo₂ R (X.w j) := by
    intro R hR
    by_contra hno
    push Not at hno
    apply Finsupp.mem_support_iff.1 hR
    by_cases h1 : R = P
    · subst h1; simp [E0, hE2, Finsupp.single_apply, Ne.symm hPP]
    · by_cases h2 : R = P'
      · subst h2; simp [E0, hE1, Finsupp.single_apply, hPP]
      · simp [E0, hE3 R h1 h2 hno, Finsupp.single_apply, Ne.symm h1, Ne.symm h2]
  have hd : ∀ j, (E0.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) = 0 := by
    intro j
    have hlin : ∀ A B : HDiv Ω F, ((A + B).sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) =
        (A.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) + (B.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) :=
      fun A B => Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)
    have hneg : ∀ A : HDiv Ω F, ((-A).sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) =
        -(A.sum fun R n => if M.PlaceReducesTo₂ R (X.w j) then n else 0) := by
      intro A
      have := hlin A (-A)
      rw [add_neg_cancel, Finsupp.sum_zero_index] at this
      linarith
    simp only [E0, sub_eq_add_neg, hlin, hneg, hE4 j]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), if_neg (hnotP' j), if_neg (hnotP j)]
    simp
  have hmk : (QuotientAddGroup.mk E : Pic Ω F) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨f, hDv.1, hDv.2⟩
  have e : df P P' = QuotientAddGroup.mk E0 := by
    have h : E0 = (Finsupp.single P 1 - Finsupp.single P' 1) + E := by simp only [E0]; abel
    rw [h, QuotientAddGroup.mk_add, hmk, add_zero]
    rfl
  rw [e]
  exact DiscDivisorSpan.disc_divisor_class_mem_span hM2 X Q hQ E0 hs hd
end PadicSections.G.LocalCurveModels
