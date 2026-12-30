import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.RationalFunctionNormalization
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Statement
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_lift_red_eq_single (hc : CharP κ l) (β : ∀ i, M.Fb i) (i : Fin M.n) :
    ∃ w : F, (∀ j, w ∈ M.V j) ∧ M.red i w = β i ∧ ∀ j, j ≠ i → M.red j w = 0 := by
  obtain ⟨⟨z, hz⟩, hzβ⟩ := (M.rd i).2.2.1 (β i)
  obtain ⟨w, hwV, hwi, hwj⟩ := exists_weak_approximation_integral M hc i hz
  refine ⟨w, hwV, ?_, fun j hj => ?_⟩
  · have : M.R i (⟨w, hwV i⟩ - ⟨z, hz⟩) = 0 := (residueMap_eq_zero_iff₃ M i _).2 hwi
    rw [map_sub, sub_eq_zero] at this
    rw [reduction_eq_residueMap M i (hwV i), this, hzβ]
  · rw [reduction_eq_residueMap M j (hwV j)]; exact (residueMap_eq_zero_iff₃ M j _).2 (hwj j hj)

theorem valuation_eq_valuation_algebraMap_of_aeval_eq (i : Fin M.n) {r : F} {c : Ω} {P Q : Polynomial b.O} (hP : P.map b.r ≠ 0)
    (hQ : Q.map b.r ≠ 0)
    (h : r * aeval M.t (Q.map b.O.subtype) = algebraMap Ω F c * aeval M.t (P.map b.O.subtype)) :
    (M.V i).valuation r = (M.V i).valuation (algebraMap Ω F c) := by
  have h2 := congrArg (M.V i).valuation h
  rw [map_mul, map_mul, ← polynomialEvalValuationRing_coe M i, ← polynomialEvalValuationRing_coe M i, polynomialEvalValuationRing_unit M i hP,
    polynomialEvalValuationRing_unit M i hQ, mul_one, mul_one] at h2
  exact h2


theorem sum_residueDegree_le_finrank (hc : CharP κ l) :
    ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) ≤ Module.finrank Ω⟮M.t⟯ F := by
  have hFin : FiniteDimensional Ω⟮M.t⟯ F := (PadicSections.G.HR.of_transc M.ff.1 M.ff.2.1).2
  haveI hFb : ∀ i, FiniteDimensional κ⟮M.red i M.t⟯ (M.Fb i) :=
    fun i => (PadicSections.G.HR.of_transc (M.rd i).1 (transcendental_reduction_coordinate₂ M i)).2
  let β : ∀ i, Module.Basis (Fin (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i))) κ⟮M.red i M.t⟯ (M.Fb i) :=
    fun i => Module.finBasis _ _
  have hw : ∀ p : (Σ i, Fin (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i))), ∃ w : F,
      (∀ j, w ∈ M.V j) ∧ M.red p.1 w = β p.1 p.2 ∧ ∀ j, j ≠ p.1 → M.red j w = 0 := fun p =>
    exists_lift_red_eq_single M hc (fun i => if h : i = p.1 then h ▸ β p.1 p.2 else 0) p.1 |>.imp
      fun w hw => ⟨hw.1, by simpa using hw.2.1, hw.2.2⟩
  choose w hwV hwred hwz using hw
  have hli : LinearIndependent Ω⟮M.t⟯ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    have hgF : ∀ p, g p ≠ 0 → (g p : F) ≠ 0 := fun p hp h => hp (Subtype.ext h)
    have hrep : ∀ p, g p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ∃ P Q : Polynomial b.O, P.map b.r ≠ 0 ∧
        Q.map b.r ≠ 0 ∧ (g p : F) * aeval M.t (Q.map b.O.subtype) =
          algebraMap Ω F c * aeval M.t (P.map b.O.subtype) :=
      fun p hp => exists_primitive_fraction_form M p.1 (g p).2 (hgF p hp)
    choose! c hc0 P Q hP hQ hrel using hrep
    set S := Finset.univ.filter (fun p => g p ≠ 0) with hS
    have hSne : S.Nonempty := by obtain ⟨p, hp⟩ := hne; exact ⟨p, by simp [hS, hp]⟩
    obtain ⟨p0, hp0S, hmax⟩ := S.exists_max_image (fun p => ‖b.j (c p)‖) hSne
    have hp0 : g p0 ≠ 0 := (Finset.mem_filter.1 hp0S).2
    set i0 := p0.1 with hi0
    set C0 := c p0 with hC0
    have hC00 : C0 ≠ 0 := hc0 p0 hp0
    have hC0F : algebraMap Ω F C0 ≠ 0 := (_root_.map_ne_zero _).2 hC00
    have hvC0 : (M.V i0).valuation (algebraMap Ω F C0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact hC0F
    set e : _ → F := fun p => (g p : F) / algebraMap Ω F C0 with he
    have hemem : ∀ p, e p ∈ M.V i0 := by
      intro p
      by_cases hp : g p = 0
      · simp [he, hp]
      rw [← ValuationSubring.valuation_le_one_iff, he]
      simp only
      rw [map_div₀, valuation_eq_valuation_algebraMap_of_aeval_eq M i0 (hP p hp) (hQ p hp) (hrel p hp), ← map_div₀, ← map_div₀,
        valuation_algebraMap_le_one_iff_norm, map_div₀, norm_div]
      have h1 := hmax p (by simp [hS, hp])
      have h2 : 0 < ‖b.j C0‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hC00)
      rw [div_le_one h2]; exact h1
    have heK : ∀ p, e p ∈ Ω⟮M.t⟯ := fun p => div_mem (g p).2 (IntermediateField.algebraMap_mem _ C0)
    have he0 : M.R i0 ⟨e p0, hemem p0⟩ ≠ 0 := by
      rw [residueMap_ne_zero_iff₂]
      simp only [he]
      rw [map_div₀, valuation_eq_valuation_algebraMap_of_aeval_eq M i0 (hP p0 hp0) (hQ p0 hp0) (hrel p0 hp0), div_self hvC0]
    have hsum0 : ∑ p, e p * w p = 0 := by
      have : ∑ p, (g p : F) * w p = 0 := by
        rw [← hg]; simp [IntermediateField.smul_def]
      simp only [he, div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
    have hV : (∑ p, (⟨e p, hemem p⟩ : M.V i0) * ⟨w p, hwV p i0⟩) = 0 := by
      apply Subtype.ext; simpa using hsum0
    have hR := congrArg (M.R i0) hV
    rw [map_sum, map_zero, Fintype.sum_sigma] at hR
    simp only [map_mul] at hR
    rw [Finset.sum_eq_single i0] at hR
    · have hd : ∀ k, M.red i0 (e ⟨i0, k⟩) ∈ κ⟮M.red i0 M.t⟯ :=
        fun k => reduction_mem_adjoin_reduction M i0 (heK _) (hemem _)
      have hrel2 : ∑ k, (⟨M.red i0 (e ⟨i0, k⟩), hd k⟩ : κ⟮M.red i0 M.t⟯) • β i0 k = 0 := by
        rw [← hR]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [IntermediateField.smul_def]
        simp only
        rw [← reduction_eq_residueMap M i0 (hemem _), ← reduction_eq_residueMap M i0 (hwV _ i0)]
        rw [hwred ⟨i0, k⟩, smul_eq_mul]
      have := (Fintype.linearIndependent_iff.1 (β i0).linearIndependent) _ hrel2 p0.2
      apply he0
      have h3 := congrArg Subtype.val this
      simp only [ZeroMemClass.coe_zero] at h3
      rw [← reduction_eq_residueMap M i0 (hemem _)]
      exact h3
    · intro j _ hj
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [← reduction_eq_residueMap M i0 (hwV _ i0), hwz ⟨j, k⟩ i0 (Ne.symm hj), mul_zero]
    · simp
  have := hli.fintype_card_le_finrank
  simpa [Fintype.card_sigma] using this

end

theorem residueDegreeSumInequality_holds (h0 : M0) : ResidueDegreeSumInequality := by
  intro l _ Ω κ F _ _ _ _ b M
  exact sum_residueDegree_le_finrank M ((h0 l Ω F).2 κ b).1

end PadicSections.G.LocalCurveModels
