import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.CommonFixedVector

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix

theorem kolchinRankTwoFixedVector_holds : KolchinRankTwoFixedVector := by
  intro E _ H hH
  by_cases hall : ∀ h ∈ H, (h : Matrix (Fin 2) (Fin 2) E) = 1
  · refine ⟨Pi.single 0 1, ?_, fun h hm => by rw [hall h hm, Matrix.one_mulVec]⟩
    intro h0; have := congrFun h0 0; simp at this
  · push Not at hall
    obtain ⟨h, hm, hne⟩ := hall
    obtain ⟨v, hv, -, hfix⟩ := KolchinRankTwoFixed.setup H hH h hm hne
    exact ⟨v, hv, hfix⟩

theorem kolchinFixedLineStable_holds : KolchinFixedLineStable := by
  intro E _ H hH hbot
  obtain ⟨h, hm, hne⟩ : ∃ h ∈ H, (h : Matrix (Fin 2) (Fin 2) E) ≠ 1 := by
    by_contra hc; push Not at hc
    apply hbot
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx; exact Subtype.ext (hc x hx)
  obtain ⟨v, hv, hNv, hfix⟩ := KolchinRankTwoFixed.setup H hH h hm hne
  refine ⟨v, hv, hfix, fun g hg => ?_⟩
  set gm : Matrix (Fin 2) (Fin 2) E := (g : Matrix (Fin 2) (Fin 2) E) with hgm
  set gi : Matrix (Fin 2) (Fin 2) E := ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) E) :
    Matrix (Fin 2) (Fin 2) E) with hgi
  have hgi1 : gm * gi = 1 := by
    rw [hgm, hgi, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hig1 : gi * gm = 1 := by
    rw [hgm, hgi, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hc := hfix _ (hg h hm)
  simp only [Matrix.SpecialLinearGroup.coe_mul] at hc
  rw [← hgm, ← hgi] at hc
  have h1 : (h : Matrix (Fin 2) (Fin 2) E) *ᵥ (gi *ᵥ v) = gi *ᵥ v := by
    have := congrArg (fun x => gi *ᵥ x) hc
    simp only [Matrix.mulVec_mulVec] at this
    rw [Matrix.mulVec_mulVec]
    simpa only [← Matrix.mul_assoc, hig1, Matrix.one_mul] using this
  have hNu : ((h : Matrix (Fin 2) (Fin 2) E) - 1) *ᵥ (gi *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_self]
  obtain ⟨c, hcv⟩ := KolchinRankTwoLinear.line _ v _ (sub_ne_zero.mpr hne) hv hNv hNu
  have hv' : v = c • (gm *ᵥ v) := by
    have : gm *ᵥ (gi *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hgi1, Matrix.one_mulVec]
    rw [← Matrix.mulVec_smul, ← hcv, this]
  have hc0 : c ≠ 0 := by
    intro h0; apply hv; rw [hv', h0, zero_smul]
  refine ⟨c⁻¹, ?_⟩
  rw [hv', smul_smul, inv_mul_cancel₀ hc0, one_smul, ← hv']

theorem pow_tr {E : Type} [Field E] (g : Matrix (Fin 2) (Fin 2) E) (hd : g.det = 1) (b : E)
    (hb : b ≠ 0) (ht : Matrix.trace g = b + b⁻¹) :
    ∀ n : ℕ, Matrix.trace (g ^ n) = b ^ n + b⁻¹ ^ n := by
  have ch : g * g = Matrix.trace g • g - 1 := by rw [KolchinRankTwoLinear.sq_eq, hd, one_smul]
  have hrec : ∀ n : ℕ, Matrix.trace (g ^ (n + 2)) =
      Matrix.trace g * Matrix.trace (g ^ (n + 1)) - Matrix.trace (g ^ n) := by
    intro n
    have : g ^ (n + 2) = Matrix.trace g • g ^ (n + 1) - g ^ n := by
      rw [pow_add, pow_two, ch, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
    rw [this, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have key : ∀ n : ℕ, Matrix.trace (g ^ n) = b ^ n + b⁻¹ ^ n ∧
      Matrix.trace (g ^ (n + 1)) = b ^ (n + 1) + b⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp; norm_num
      · simpa using ht
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.1, ih.2, ht]
      have hbc : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
      linear_combination (b⁻¹ ^ n + b ^ n) * hbc
  exact fun n => (key n).1

theorem TrLine_holds : TrLine := by
  intro E _ g v b hv hgv
  set gm : Matrix (Fin 2) (Fin 2) E := (g : Matrix (Fin 2) (Fin 2) E) with hgm
  have hd : gm.det = 1 := Matrix.SpecialLinearGroup.det_coe g
  have hb : b ≠ 0 := by
    intro h0
    apply hv
    have hig1 : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * gm = 1 := by
      rw [hgm, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    calc v = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * gm) *ᵥ v := by
          rw [hig1, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hgv, h0, zero_smul, Matrix.mulVec_zero]
  refine ⟨hb, ?_⟩
  have ch : gm * gm = Matrix.trace gm • gm - 1 := by rw [KolchinRankTwoLinear.sq_eq, hd, one_smul]
  have e := congrArg (fun M => M *ᵥ v) ch
  rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_smul, hgv, Matrix.sub_mulVec,
    Matrix.smul_mulVec, hgv, Matrix.one_mulVec, smul_smul, smul_smul] at e
  have e2 : (b * b - Matrix.trace gm * b + 1) • v = 0 := by
    rw [sub_add, sub_smul, e, sub_smul, one_smul]; abel
  have e3 : b * b - Matrix.trace gm * b + 1 = 0 := by
    rcases smul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hv
  have ht : Matrix.trace gm = b + b⁻¹ := by
    field_simp
    linear_combination -e3
  exact pow_tr gm hd b hb ht

theorem TrPow_holds : TrPow := by
  intro E _ _ g
  set gm : Matrix (Fin 2) (Fin 2) E := (g : Matrix (Fin 2) (Fin 2) E) with hgm
  have hd : gm.det = 1 := Matrix.SpecialLinearGroup.det_coe g
  obtain ⟨b, hroot⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : E) * Polynomial.X ^ 2 + Polynomial.C (-Matrix.trace gm) * Polynomial.X +
      Polynomial.C 1) (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  simp [Polynomial.IsRoot] at hroot
  have hb : b ≠ 0 := by
    intro h0; rw [h0] at hroot; simp at hroot
  refine ⟨b, hb, pow_tr gm hd b hb ?_⟩
  field_simp
  linear_combination -hroot

end FunctionFieldLFunctionRoots
end G
end PadicSections
