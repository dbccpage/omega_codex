import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

def EmbeddingNormValuation (b : ConstantFieldWithResidueMap l Ω κ) : Valuation Ω NNReal where
  toFun c := ‖b.j c‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [nnnorm_mul]
  map_add_le_max' x y := by
    show ‖b.j (x + y)‖₊ ≤ max ‖b.j x‖₊ ‖b.j y‖₊
    rw [map_add, ← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, coe_nnnorm, coe_nnnorm]
    exact IsUltrametricDist.norm_add_le_max _ _

theorem coe_embeddingNormValuation (b : ConstantFieldWithResidueMap l Ω κ) (c : Ω) : (EmbeddingNormValuation b c : ℝ) = ‖b.j c‖ := coe_nnnorm _

theorem embeddingNormValuation_le_one_iff (b : ConstantFieldWithResidueMap l Ω κ) (c : Ω) : EmbeddingNormValuation b c ≤ 1 ↔ c ∈ b.O := by
  rw [← NNReal.coe_le_coe, coe_embeddingNormValuation, NNReal.coe_one, b.ok.2.2.1]

theorem embeddingNormValuation_eq_one_of_residue_ne_zero (b : ConstantFieldWithResidueMap l Ω κ) (c : b.O) (hc : b.r c ≠ 0) : EmbeddingNormValuation b (c : Ω) = 1 := by
  have := b.ok.1.2.2
  have hu : IsUnit c := (isUnit_map_iff b.r c).1 (Ne.isUnit hc)
  obtain ⟨u, rfl⟩ := hu
  have h1 : EmbeddingNormValuation b ((u : b.O) : Ω) ≤ 1 := (embeddingNormValuation_le_one_iff b _).2 (u : b.O).2
  have h2 : EmbeddingNormValuation b (((u⁻¹ : b.Oˣ) : b.O) : Ω) ≤ 1 := (embeddingNormValuation_le_one_iff b _).2 (u⁻¹ : b.Oˣ).1.2
  have h3 : ((u : b.O) : Ω) * (((u⁻¹ : b.Oˣ) : b.O) : Ω) = 1 := by
    exact congrArg Subtype.val (Units.mul_inv u)
  have h4 := congrArg (EmbeddingNormValuation b) h3
  rw [map_mul, map_one] at h4
  refine le_antisymm h1 ?_
  calc (1 : NNReal) = EmbeddingNormValuation b ((u : b.O) : Ω) * EmbeddingNormValuation b (((u⁻¹ : b.Oˣ) : b.O) : Ω) := h4.symm
    _ ≤ EmbeddingNormValuation b ((u : b.O) : Ω) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

variable {r : ℕ}

theorem valuation_eval_le_gaussNorm (b : ConstantFieldWithResidueMap l Ω κ) (p : MvPolynomial (Fin r) Ω) (G : NNReal)
    (hG : ∀ μ, EmbeddingNormValuation b (p.coeff μ) ≤ G) (c : Fin r → Ω) (hc : ∀ j, EmbeddingNormValuation b (c j) ≤ 1) :
    EmbeddingNormValuation b (MvPolynomial.eval c p) ≤ G := by
  rw [MvPolynomial.eval_eq']
  refine Valuation.map_sum_le _ fun μ _ => ?_
  rw [map_mul, map_prod]
  calc EmbeddingNormValuation b (p.coeff μ) * ∏ i, EmbeddingNormValuation b (c i ^ μ i) ≤ G * 1 :=
        mul_le_mul' (hG μ) (Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hc i) _)
    _ = G := mul_one G


theorem exists_eval_attains_gaussNorm (b : ConstantFieldWithResidueMap l Ω κ) (p : MvPolynomial (Fin r) Ω) :
    ∃ c : Fin r → Ω, (∀ j, EmbeddingNormValuation b (c j) ≤ 1) ∧
      ∀ μ, EmbeddingNormValuation b (p.coeff μ) ≤ EmbeddingNormValuation b (MvPolynomial.eval c p) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have : Infinite κ := inferInstance
  by_cases hp : p = 0
  · exact ⟨0, fun j => by simp, fun μ => by simp [hp]⟩
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨μ₀, hμ₀, hmax⟩ := p.support.exists_max_image (fun μ => EmbeddingNormValuation b (p.coeff μ)) hne
  set d := p.coeff μ₀ with hddef
  have hd : d ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hμ₀
  have hwd : EmbeddingNormValuation b d ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have hmax' : ∀ μ, EmbeddingNormValuation b (p.coeff μ) ≤ EmbeddingNormValuation b d := fun μ => by
    by_cases hμ : μ ∈ p.support
    · exact hmax μ hμ
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hμ, map_zero]; exact zero_le
  have hcO : ∀ μ, d⁻¹ * p.coeff μ ∈ b.O := fun μ => (embeddingNormValuation_le_one_iff b _).1 (by
    rw [map_mul, map_inv₀]
    calc (EmbeddingNormValuation b d)⁻¹ * EmbeddingNormValuation b (p.coeff μ) ≤ (EmbeddingNormValuation b d)⁻¹ * EmbeddingNormValuation b d :=
          mul_le_mul_right (hmax' μ) _
      _ = 1 := inv_mul_cancel₀ hwd)
  let q : MvPolynomial (Fin r) κ := ∑ μ ∈ p.support, MvPolynomial.monomial μ (b.r ⟨_, hcO μ⟩)
  have hq0 : q.coeff μ₀ = 1 := by
    simp only [q]
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single μ₀ (fun μ _ hμ => by
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hμ]) (fun h => absurd hμ₀ h), CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
    have h1 : (⟨d⁻¹ * p.coeff μ₀, hcO μ₀⟩ : b.O) = 1 := Subtype.ext (inv_mul_cancel₀ hd)
    rw [h1, map_one]
  have hqne : q ≠ 0 := fun h => by
    have := hq0; rw [h, CompatibilityTheory.MvPolynomial.coeff_zero] at this; exact zero_ne_one this
  obtain ⟨cb, hcb⟩ : ∃ cb : Fin r → κ, MvPolynomial.eval cb q ≠ 0 := by
    by_contra h
    push Not at h
    exact hqne (MvPolynomial.funext fun x => by rw [h x, map_zero])
  choose o ho using fun j => b.ok.2.1 (cb j)
  refine ⟨fun j => (o j : Ω), fun j => (embeddingNormValuation_le_one_iff b _).2 (o j).2, fun μ => ?_⟩
  let E : b.O := ∑ μ ∈ p.support, ⟨_, hcO μ⟩ * ∏ i, o i ^ μ i
  have hE : (E : Ω) = d⁻¹ * MvPolynomial.eval (fun j => (o j : Ω)) p := by
    rw [CompatibilityTheory.MvPolynomial.eval_eq', Finset.mul_sum]
    simp only [E]
    push_cast
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have hrE : b.r E = MvPolynomial.eval cb q := by
    simp only [E, q, map_sum, map_mul, map_prod, map_pow, ho, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hw1 : EmbeddingNormValuation b (E : Ω) = 1 := embeddingNormValuation_eq_one_of_residue_ne_zero b E (hrE ▸ hcb)
  have h2 : MvPolynomial.eval (fun j => (o j : Ω)) p = d * (E : Ω) := by
    rw [hE, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [h2, map_mul, hw1, mul_one]
  exact hmax' μ

end
end PadicSections.G.LocalCurveModels
