import Gln.ForMathlib.NumberTheory.HeckeLFunction.Statement
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.ConstantTerm
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.FunctionalEquation
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Unfolding

noncomputable section
namespace HeckeLFunction
open NumberField Complex AlgebraicNumberTheory AnalyticNumberTheory HeckeCharacter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma isCompletion_of_weakFEPair {m : Ideal (𝓞 K)} {T : InfinityType K} {ψ : Ideal (𝓞 K) →*₀ ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (P : WeakFEPair ℂ) (hk : P.k = 1)
    (h : ∀ s : ℂ, 1 < s.re →
      mellin (fun x => P.f x - P.f₀) s = κ * ((level m : ℂ) ^ (s / 2) * T.gammaFactor s * LSeries (normCoeff ψ) s))
    (hg : P.ε * P.g₀ = P.f₀) :
    IsCompletion m T ψ (fun s => (κ : ℂ)⁻¹ * P.Λ₀ s) ((κ : ℂ)⁻¹ * P.f₀) := by
  have hN := entireBoundedInStrips_of_weakFEPair P
  refine ⟨⟨hN.diff.const_mul _, fun a b => ?_⟩, fun s hs => (hasSum_LSeries_normCoeff ψ (norm_apply_le_one_of_infinityType hm hψ) s hs).1,
    fun s hs => ?_⟩
  · obtain ⟨C, hC⟩ := hN.bdd a b
    exact ⟨‖(κ : ℂ)⁻¹‖ * C, fun s h1 h2 => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC s h1 h2) (norm_nonneg _)⟩
  · have hs' : P.k < s.re := hk.symm ▸ hs
    have hM : mellin (fun x => P.f x - P.f₀) s = P.Λ s := (P.hasMellin hs').2
    rw [h s hs, WeakFEPair.Λ, hk] at hM
    simp only [ofReal_one, smul_eq_mul] at hM
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    field_simp
    have hn : (s - 1)⁻¹ + (1 - s)⁻¹ = 0 := by rw [← neg_sub s 1, inv_neg, add_neg_cancel]
    linear_combination -hM + (1 / (1 - s)) * hg + P.f₀ * hn

theorem hecke_functional_equation (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K))
    (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hT : T.IsNormalized)
    (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) :
    ∃ (Λ₀ Λ₀' : ℂ → ℂ) (c W : ℂ), IsCompletion m T ψ Λ₀ c ∧ IsCompletion m T.neg (conjChar ψ) Λ₀' c ∧
      (∀ s, Λ₀ s = W * Λ₀' (1 - s)) ∧ ‖W‖ = 1 ∧ (c ≠ 0 ↔ IsTrivialChar ψ) ∧ (IsTrivialChar ψ → W = 1) ∧
      (∃ β 𝔠, IsGaussSumData m β 𝔠) ∧ ∀ β 𝔠, IsGaussSumData m β 𝔠 → W = heckeRootNumber m T ψ β 𝔠 := by
  obtain ⟨β, c, ha, -⟩ := exists_isGaussSumData m m hm hm
  obtain ⟨rep, hrep⟩ := exists_isClassRepresentatives m hm
  have hfe := thetaSum_one_div m T ψ hm hψ hT hp β c ha rep hrep
  obtain ⟨κ, hκ, hunf⟩ := exists_mellin_thetaSum_eq (K := K)
  have hψ' := isHeckeCharacter_conjChar hψ
  have hT' := hT.neg
  have hroot : ‖heckeRootNumber m T ψ β c‖ = 1 := norm_heckeRootNumber m T ψ hm hψ hp β c ha
  let P : WeakFEPair ℂ :=
    { f := thetaSum m T ψ rep
      g := thetaSum m T.neg (conjChar ψ) rep
      k := 1
      ε := heckeRootNumber m T ψ β c
      f₀ := thetaConstantTerm m T ψ rep
      g₀ := thetaConstantTerm m T.neg (conjChar ψ) rep
      hf_int := (continuousOn_thetaSum m T ψ hm hψ rep hrep).locallyIntegrableOn measurableSet_Ioi
      hg_int := (continuousOn_thetaSum m T.neg _ hm hψ' rep hrep).locallyIntegrableOn measurableSet_Ioi
      hk := one_pos
      hε := norm_pos_iff.mp (hroot ▸ one_pos)
      h_feq := fun x hx => by simpa using hfe x hx
      hf_top := thetaSum_sub_isBigO m T ψ hm hψ rep hrep
      hg_top := thetaSum_sub_isBigO m T.neg _ hm hψ' rep hrep }
  have htriv : P.ε * P.g₀ = P.f₀ ∧ P.g₀ = P.f₀ ∧ (P.f₀ ≠ 0 ↔ IsTrivialChar ψ) := by
    show heckeRootNumber m T ψ β c * thetaConstantTerm m T.neg (conjChar ψ) rep = thetaConstantTerm m T ψ rep ∧ thetaConstantTerm m T.neg (conjChar ψ) rep = thetaConstantTerm m T ψ rep ∧
      (thetaConstantTerm m T ψ rep ≠ 0 ↔ IsTrivialChar ψ)
    by_cases h : IsTrivialChar ψ
    · rw [IsTrivialChar.heckeRootNumber_eq_one m T ψ hm hψ hT h β c ha, (thetaConstantTerm_of_isTrivialChar m T ψ hm hψ hT rep hrep h).1,
        (thetaConstantTerm_of_isTrivialChar m T.neg (conjChar ψ) hm hψ' hT' rep hrep (isTrivialChar_conjChar_iff.mpr h)).1]
      simp [h, Fintype.card_ne_zero]
    · rw [thetaConstantTerm_eq_zero m T ψ hm hψ hT rep hrep h, thetaConstantTerm_eq_zero m T.neg (conjChar ψ) hm hψ' hT' rep hrep (isTrivialChar_conjChar_iff.not.mpr h)]
      simp [h]
  have hsymm : P.symm.ε * P.symm.g₀ = P.symm.f₀ := by
    show P.ε⁻¹ * P.f₀ = P.g₀
    rw [← htriv.1, inv_mul_cancel_left₀ P.hε]
  have h2 := isCompletion_of_weakFEPair (m := m) (T := T.neg) (ψ := conjChar ψ) hκ hm hψ' P.symm rfl
    (hunf m T.neg (conjChar ψ) hm hψ' hT' rep hrep) hsymm
  have he : P.symm.f₀ = P.f₀ := htriv.2.1
  rw [he] at h2
  refine ⟨_, _, _, heckeRootNumber m T ψ β c, isCompletion_of_weakFEPair hκ hm hψ P rfl (hunf m T ψ hm hψ hT rep hrep) htriv.1, h2,
    fun s => ?_, hroot, ?_, fun h => IsTrivialChar.heckeRootNumber_eq_one m T ψ hm hψ hT h β c ha, ⟨β, c, ha⟩,
    fun β' c' ha' => heckeRootNumber_eq_of_isGaussSumData m T ψ hm hψ β β' c c' ha ha'⟩
  · have := P.functional_equation₀ (1 - s)
    simp only [show P.k = 1 from rfl, ofReal_one, sub_sub_cancel, smul_eq_mul] at this
    rw [this]
    show _ * (heckeRootNumber m T ψ β c * _) = heckeRootNumber m T ψ β c * _
    ring
  · rw [mul_ne_zero_iff, ← htriv.2.2]
    simp [hκ.ne']

example : FunctionalEquationStatement := hecke_functional_equation

end HeckeLFunction
