import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.GroupRank
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem flat_meas {P : Finset (Kind B)} (hy : Hy W c i M P) {k : ℕ} (ms : Fin k → ℕ) (κ : Fin (∑ j, ms j) → Kind B)
    (hκ : ∀ a, κ a ∈ P) :
    Measurable fun u : Fin (∑ j, ms j) → ℝ =>
      innerPairFactors W ms (fun a => pt W i M (κ a) (u a)) * ∏ a, wt W c i (pt W i M (κ a) (u a)) := by
  have h1 : ∀ a b : Fin (∑ j, ms j), Measurable fun u : Fin (∑ j, ms j) → ℝ =>
      if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
        pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else (1 : ℂ) := by
    intro a b
    by_cases h : a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1
    · have e : (fun u : Fin (∑ j, ms j) → ℝ => if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
          pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else (1 : ℂ))
          = fun u => pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) := funext fun u => if_pos h
      rw [e]
      exact Measurable.comp (g := fun q : ℝ × ℝ => pfG W 0 (pt W i M (κ a) q.1) (pt W i M (κ b) q.2))
        (f := fun u : Fin (∑ j, ms j) → ℝ => (u a, u b)) (hy.pm _ (hκ a) _ (hκ b))
        ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
    · have e : (fun u : Fin (∑ j, ms j) → ℝ => if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
          pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else (1 : ℂ)) = fun _ => 1 :=
        funext fun u => if_neg h
      rw [e]; exact measurable_const
  have h2 : Measurable fun u : Fin (∑ j, ms j) → ℝ => innerPairFactors W ms (fun a => pt W i M (κ a) (u a)) := by
    unfold innerPairFactors
    exact Finset.measurable_prod (f := fun a (u : Fin (∑ j, ms j) → ℝ) =>
      ∏ b, if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
        pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else (1 : ℂ)) _
      fun a _ => Finset.measurable_prod (f := fun b (u : Fin (∑ j, ms j) → ℝ) =>
        if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
          pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else (1 : ℂ)) _ fun b _ => h1 a b
  have h3 : Measurable fun u : Fin (∑ j, ms j) → ℝ => ∏ a, wt W c i (pt W i M (κ a) (u a)) :=
    Finset.measurable_prod (f := fun a (u : Fin (∑ j, ms j) → ℝ) => wt W c i (pt W i M (κ a) (u a))) _
      fun a _ => (hy.wm _ (hκ a)).comp (measurable_pi_apply a)
  exact h2.mul h3

theorem flat_bd {P : Finset (Kind B)} (hy : Hy W c i M P) : ∃ Fb : ℕ → ℝ, (∀ N, 0 ≤ Fb N) ∧
    ∀ {k : ℕ} (ms : Fin k → ℕ) (κ : Fin (∑ j, ms j) → Kind B), (∀ a, κ a ∈ P) →
      ∀ u : Fin (∑ j, ms j) → ℝ, (∀ a, u a ∈ rng W c i (κ a)) →
        ‖innerPairFactors W ms (fun a => pt W i M (κ a) (u a)) * ∏ a, wt W c i (pt W i M (κ a) (u a))‖ ≤ Fb (∑ j, ms j) := by
  obtain ⟨Kw, hKw⟩ := hy.wb
  obtain ⟨Kp, hKp⟩ := hy.pb
  refine ⟨fun N => (max Kp 1) ^ (N * N) * (max Kw 1) ^ N, fun N => by positivity, ?_⟩
  intro k ms κ hκ u hu
  have h1 : ‖innerPairFactors W ms (fun a => pt W i M (κ a) (u a))‖ ≤ (max Kp 1) ^ ((∑ j, ms j) * (∑ j, ms j)) := by
    unfold innerPairFactors
    rw [norm_prod]
    calc ∏ a, ‖∏ b, (if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
          pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else 1)‖
        ≤ ∏ _a : Fin (∑ j, ms j), (max Kp 1) ^ (∑ j, ms j) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => ?_)
          rw [norm_prod]
          calc ∏ b, ‖(if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
                pfG W 0 (pt W i M (κ a) (u a)) (pt W i M (κ b) (u b)) else 1)‖
              ≤ ∏ _b : Fin (∑ j, ms j), max Kp 1 := by
                refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => ?_)
                split_ifs
                · exact (hKp _ (hκ a) _ (hκ b) _ (hu a) _ (hu b)).trans (le_max_left _ _)
                · simp
            _ = (max Kp 1) ^ (∑ j, ms j) := by simp
      _ = (max Kp 1) ^ ((∑ j, ms j) * (∑ j, ms j)) := by simp [pow_mul]
  have h2 : ‖∏ a, wt W c i (pt W i M (κ a) (u a))‖ ≤ (max Kw 1) ^ (∑ j, ms j) := by
    rw [norm_prod]
    calc ∏ a, ‖wt W c i (pt W i M (κ a) (u a))‖ ≤ ∏ _a : Fin (∑ j, ms j), max Kw 1 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => (hKw _ (hκ a) _ (hu a)).trans (le_max_left _ _))
      _ = _ := by simp
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

def FlattenedNestedIntegral (e₂ : ℝ) {r : ℕ} (s : Finset (Fin r)) (F : List (Grp B) → ℂ) (ms : Fin (s.card + 1) → ℕ)
    (κ : Fin (∑ j, ms j) → Kind B) : ℂ :=
  (∏ j, ((ms j).factorial : ℂ))⁻¹ * (((2 * Real.pi : ℂ) ^ ((∑ j, ms j) + s.card))⁻¹ *
    ∫ θ' : Fin s.card → ℝ, gD W i e₂ θ' * ∫ t in Set.univ.pi fun a => rng W c i (κ a),
      innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
        F (groupsOfFlatConfig ms (gv W i s (θf s θ')) fun a => pt W i M (κ a) (t a)))

theorem cov {r : ℕ} (s : Finset (Fin r)) (f : (s → ℝ) → ℂ) :
    ∫ θ : s → ℝ, f θ = ∫ θ' : Fin s.card → ℝ, f (θf s θ') :=
  ((volume_measurePreserving_piCongrLeft (fun _ : s => ℝ) (eθ s)).integral_comp' f).symm

end ArtinGaloisProofs.A6Nest
