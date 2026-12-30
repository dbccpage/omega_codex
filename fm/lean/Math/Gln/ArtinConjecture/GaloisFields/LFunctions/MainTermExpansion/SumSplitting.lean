import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Holomorphy
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem psiE_eq_zero_of_eq_of_ne (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (i : Fam Tw)
    {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k) (s : Fin m' → ℂ) (u : Fin m → ℂ)
    (a a' : Fin m) (h : a ≠ a') (hπ : π a = π a') (hu : u a = u a') : PsiE T Tw n gc R i π x π' s u = 0 := by
  have h0 : (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else (1 : ℂ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ a') ?_
    rw [if_pos ⟨h, hπ⟩, hu, sub_self]
  unfold PsiE
  simp only [h0, mul_zero, zero_mul]

theorem integral_empty {ι : Type} [Fintype ι] [IsEmpty ι] (F : (ι → ℝ) → ℂ) (t₀ : ι → ℝ) :
    ∫ t : ι → ℝ, F t = F t₀ := by
  have h1 : (volume : Measure (ι → ℝ)) = Measure.dirac t₀ := by
    rw [volume_pi]; exact Measure.pi_of_empty _ t₀
  rw [h1, integral_dirac]

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem sum_split {α : Type} [Fintype α] (P Q : α → Prop) (g : α → ℂ) :
    ∑ μ, (if P μ then g μ else 0) = ∑ μ, (if P μ ∧ Q μ then g μ else 0) + ∑ μ, (if P μ ∧ ¬ Q μ then g μ else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hP : P μ <;> by_cases hQ : Q μ <;> simp [hP, hQ]

theorem sum_main {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k)
    (hsum : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b)) (g : (Fin m → Option (Fin m')) → ℂ) :
    ∑ μ, (if (∀ a b, μ a = some b → π a = π' b) ∧ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then g μ else 0) =
      ∑ e ∈ FormMatchings π π', g (fun a => some (e a)) := by
  have hφ : Function.Injective (fun (e : Fin m ≃ Fin m') (a : Fin m) => some (e a)) := by
    intro e e' h
    exact Equiv.ext fun a => by simpa using congrFun h a
  rw [← Finset.sum_image (f := g) (fun e _ e' _ h => hφ h), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hc, hs, hi⟩
    let f : Fin m → Fin m' := fun a => (μ a).get (hs a)
    have hf : ∀ a, μ a = some (f a) := fun a => (Option.some_get (hs a)).symm
    have finj : Function.Injective f := by
      intro a a' h
      apply hi
      rw [hf a, hf a', h]
    have fsurj : Function.Surjective f := by
      by_contra hns
      simp only [Function.Surjective, not_forall, not_exists] at hns
      obtain ⟨b₀, hb₀⟩ := hns
      have h1 : ∑ a, (base T).rank (π a) = ∑ b ∈ Finset.univ.image f, (base T).rank (π' b) := by
        rw [Finset.sum_image (fun a _ a' _ h => finj h)]
        exact Finset.sum_congr rfl fun a _ => by rw [hc a (f a) (hf a)]
      have hins : b₀ ∉ Finset.univ.image f := by simp [hb₀]
      have h2a := Finset.sum_insert (f := fun b => (base T).rank (π' b)) hins
      have h2b := Finset.sum_le_sum_of_subset (f := fun b => (base T).rank (π' b))
        (Finset.subset_univ (insert b₀ (Finset.univ.image f)))
      have h3 : 1 ≤ (base T).rank (π' b₀) := (π' b₀).out.1.pos
      omega
    let e : Fin m ≃ Fin m' := Equiv.ofBijective f ⟨finj, fsurj⟩
    refine ⟨e, ?_, ?_⟩
    · unfold FormMatchings
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun a => (hc a (f a) (hf a)).symm⟩
    · funext a; exact (hf a).symm
  · rintro ⟨e, he, rfl⟩
    unfold FormMatchings at he
    rw [Finset.mem_filter] at he
    refine ⟨fun a b h => ?_, fun a => rfl, fun a a' h => ?_⟩
    · simp only [Option.some.injEq] at h
      rw [← h, he.2 a]
    · simp only [Option.some.injEq] at h
      exact e.injective h

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem sum_ite_split {α : Type} [Fintype α] (F : α → ℂ) (Q : α → Prop) [DecidablePred Q] :
    ∑ μ, F μ = ∑ μ, (if Q μ then F μ else 0) + ∑ μ, (if ¬ Q μ then F μ else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hQ : Q μ <;> simp [hQ]

theorem sum_main' {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k)
    (hsum : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b)) (F : (Fin m → Option (Fin m')) → ℂ)
    (hF : ∀ μ, ¬ (∀ a b, μ a = some b → π a = π' b) → F μ = 0) :
    ∑ μ, (if ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then F μ else 0) =
      ∑ e ∈ FormMatchings π π', F (fun a => some (e a)) := by
  rw [← sum_main (T := T) π π' hsum F]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hc : ∀ a b, μ a = some b → π a = π' b
  · by_cases hq : (∀ a, (μ a).isSome) ∧ Function.Injective μ
    · rw [if_pos hq, if_pos ⟨hc, hq⟩]
    · rw [if_neg hq, if_neg (fun h => hq h.2)]
  · by_cases hq : (∀ a, (μ a).isSome) ∧ Function.Injective μ
    · rw [if_pos hq, if_neg (fun h => hc h.1), hF μ hc]
    · rw [if_neg hq, if_neg (fun h => hc h.1)]

theorem sum_split_main {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k)
    (hsum : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b)) (F : (Fin m → Option (Fin m')) → ℂ)
    (hF : ∀ μ, ¬ (∀ a b, μ a = some b → π a = π' b) → F μ = 0) :
    ∑ μ, F μ = ∑ e ∈ FormMatchings π π', F (fun a => some (e a)) +
      ∑ μ, (if ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then F μ else 0) := by
  rw [sum_ite_split F (fun μ => (∀ a, (μ a).isSome) ∧ Function.Injective μ), sum_main' (T := T) π π' hsum F hF]
end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem pt_finish (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (i : Fam Tw)
    {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ) (π' : Fin m' → Form k) (s : Fin m' → ℂ) (κ Err Bd : ℝ)
    (hBd : 0 ≤ Bd) (hrank : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b))
    (F : (Fin m → Option (Fin m')) → ℂ)
    (hPhi : ∫ t, TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) = ∑ μ, F μ)
    (hF0 : ∀ μ, ¬ (∀ a b, μ a = some b → π a = π' b) → F μ = 0)
    (hFmain : ∀ e ∈ FormMatchings π π', F (fun a => some (e a)) =
      (2 * Real.pi : ℂ) ^ m * (ComplexLeftIntegrand T Tw n gc π x (s ∘ e) / ∏ b, eps Tw i (π' b) (s b)))
    (hFrest : ∀ μ, ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) → ‖F μ‖ ≤ Bd)
    (hMT : ‖ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' s -
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i π x π' s (line κ t)‖ ≤ Err) :
    ‖XeG T Tw n gc R i π x Y π' s‖ ≤ Err + (((m' + 1) ^ m : ℕ) : ℝ) * Bd := by
  rw [sum_split_main (T := T) π π' hrank F hF0, Finset.sum_congr rfl hFmain, ← Finset.mul_sum] at hPhi
  have h2pi : (2 * Real.pi : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne')
  have hXeG : XeG T Tw n gc R i π x Y π' s =
      (ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' s -
        ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i π x π' s (line κ t)) +
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∑ μ, (if ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then F μ else 0) := by
    unfold XeG ComplexMatchedResidues
    rw [hPhi, Finset.sum_div]
    field_simp
    ring
  rw [hXeG]
  refine (norm_add_le _ _).trans (add_le_add hMT ?_)
  rw [norm_mul]
  have hinv : ‖((2 * Real.pi : ℂ) ^ m)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hsum : ‖∑ μ, (if ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then F μ else 0)‖ ≤
      (((m' + 1) ^ m : ℕ) : ℝ) * Bd := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => Bd) fun μ _ => ?_) ?_
    · by_cases hQ : (∀ a, (μ a).isSome) ∧ Function.Injective μ
      · rw [if_neg (not_not.2 hQ)]; simp [hBd]
      · rw [if_pos hQ]; exact hFrest μ hQ
    · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option]
  calc ‖((2 * Real.pi : ℂ) ^ m)⁻¹‖ * ‖∑ μ, (if ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) then F μ else 0)‖
      ≤ 1 * ((((m' + 1) ^ m : ℕ) : ℝ) * Bd) := mul_le_mul hinv hsum (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
end ArtinGaloisProofs.ResidueExpansionBound
