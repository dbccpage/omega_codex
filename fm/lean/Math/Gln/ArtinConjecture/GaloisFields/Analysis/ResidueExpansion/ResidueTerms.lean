import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.InductionStep
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion
namespace Dat

def compat {m k₀ : ℕ} (σ : Fin m → ContourState k₀) (μ : Fin m → Option (Fin k₀)) : Prop :=
  ∀ a, σ a ≠ none → σ a = some (μ a)

theorem base {m k₀ : ℕ} (d : Dat m k₀) (σ : Fin m → ContourState k₀) (h : ∀ a, σ a ≠ none) :
    d.WeightedIteratedIntegral σ = ∑ μ : Fin m → Option (Fin k₀), if compat σ μ then d.WeightedIteratedIntegral (fun a => some (μ a)) else 0 := by
  have hs : ∀ a, (σ a).isSome := fun a => Option.ne_none_iff_isSome.1 (h a)
  set μ₀ : Fin m → Option (Fin k₀) := fun a => (σ a).get (hs a)
  have h0 : (fun a => some (μ₀ a)) = σ := funext fun a => (Option.eq_some_of_isSome (hs a)).symm
  rw [Finset.sum_eq_single μ₀]
  · rw [if_pos (show compat σ μ₀ from fun a _ => Option.eq_some_of_isSome (hs a)), h0]
  · intro μ _ hne
    rw [if_neg]
    intro hc
    apply hne
    funext a
    have := (Option.eq_some_of_isSome (hs a)).symm.trans (hc a (h a))
    exact (Option.some.inj this).symm
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem compat_update {m k₀ : ℕ} (σ : Fin m → ContourState k₀) (j : Fin m) (hj : σ j = none) (o : Option (Fin k₀))
    (μ : Fin m → Option (Fin k₀)) : compat (Function.update σ j (some o)) μ ↔ μ j = o ∧ compat σ μ := by
  constructor
  · intro hc
    refine ⟨?_, fun a ha => ?_⟩
    · have := hc j (by simp)
      simp only [Function.update_self, Option.some.injEq] at this
      exact this.symm
    · have haj : a ≠ j := fun e => ha (e ▸ hj)
      have := hc a (by rwa [Function.update_of_ne haj])
      rwa [Function.update_of_ne haj] at this
  · rintro ⟨h1, h2⟩ a ha
    by_cases haj : a = j
    · subst haj; simp [h1]
    · rw [Function.update_of_ne haj] at ha ⊢
      exact h2 a ha

theorem iter {n k₀ : ℕ} (d : Dat (n + 1) k₀) : ∀ N (σ : Fin (n + 1) → ContourState k₀),
    (Finset.univ.filter fun a => σ a = none).card = N →
    d.WeightedIteratedIntegral σ = ∑ μ : Fin (n + 1) → Option (Fin k₀), if compat σ μ then d.WeightedIteratedIntegral (fun a => some (μ a)) else 0 := by
  intro N
  induction N with
  | zero =>
    intro σ hN
    refine d.base σ fun a ha => ?_
    have : a ∈ Finset.univ.filter fun a => σ a = none := by simp [ha]
    rw [Finset.card_eq_zero] at hN
    rw [hN] at this
    exact absurd this (Finset.notMem_empty a)
  | succ N ih =>
    intro σ hN
    obtain ⟨j, hj⟩ : ∃ j, j ∈ Finset.univ.filter fun a => σ a = none :=
      Finset.card_pos.1 (by omega)
    have hjn : σ j = none := (Finset.mem_filter.1 hj).2
    rw [d.step σ j hjn]
    have hc : ∀ o : Option (Fin k₀),
        (Finset.univ.filter fun a => Function.update σ j (some o) a = none).card = N := by
      intro o
      have : (Finset.univ.filter fun a => Function.update σ j (some o) a = none) =
          (Finset.univ.filter fun a => σ a = none).erase j := by
        ext a
        by_cases haj : a = j
        · subst haj; simp
        · simp [haj]
      rw [this, Finset.card_erase_of_mem hj]
      omega
    simp_rw [fun o => ih _ (hc o), compat_update σ j hjn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [ite_and]
    rw [Finset.sum_ite_eq]
    simp

theorem iterAll {m k₀ : ℕ} (d : Dat m k₀) (σ : Fin m → ContourState k₀) :
    d.WeightedIteratedIntegral σ = ∑ μ : Fin m → Option (Fin k₀), if compat σ μ then d.WeightedIteratedIntegral (fun a => some (μ a)) else 0 := by
  rcases m with _ | n
  · exact d.base σ fun a => a.elim0
  · exact d.iter _ σ rfl

theorem wt_prod {m k₀ : ℕ} (d : Dat m k₀) (μ : Fin m → Option (Fin k₀)) :
    (∏ a, d.wt a (some (μ a))) = if (∀ a b, μ a = some b → d.E a b) then
      (2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card else 0 := by
  split_ifs with h
  · have : ∀ a, d.wt a (some (μ a)) = if (μ a).isSome then (2 * Real.pi : ℂ) else 1 := by
      intro a
      rcases hμ : μ a with _ | b
      · rfl
      · show (if d.E a b then (2 * Real.pi : ℂ) else 0) = _
        rw [if_pos (h a b hμ)]
        rfl
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · push Not at h
    obtain ⟨a, b, hab, hE⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [hab]
    show (if d.E a b then (2 * Real.pi : ℂ) else 0) = 0
    rw [if_neg hE]

theorem int_sub {m k₀ : ℕ} (d : Dat m k₀) (μ : Fin m → Option (Fin k₀)) :
    ∫ t, d.fn (fun a => some (μ a)) t ∂Measure.pi (fun a => nu (some (μ a))) =
      ∫ t : {a // μ a = none} → ℝ,
          (fun u : Fin m → ℂ => d.Ψ u / ∏ a, ∏ b, if d.E a b ∧ μ a ≠ some b then u a - d.p b else 1)
            (fun a => if h : μ a = none then (d.κ' : ℂ) + t ⟨a, h⟩ * I
              else d.p ((μ a).get (Option.ne_none_iff_isSome.1 h))) := by
  set Q : ({a // μ a = none} → ℝ) → ℂ := fun t =>
    (fun u : Fin m → ℂ => d.Ψ u / ∏ a, ∏ b, if d.E a b ∧ μ a ≠ some b then u a - d.p b else 1)
      (fun a => if h : μ a = none then (d.κ' : ℂ) + t ⟨a, h⟩ * I
        else d.p ((μ a).get (Option.ne_none_iff_isSome.1 h))) with hQ
  have hpt : ∀ t : Fin m → ℝ, d.pts (fun a => some (μ a)) t = fun a => if h : μ a = none then
      (d.κ' : ℂ) + t a * I else d.p ((μ a).get (Option.ne_none_iff_isSome.1 h)) := by
    intro t
    funext a
    by_cases h : μ a = none
    · rw [dif_pos h]
      show d.pt (some (μ a)) (t a) = _
      rw [h]
      rfl
    · rw [dif_neg h]
      show d.pt (some (μ a)) (t a) = _
      conv_lhs => rw [Option.eq_some_of_isSome (Option.ne_none_iff_isSome.1 h)]
      rfl
  have hfn : ∀ t : Fin m → ℝ, d.fn (fun a => some (μ a)) t = Q (fun a => t a.1) := by
    intro t
    rw [fn, hpt t, hQ]
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold den
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [ne_eq, Option.some.injEq]
  simp_rw [hfn]
  have mp := measurePreserving_piEquivPiSubtypeProd (fun a => nu (some (μ a))) (fun a => μ a = none)
  have he : ∀ t, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun a => μ a = none) t).1 =
      fun a => t a.1 := fun t => rfl
  have h1 := mp.integral_comp' (fun z => Q z.1)
  simp only [he] at h1
  rw [h1, integral_fun_fst]
  have hP : (fun a : {a // μ a = none} => nu (some (μ a.1))) = fun _ => (volume : Measure ℝ) := by
    funext a
    have : μ a.1 = none := a.2
    rw [this]
    rfl
  have hN : (fun a : {a // ¬μ a = none} => nu (some (μ a.1))) = fun _ => Measure.dirac (0 : ℝ) := by
    funext a
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 a.2
    rw [hb]
    rfl
  rw [hP, hN, probReal_univ, one_smul]
  rfl

end Dat
end ArtinGaloisProofs.MultivariateResidueExpansion
