import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex Matrix MeasureTheory Function
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanShearInvariance
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem aff (s c : 𝕜) (hs : s = 1 ∨ s = -1) : MeasurePreserving (fun t => s * t + c) μ μ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  rcases hs with rfl | rfl
  · simpa only [one_mul] using measurePreserving_add_right μ c
  · have := (measurePreserving_add_right μ c).comp (Measure.measurePreserving_neg μ)
    simpa only [neg_one_mul, Function.comp_def] using this

variable {ι : Type} [Fintype ι]

theorem one (i : ι) (s : 𝕜) (hs : s = 1 ∨ s = -1) (g : (ι → 𝕜) → 𝕜) (hg : Measurable g)
    (hind : ∀ u t, g (update u i t) = g u) :
    MeasurePreserving (fun u : ι → 𝕜 => update u i (s * u i + g u)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SigmaFinite μ := inferInstance
  have hT : Measurable (fun u : ι → 𝕜 => update u i (s * u i + g u)) :=
    (measurable_update' (a := i)).comp (f := fun u : ι → 𝕜 => (u, s * u i + g u))
      (measurable_id.prodMk (((measurable_pi_apply i).const_mul s).add hg))
  refine ⟨hT, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hT, lintegral_eq_lmarginal_univ (0 : ι → 𝕜), lintegral_eq_lmarginal_univ (0 : ι → 𝕜),
    lmarginal_erase' _ (show Measurable fun a => f (update a i (s * a i + g a)) from hf.comp hT) (Finset.mem_univ i), lmarginal_erase' _ hf (Finset.mem_univ i)]
  congr 2
  funext x
  have h1 : ∀ t : 𝕜, f (update (update x i t) i (s * (update x i t) i + g (update x i t))) =
      (fun v => f (update x i v)) (s * t + g x) := by
    intro t
    simp only [update_idem, update_self, hind]
  simp only [Function.comp_def, h1]
  exact (aff μ s (g x) hs).lintegral_comp (hf.comp (measurable_update x))

theorem part (rk : ι → ℕ) (s : ι → 𝕜) (G : ι → (ι → 𝕜) → 𝕜) (hs : ∀ i, s i = 1 ∨ s i = -1) (hG : ∀ i, Measurable (G i))
    (hd : ∀ i u u', (∀ k, rk k < rk i → u k = u' k) → G i u = G i u') (N : ℕ) : ∀ S : Finset ι, S.card = N →
    MeasurePreserving (fun u i => if i ∈ S then s i * u i + G i u else u i) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  induction N with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp only [Finset.notMem_empty, if_false]
    exact MeasurePreserving.id _
  | succ N ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S rk hne
    have h1 := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have h2 := one μ i (s i) (hs i) (G i) (hG i) (fun u t => hd i _ _ fun k hk => by
      rw [update_of_ne]; rintro rfl; exact lt_irrefl _ hk)
    have := h2.comp h1
    convert this using 1
    funext u j
    simp only [Function.comp_def]
    by_cases hj : j = i
    · subst hj
      rw [update_self, if_pos hi, if_neg (Finset.notMem_erase _ _)]
      congr 1
      apply hd
      intro k hk
      rw [if_neg]
      intro hk'
      exact absurd (hmin k (Finset.mem_of_mem_erase hk')) (not_le.2 hk)
    · rw [update_of_ne hj]
      simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, true_and]

theorem main : TriangularShearPreservesHaar := by
  intro 𝕜 _ _ _ μ hμ ι _ rk s G hs hG hd
  have := hμ
  simpa using part μ rk s G hs hG hd _ Finset.univ rfl

end GeneralLinearForms.Proofs₂.ArchimedeanShearInvariance
