import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.QuadraticGalois

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces GeneralLinearForms.Proofs₂.TowerIntegers

theorem fix_delta {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
    (r2 : Module.finrank k k' = 2) {δ : k'} (hδ : δ ∉ Set.range (algebraMap k k')) {s : Gal(k'/k)}
    (h : s δ = δ) : s = 1 := by
  by_contra hs
  have hc : Nat.card Gal(k'/k) = 2 := by rw [IsGalois.card_aut_eq_finrank, r2]
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Gal(k'/k))).1 hc
  have hfix : ∀ g : Gal(k'/k), g δ = δ := fun g => by
    by_cases hg : g = 1
    · rw [hg]; rfl
    · rw [hy g hg, ← hy s hs]; exact h
  have hg : IsGalois k k' := inferInstance
  have htop : IntermediateField.fixedField (⊤ : Subgroup Gal(k'/k)) = ⊥ :=
    ((IsGalois.tfae (F := k) (E := k')).out 1 2).mp hg
  have hm : δ ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(k'/k)) := by
    rintro ⟨g, -⟩; exact hfix g
  rw [htop, IntermediateField.mem_bot] at hm
  exact hδ hm

theorem main : St_up → QuadraticSplittingByFrobenius → St_frobSq → St_sqrt := by
  intro hup hqg hfs k k' _ _ _ _ _ d δ r2 hδ hns T hT v hv
  have : IsGalois k k' := isGalois_of_finrank_eq_two r2
  have hnr : δ ∉ Set.range (algebraMap k k') := by
    rintro ⟨c, hc⟩
    apply hns
    refine ⟨c, (algebraMap k k').injective ?_⟩
    rw [map_mul, hc, ← pow_two, hδ]
  have hδ0 : δ ≠ -δ := by
    intro h
    have h2 : (2 : k') * δ = 0 := by rw [two_mul]; nth_rewrite 2 [h]; exact add_neg_cancel δ
    have : δ = 0 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
    exact hnr ⟨0, by rw [map_zero, this]⟩
  obtain ⟨W, hW⟩ := (hup k k').2.1 v
  obtain ⟨σ, hσ⟩ := frob_exists (k := k) W
  have h2d : 2 * d ∉ (W.under (𝓞 k)).asIdeal := by rw [hW]; exact fun h => hv (hT v h)
  obtain ⟨hin, hfr⟩ := hfs k k' d δ hδ W h2d
  have hi : W.asIdeal.inertia Gal(k'/k) = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun s hs => fix_delta r2 hnr (hin s hs)
  have hq := hqg k k' r2 W σ hi hσ
  rw [hW] at hq
  rcases hfr σ hσ with ⟨h1, hl⟩ | ⟨h1, hl⟩
  · rw [hW] at hl
    exact Or.inl ⟨hl, hq.1 (fix_delta r2 hnr h1)⟩
  · rw [hW] at hl
    refine Or.inr ⟨hl, hq.2 fun e => hδ0 ?_⟩
    rw [e] at h1; exact h1

end GeneralLinearForms.Proofs₂.QuadraticExtensionSplitting
