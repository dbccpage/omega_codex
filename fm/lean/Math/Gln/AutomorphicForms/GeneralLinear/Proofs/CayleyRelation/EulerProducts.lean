import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.PlacesEulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyEulerProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

theorem pack (hgjb : CayleyRelation.GodementJacquetTestFunction) (hHH : CayleyRelation.EulerProductFunctionsFarRight) (hrel : CayleyRelation.St_rel) {F : Type} [Field F] [NumberField F] [AdeleTopologyProperties F] (M₀ : ℕ) (T : Finset (Pl F)) (a : Sys F) (l : (F →+* ℂ) → Multiset ℂ) (hEx : DeepCharacters.IsPlacesOverModulus M₀ T)
    (V : HasVectorWithParameters T a l) (hinv : ∀ u ∉ T, ∀ z ∈ a u, ‖z⁻¹‖ ≤ q u) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), DeepCharacters.Dch M₀ j χ → ∃ H H' : ℂ → ℂ,
      (∀ s : ℂ, 2 < s.re → GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s (H s) ∧ H s ≠ 0 ∧ GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u : ℂ)⁻¹) s (H' s) ∧ H' s ≠ 0) ∧ CayleyShiftRelation H H' (∑ σ, l σ) := by
  obtain ⟨j1, h1⟩ := hrel F M₀ T a l hEx V
  obtain ⟨n, M, φ, hn, vec, -⟩ := V
  obtain ⟨j2, h2⟩ := hgjb F n M₀ T M a φ hn hEx vec
  refine ⟨max j1 j2, fun j hj χ hχ => ?_⟩
  have he := (h2 j (le_trans (le_max_right _ _) hj) χ hχ).1
  obtain ⟨H, H', hH⟩ := hHH F T a (DeepCharacters.dc χ) n fun u hu => ⟨(vec.loc u hu).1.1.le, he u hu, fun z hz => ⟨(vec.loc u hu).2.2 z hz, hinv u hu z hz⟩⟩
  exact ⟨H, H', hH, h1 j (le_trans (le_max_left _ _) hj) χ hχ H H' 2 (fun s hs => (hH s hs).1) fun s hs => (hH s hs).2.2.1⟩

theorem norm_param_le_residueCard_of_vw {F : Type} [Field F] [NumberField F] [AdeleTopologyProperties F] {T : Finset (Pl F)} {a : Sys F} {l : (F →+* ℂ) → Multiset ℂ} (V : HasVectorWithParameters T a l) : ∀ u ∉ T, ∀ z ∈ a u, ‖z‖ ≤ q u := by
  obtain ⟨n, M, φ, hn, vec, -⟩ := V
  exact fun u hu => (vec.loc u hu).2.2

theorem dirichletChar_eq_restriction (hup : NumberFieldPlaces.St_up) (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {m : ℕ} (χ : DirichletCharacter ℂ m) : (DeepCharacters.dc χ : Pl K → ℂ) = characterBaseChange K (DeepCharacters.dc χ : Pl k → ℂ) := by
  funext w
  have h := ((hup k K).2.2 w).2
  simp only [q] at h
  have h2 : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 k)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 k) := by exact_mod_cast h
  simp only [DeepCharacters.dc, characterBaseChange, h2, Nat.cast_pow, map_pow]

end GeneralLinearForms.Proofs₂.CayleyEulerProducts
