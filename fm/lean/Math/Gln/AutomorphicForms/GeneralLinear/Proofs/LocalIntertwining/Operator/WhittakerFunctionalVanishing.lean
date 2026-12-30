import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.IndexedTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerTestVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem inducedLevel_of_norm_le {L : List ℂ} {t t' : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : ‖t'‖ ≤ ‖t‖) (hF : IsInducedOfLevel v L t F) : IsInducedOfLevel v L t' F :=
  ⟨hF.1, fun κ hκ g => hF.2 κ ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩ g⟩

theorem common (t t' : v.adicCompletion k) (ht : t ≠ 0) (ht' : t' ≠ 0) : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ ‖t‖ ∧ ‖s‖ ≤ ‖t'‖ := by
  rcases le_total ‖t‖ ‖t'‖ with h | h
  · exact ⟨t, ht, le_rfl, h⟩
  · exact ⟨t', ht', h, le_rfl⟩

theorem act_add (y : GL (Fin n) (v.adicCompletion k)) (a : ℂ) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (G : GL (Fin n) (v.adicCompletion k) → ℂ) :
    act (Finsupp.single y a + μ) G = a • (fun x => G (x * y)) + act μ G := by
  funext g
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _)]

theorem lin_act (wl : LocalIntertwining.LocalWhittakerFunctionProperties) {c : k} (hc : c ≠ 0) {L : List ℂ} (Λ : (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ)
    (hlin : ∀ t F F' (z : ℂ), t ≠ 0 → IsInducedOfLevel v L t F → IsInducedOfLevel v L t F' → Λ (z • F + F') = z * Λ F + Λ F')
    {t : v.adicCompletion k} (ht : t ≠ 0) {G : GL (Fin n) (v.adicCompletion k) → ℂ} (hG : IsInducedOfLevel v L t G) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) :
    ∃ s : v.adicCompletion k, s ≠ 0 ∧ IsInducedOfLevel v L s (act μ G) ∧ Λ (act μ G) = μ.sum fun y a => a * Λ fun x => G (x * y) := by
  induction μ using Finsupp.induction with
  | zero =>
    have e : act (0 : GL (Fin n) (v.adicCompletion k) →₀ ℂ) G = (-1 : ℂ) • G + G := by
      funext g; simp [act]
    refine ⟨t, ht, ?_, ?_⟩
    · rw [e]; exact ((wl k v n c L t G hc ht hG).2.2.2.2.2.1 G (-1) hG).1
    · rw [e, hlin t G G (-1) ht hG hG]; simp
  | single_add y a μ _ _ ih =>
    obtain ⟨s, hs, hI, hΛ⟩ := ih
    obtain ⟨⟨s', hs', _, hI'⟩, _⟩ := (wl k v n c L t G hc ht hG).2.2.2.2.1 y
    obtain ⟨u, hu, h1, h2⟩ := common s s' hs hs'
    have i1 := inducedLevel_of_norm_le h1 hI
    have i2 := inducedLevel_of_norm_le h2 hI'
    refine ⟨u, hu, ?_, ?_⟩
    · rw [act_add]; exact ((wl k v n c L u _ hc hu i2).2.2.2.2.2.1 _ a i1).1
    · rw [act_add, hlin u _ _ a hu i2 i1, hΛ,
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _)]

theorem kill (lcF : GodementJacquet.AdicCompletionProperMeasure) (nu : GodementJacquet.St_nu) (nrE : LocalZetaFunction.UnipotentSubgroupsCompact) (wl : LocalIntertwining.LocalWhittakerFunctionProperties) (nuF : LocalZetaFunction.TwistedUnipotentMeanFiniteSum) (lamE : LocalZetaFunction.WhittakerFunctionalExists)
    {c : k} (hc : c ≠ 0) {L : List ℂ} (Λ : (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ)
    (hlin : ∀ t F F' (z : ℂ), t ≠ 0 → IsInducedOfLevel v L t F → IsInducedOfLevel v L t F' → Λ (z • F + F') = z * Λ F + Λ F')
    (htyp : ∀ t F y, t ≠ 0 → IsInducedOfLevel v L t F → Uni y → Λ (fun x => F (x * y)) = psN v c y * Λ F)
    {t : v.adicCompletion k} (ht : t ≠ 0) {G : GL (Fin n) (v.adicCompletion k) → ℂ} (hG : IsInducedOfLevel v L t G) (h0 : PrincipalSeriesWhittakerFunction v c G 1 = 0) : Λ G = 0 := by
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  obtain ⟨r₁, hr₁⟩ := (wl k v n c L t G hc ht hG).1 1
  obtain ⟨r₀, hr₀⟩ := lamE k v n c t hc ht
  obtain ⟨ℓ, hℓ, hz⟩ := hr₀ _ G hG.1 hG.2
  obtain ⟨J, hJ, hJc⟩ := (nrE k v n).1 (max r₀ r₁)
  obtain ⟨ν, hν⟩ := nu (v.adicCompletion k) n J hJc
  have hℓ0 : ℓ = 0 := by
    rw [← hℓ _ (le_max_left _ _) J ν hJ hν, ← h0, ← hr₁ _ (le_max_right _ _) J ν hJ hν]
    simp only [mul_one]
  have hE := hz hℓ0 _ (le_max_left _ _) J ν hJ hν
  obtain ⟨e, hNP, _, he⟩ := nuF k v n c t J ν hc ht (fun y hy => ((hJ y).1 hy).1) hJc hν
  have hA : act e G = act (0 : GL (Fin n) (v.adicCompletion k) →₀ ℂ) G := by
    rw [← he G hG.2, hE]; funext g; simp [act]
  obtain ⟨_, _, _, h1⟩ := lin_act wl hc Λ hlin ht hG e
  obtain ⟨_, _, _, h2⟩ := lin_act wl hc Λ hlin ht hG 0
  rw [hA, h2, Finsupp.sum_zero_index] at h1
  have h3 : (e.sum fun y a => a * Λ fun x => G (x * y)) = (e.sum fun y a => a * psi (algebraMap k _ c * ev v (sup 0 y))) * Λ G := by
    rw [Finsupp.sum_mul]
    refine Finsupp.sum_congr fun y hy => ?_
    rw [htyp t G y ht hG (hNP.1 y hy), psN, mul_assoc]
  rw [h3, hNP.2, one_mul] at h1
  exact h1.symm

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerTestVector
