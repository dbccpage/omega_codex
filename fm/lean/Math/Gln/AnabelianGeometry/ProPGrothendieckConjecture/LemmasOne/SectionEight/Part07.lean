import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part08

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
theorem exists_field_ge_of_fin_family {l : ℕ} [Fact l.Prime] (k₀ : FinitePadicSubfield l) : ∀ (n : ℕ) (k : Fin n → FinitePadicSubfield l), ∃ K : FinitePadicSubfield l, ∀ s, (k s).1 ≤ K.1
  | 0, _ => ⟨k₀, fun s => s.elim0⟩
  | n + 1, k => by
    obtain ⟨K, hK⟩ := exists_field_ge_of_fin_family k₀ n fun s => k s.succ
    have := K.2
    have := (k 0).2
    exact ⟨⟨K.1 ⊔ (k 0).1, IntermediateField.finiteDimensional_sup _ _⟩, Fin.cases le_sup_right fun s => (hK s).trans le_sup_left⟩
theorem liftsAndTerms_of_obstructionBilinear (bf : ObstructionBilinear) : LiftsAndTerms := by
  intro l _ Ω κ F _ _ _ _ b a ε k₀ τ _ _ _ hAc M n v Xs hXs hMp
  choose Xo k₁ hXo H using fun s => exists_term_common_lift l Ω κ F b M k₀ τ a ε (v s) Xs hAc hXs (hMp s)
  obtain ⟨K, hK⟩ := exists_field_ge_of_fin_family k₀ n k₁
  refine ⟨⋃ s, Xo s, K, Set.finite_iUnion hXo, fun k Λ r S X hk => ?_⟩
  obtain ⟨U⟩ := hY0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X
  choose p0 e0 hSh hUn hLi hXo' hT using fun s => H s k Λ.ρ Λ.f r Λ.R Λ.P Λ.E S X ((hK s).trans hk)
  choose J' hUp using fun s => exists_pullback_of_orders Λ.E S (hSh s)
  choose u w hAb using fun s => (bf l Ω κ b a ε k Λ r S).1 _ _ _ (hSh s) (hUn s)
  choose J hJ using fun s i => (hU0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X U i (v s i)).2.1.exists
  refine ⟨⟨fun s => (p0 s).1, fun s => (p0 s).2, u, w, e0, fun s => ∑ i, J s i, J', fun s => ⟨hSh s, hUp s, hUn s, hAb s⟩⟩, fun s => ⟨hLi s, J s, hJ s, rfl⟩, fun s j hj => ?_, fun r' S' I Φ' hΦ' s j => ?_⟩
  · obtain ⟨c, h1, h2⟩ := hXo' s j hj
    exact ⟨c, h1, Set.mem_iUnion.2 ⟨s, h2⟩⟩
  · obtain ⟨T, h0, h1, h2, h3⟩ := hT s r' S' _ _ _ (J s) (Φ'.J' j) (Φ'.ok j).1 (Φ'.ok j).2.1 (hΦ' j) (hJ s)
    exact ⟨T, h0, h1, h2, h3⟩
end ProPGrothendieck.ProPGrothendieckLemmas
