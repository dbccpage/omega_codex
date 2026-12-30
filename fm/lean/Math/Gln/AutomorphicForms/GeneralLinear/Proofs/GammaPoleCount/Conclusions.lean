import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Conclusions
import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealQuadraticExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → WhittakerExponentBound.St_cS → ArchimedeanConverse.CofinalWeakProductsExist → ArchimedeanConverse.RealQuadraticExtensionExists → AdditiveExponents.WeakProductExponentsAdd → ExactTransfers.St_max → ExactTransfers.ClassInfinitesimalCharacterUnique₂ → ExactTransfers.IsobaricParameterRules → ExactTransfers.BaseChangeInfinitesimalCharacters → ExactTransfers.AdditivityOfAdditiveExponents → ExactTransfers.WeakLiftLocalParameters → GammaPoleCount.RealParametersOfLiftsAndBaseChange → GammaPoleCount.ExponentsAdditiveHalfIntegral := by
  intro sU cS wp qE hS mx inU hl hlR aS c6 tF
  refine ⟨hS, fun h0 hA hL F _ _ hR => ?_⟩
  by_cases h : 1 < Module.finrank ℚ F
  · exact tF h0 hA hL F h
  obtain ⟨E, _, _, _, _, _, h2, h3⟩ := qE F (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  have hk : Reach F := fun _ h1 _ => h1 F (Or.inl hR)
  have hw : WPr F := wpr (wp h0 F)
  have hi : WeakInduction F E := fun f S b hb => by
    obtain ⟨N, S₁, S₂, -, h1, -, p2, p3⟩ := sets cS F E ∅ S
    obtain ⟨Y, hY⟩ := hA F E N S₁ S₂ hk (h2 ▸ Nat.prime_two) p2.1 p2.2.1 p3.2.1 p2.2.2 p3.2.2 f b fun v hv => hb v fun e => hv (h1 e)
    exact ⟨Y, S₁.eventually_cofinite_notMem.mono hY⟩
  have hli : WeakBaseChange F E := fun f hE => by
    have hf : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hE
    obtain ⟨N, S₁, S₂, h1, -, o, p2, p3⟩ := sets cS F E hf.toFinset ∅
    have ha : ∀ v, ∃ a, v ∉ S₁ → Sat v f.φ a := fun v => by
      by_cases h : ∃ a, Sat v f.φ a
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd (h1 (hf.mem_toFinset.2 h)) h'⟩
    choose a ha using ha
    obtain ⟨Y, hY⟩ := hL F E N S₁ S₂ hk (h2 ▸ Nat.prime_two) p2.1 p2.2.1 p3.2.1 p2.2.2 p3.2.2 f a ha
    exact ⟨Y, S₂.eventually_cofinite_notMem.mono fun w hw b hb => sU F f _ _ _ (ha _ fun e => hw ((o w).2 e)) hb ▸ hY w hw⟩
  intro f hf τ
  have hE : Eigen f := hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨g, -, hs, -, hg, mg⟩ := mx F f hE
  obtain ⟨l, hl'⟩ := hg τ
  refine ⟨g, l, hs, hl', fun z hz => ?_⟩
  have ha : ∀ v, ∃ a, (∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1) → Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v => by
    by_cases h : ∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using ha
  have h4 := hf.mono ha
  obtain ⟨L, l1, l2⟩ := (hl F).2.2.2.1 g a (h4.mono fun v h => (mg f (hs.mono fun u ⟨b, p, r⟩ => ⟨b, r, p⟩)).1 v _ h.1)
  have e : l = L τ := l2 τ l hl'
  obtain ⟨L', ⟨Y, y1, y2⟩, l3⟩ := hlR F E hli a L l1
  have h5 : ∀ᶠ w : Pl E in cofinite, Sat (w.under (𝓞 F)) f.φ (a (w.under (𝓞 F))) ∧ ∀ z ∈ a (w.under (𝓞 F)), ‖z‖ = 1 := by
    have hf : {v | ¬ (Sat v f.φ (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1)}.Finite := h4
    obtain ⟨N, S₁, S₂, h1, -, o, -⟩ := sets cS F E hf.toFinset ∅
    exact S₂.eventually_cofinite_notMem.mono fun w hw => not_not.1 fun h => hw ((o w).2 (h1 (hf.mem_toFinset.2 h)))
  have hU := (c6 F E f Y hw hi hE ((h5.and y1).mono fun w h => ⟨_, h.1.1, h.2⟩)).1
  obtain ⟨b, b1, b2⟩ := y2 (ComplexEmbedding.lift E τ)
  rw [l3 hw (aS F (hS F)) hi, ComplexEmbedding.lift_comp_algebraMap, ← e] at b2
  obtain ⟨i, -, hi'⟩ := Multiset.mem_sum.1 (b2 ▸ hz)
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hi'
  rw [hU i, ofReal_zero, add_zero]
  obtain ⟨g₁, l₁, c1, c2, c3⟩ := tF h0 hA hL E h3 (Y.f i) ((h5.and y1).mono fun w ⟨h, c, d1, d2⟩ => ⟨c i, d1 i, fun x hx => by
    have : x ∈ res E a w := d2 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨x, hx, by simp [hU i]⟩⟩
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 this
    rw [norm_pow, h.2 u hu, one_pow]⟩) (ComplexEmbedding.lift E τ)
  exact c3 y (inU E _ g₁ _ _ _ c1 (b1 i) c2 ▸ hy)

theorem mainR : ExactTransfers.SolubleTowerExactTransfer → BoundedCoefficients.St_Bd → GammaPoleCount.ExponentsAdditiveHalfIntegral → GammaPoleCount.St_R3 := fun pl bd ft h0 hA hL k _ _ hk =>
  have h := pl ⟨h0, hA, hL, ft.2 h0 hA hL, ft.1⟩ k hk
  ⟨h.1, bd.2.1 h0 hA k hk, h.2⟩

theorem mainW : LiftsWithoutProducts.WeakLiftInductionConsequencesHold → LiftsWithoutProducts.St_Thm → SelbergMembership.St_Sel → GammaPoleCount.ExponentsAdditiveHalfIntegral → GammaPoleCount.St_W2 := by
  intro wk thm sel ft h0 hW
  have hT : HalfIntegralExponents := ft.2 h0 (fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => ((wk k K (hW k K).1 (hW k K).2).2 N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).2)
    fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => ((wk k K (hW k K).1 (hW k K).2).2 N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).1
  obtain ⟨t1, t2⟩ := thm h0 hW
  exact ⟨fun k _ _ => ⟨(((t1 k).2.2 hT).2 ft.1).1, (t1 k).2.1, (sel h0 hT).2 hW k, (((t1 k).2.2 hT).2 ft.1).2⟩, fun k₀ _ _ h k _ _ => ⟨(t2 hT k₀ h k).1, (t2 hT k₀ h k).2 ft.1⟩⟩

end GeneralLinearForms.Proofs₂.GammaPoleCount_ends
