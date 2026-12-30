import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.IsobaricSums.Flattening

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers

theorem main : GodementJacquet.St_same → SatakeUniqueness.SatakeParametersUnique₂ → ExactTransfers.ClassInfinitesimalCharacterUnique₂ → ExactTransfers.St_max → ExactTransfers.CharacterTwistParameters → ExactTransfers.IsobaricParameterRules := by
  intro same sU inU mx twI k _ _
  have c3 : ∀ (Y : RealIsobaricSum k) (γ : Sys k), (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) → ∃ L, HasIsobaricInfinitesimalCharacter₂ γ L ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → l = L τ := fun Y γ h => by
    obtain ⟨b, hb⟩ := mem Y γ h
    choose g _ g2 g3 using fun i => mx k (Y.f i) (hb.mono fun v h => ⟨_, h.1 i⟩)
    choose l hl using fun i => (g3 i).2.1
    have hY : ∀ᶠ v in cofinite, RealIsobaricSum.HasIsobaricSatakeParameters ⟨Y.r, g, Y.x⟩ v (γ v) := (hb.and (eventually_all.2 g2)).mono fun v ⟨h1, h2⟩ => ⟨fun i => b i v, fun i => by
      obtain ⟨a, a1, a2⟩ := h2 i
      rw [sU k _ v _ _ a1 (h1.1 i)] at a2
      exact a2, h1.2⟩
    have hI : ∀ τ, RealIsobaricSum.HasIsobaricInfinitesimalCharacter ⟨Y.r, g, Y.x⟩ τ (∑ i, (l i τ).map fun z : ℂ => z + Y.x i) := fun τ => ⟨fun i => l i τ, fun i => hl i τ, rfl⟩
    exact ⟨_, ⟨_, hY, hI⟩, fun τ l' h' => uniq same inU Y _ γ h hY τ _ _ h' (hI τ)⟩
  refine ⟨fun γ γ' L L' ⟨Y, y1, y2⟩ ⟨Y', z1, z2⟩ e => funext fun τ => uniq same inU Y Y' γ y1 ((z1.and e).mono fun v h => h.2 ▸ h.1) τ _ _ (y2 τ) (z2 τ),
    fun γ γ' L ⟨Y, y1, y2⟩ e => ⟨Y, (y1.and e).mono fun v h => h.2 ▸ h.1, y2⟩, c3, fun f γ h => ?_, fun ι _ γ L x h => ?_, fun γ L κ s h ⟨θ, t1, t2, t3⟩ => ?_⟩
  · obtain ⟨L, h1, h2⟩ := c3 (I1 f) γ (h.mono fun v => I1_sat f v _)
    exact ⟨L, h1, fun τ l hl => h2 τ l (I1_inf f τ l hl)⟩
  · choose D d1 d2 using h
    obtain ⟨Y, y1, y2⟩ := flat D x
    exact ⟨Y, (eventually_all.2 d1).mono fun v h => y1 v _ h, fun τ => y2 τ _ fun i => d2 i τ⟩
  · obtain ⟨Y, y1, y2⟩ := h
    choose g _ g2 g3 using fun i => twI k (Y.f i) θ t1
    refine ⟨⟨Y.r, g, Y.x⟩, y1.mono fun v ⟨b, b1, b2⟩ => ⟨fun i => (b i).map (· * κ v), fun i => g2 i v _ _ (b1 i) (t2 v), ?_⟩, fun τ => ?_⟩
    · unfold SatakeSystemBackground.tw
      rw [b2, multiset_map_sum_distrib]
      simp only [Multiset.map_map, Function.comp_def, mul_right_comm _ (κ v)]
    · obtain ⟨b, b1, b2⟩ := y2 τ
      refine ⟨fun i => (b i).map (· + s τ), fun i => g3 i τ _ _ (b1 i) (t3 τ), ?_⟩
      beta_reduce
      rw [b2, multiset_map_sum_distrib]
      simp only [Multiset.map_map, Function.comp_def, add_right_comm _ (s τ)]

end GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums
