import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.SatakeParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterBaseChange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem ev_fin {k : Type} [Field k] [NumberField k] {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ B : Finset (Pl k), ∀ v ∉ B, P v := by
  have h' : {v | ¬ P v}.Finite := h
  refine ⟨h'.toFinset, fun v hv => ?_⟩
  by_contra hn
  exact hv (h'.mem_toFinset.2 hn)

theorem step (hIC : InductionPlaceByPlaceComparison) (heta : CMQuadraticCharacterExists) (hchl : ExistsCMCharacterOfWeights) (htw : TwistedFormSatakeParameters) (hilW : ArchimedeanListsOfTwist) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : St_cs) (hcS : WhittakerExponentBound.St_cS) (hup : NumberFieldPlaces.St_up)
    (hsU : SatakeUniqueness.SatakeParametersUnique₂) (hvec : St_vec) (hth : QuadraticCMThetaSeriesExponents) (h0 : LiftsAndProducts) (hA : PrimeInduction) (hL : PrimeBaseChange) (hS : ExponentsAdd)
    (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K]
    (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) (π : (F →+* ℂ) ≃ InfinitePlace K) (t : (F →+* ℂ) → ℝ)
    (Φ : Form K → InfinitePlace K → Multiset CharacterEntry) (hμ : IsSelfDualMeasure μ) (hμ' : IsSelfDualMeasure μ') (h2 : Module.finrank F K = 2)
    (hj : ∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e)
    (hπ : RealPlaceParameters A A' μ μ' π t) (hΦ : ComplexPlaceParameterProperties A' μ' Φ) (f : Form F) (D : RealIsobaricSum K) (L : (F →+* ℂ) → List CharacterEntry) (hE : Eigen f) (hfL : IsArchimedeanParameterList μ A f L)
    (hD : ∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) (hU : D.Unitary) (τ : F →+* ℂ) (l : ℕ) (hl : 0 < l) :
    ((∑ i, Φ (D.f i) (π τ)).map (rA ℂ)).map (· + (l : ℂ) / 2) + ((∑ i, Φ (D.f i) (π τ)).map (rB ℂ)).map (· - (l : ℂ) / 2) =
      ((L τ : Multiset CharacterEntry).map Prod.snd).map (· + (l : ℂ) / 2) + ((L τ : Multiset CharacterEntry).map Prod.snd).map (· - (l : ℂ) / 2) := by
  obtain ⟨p, c1, c2, c3, -, -, -⟩ := hS F
  obtain ⟨χ, hχ1, hχE, hχT, hχL⟩ := hchl K A' μ' (fun _ => (l : ℤ)) hμ'
  obtain ⟨θ, Lθ, hθL, hθv, hθS⟩ := hth h0 hA hL hS F K A A' μ μ' π t hμ hμ' h2 hj hπ χ l hl hχ1 hχE hχT hχL
  obtain ⟨T₀, η, κ, hodd, hquad, hηL⟩ := heta h0 hA hL F K A A' μ μ' hμ hμ' h2 hj
  obtain ⟨B, hB⟩ := ev_fin ((good hsU f D hE hD hU).and hθS)
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, hBk, -, hOv, hN, hd, hd', hSm, hSm'⟩ := hcS F K 2 B ∅ Nat.prime_two
  have hB' : ∀ v ∉ V ∪ T, ∃ (a : Multiset ℂ) (b : Fin D.r → Sys K) (e : Pl K → ℂ), Sat v f.φ a ∧
      (∀ w : Pl K, w.under (𝓞 F) = v → (∀ i, Sat w (D.f i).φ (b i w)) ∧ ∑ i, b i w = a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) ∧
      (∀ w : Pl K, w.under (𝓞 F) = v → Sat w χ.φ {e w}) ∧ Sat v θ.φ (ind K (SatakeSystemBackground.ch e) v) := by
    intro v hv
    obtain ⟨⟨a, b, h1, h2⟩, e, h3, h4⟩ := hB v (fun h => hv (hBk h))
    exact ⟨a, b, e, h1, h2, h3, h4⟩
  choose! a b e ha hb he hθ using hB'
  have hdn : ∀ w ∉ V' ∪ T', w.under (𝓞 F) ∉ V ∪ T := fun w hw h => hw ((hOv w).2 h)
  choose g hgn hg using fun i => htw K (D.f i) χ hχ1
  let bK : Fin D.r → Sys K := fun i w => b (w.under (𝓞 F)) i w
  let eK : Pl K → ℂ := fun w => e (w.under (𝓞 F)) w
  have hDs : ∀ i, ∀ w ∉ V' ∪ T', Sat w (D.f i).φ (bK i w) := fun i w hw => (hb _ (hdn w hw) w rfl).1 i
  have hχs : ∀ w ∉ V' ∪ T', Sat w χ.φ {eK w} := fun w hw => he _ (hdn w hw) w rfl
  have hgs : ∀ i, Par (g i) (V' ∪ T') (fun w => (bK i w).map (· * eK w)) := fun i w hw => hg i w _ _ (hDs i w hw) (hχs w hw)
  have hpr : (Module.finrank F K).Prime := by rw [h2]; exact Nat.prime_two
  choose Y hY using fun i => hA F K N (V ∪ T) (V' ∪ T') (fun _ hre _ => hre F (Or.inl inferInstance)) hpr hN hd hd' hSm hSm' (g i) _ (hgs i)
  have hY' : ∀ i, ∀ v ∉ V ∪ T, (Y i).HasIsobaricSatakeParameters v (ind K (fun w => (bK i w).map (· * eK w)) v) := hY
  have hW : ∀ v ∉ V ∪ T, (cat D.r Y).HasIsobaricSatakeParameters v (ten (a v) (ind K (SatakeSystemBackground.ch (e v)) v)) := by
    intro v hv
    obtain ⟨Tv, hTv⟩ := (hup F K).1 {v}
    have hT : ∀ w, w ∈ Tv ↔ w.under (𝓞 F) = v := fun w => by rw [hTv w, Finset.mem_singleton]
    have h1 := sum_induced_eq_tensor_induced v Tv hT (a v) bK eK (fun w hw => by subst hw; exact (hb _ hv w rfl).2)
    rw [ind_congr (SatakeSystemBackground.ch eK) (SatakeSystemBackground.ch (e v)) v (fun w hw => by subst hw; rfl)] at h1
    rw [← h1]
    exact cat_sat D.r Y v _ fun i => hY' i v hv
  have h3 := c3 f θ (cat D.r Y) (ev_of (V ∪ T) fun v hv => ⟨a v, _, ha v hv, hθ v hv, hW v hv⟩) τ
  have hθE : Eigen θ := ev_of (V ∪ T) fun v hv => ⟨_, hθ v hv⟩
  rw [hvec F A μ p hμ hj c1 c2 f L τ hE hfL, hvec F A μ p hμ hj c1 c2 θ Lθ τ hθE hθL, hθv τ, neg_div, bind_pair_neg_eq_map_add_add_map_sub] at h3
  have h4 : (∑ j : Fin (cat D.r Y).r, (p ((cat D.r Y).f j) τ).map (· + ((cat D.r Y).x j : ℂ))) =
      ∑ i, ∑ j, (p ((Y i).f j) τ).map (· + ((Y i).x j : ℂ)) :=
    cat_sum D.r Y (fun i j => (p ((Y i).f j) τ).map (· + ((Y i).x j : ℂ)))
  have hYE : ∀ i j, Eigen ((Y i).f j) := fun i j => ev_of (V ∪ T) fun v hv => by
    obtain ⟨c, hc, -⟩ := hY' i v hv
    exact ⟨_, hc j⟩
  choose LY hLY using fun i j => exL hmod hcs A μ hμ ((Y i).f j) (hYE i j)
  have hDE : ∀ i, Eigen (D.f i) := fun i => ev_of (V' ∪ T') fun w hw => ⟨_, hDs i w hw⟩
  have hDL : ∀ i, IsArchimedeanParameterList μ' A' (D.f i) (fun w => (Φ (D.f i) w).toList) := fun i =>
    (hΦ.mdl (D.f i) _ (hDE i) (fun w => Multiset.coe_toList _)).1
  have hgL : ∀ i, IsArchimedeanParameterList μ' A' (g i) (fun w => ((Φ (D.f i) w).toList).map fun y => y + (((l : ℤ), 0) : CharacterEntry)) := fun i =>
    hilW K ℂ (InfinitePlace K) A' μ' (D.f i) (g i) χ _ (fun _ => ((l : ℤ), 0)) hμ' (hDL i) hχL
      (ev_of (V' ∪ T') fun w hw => ⟨_, _, hDs i w hw, hχs w hw, hgs i w hw⟩)
  have h5 : ∀ i, ∑ j, (p ((Y i).f j) τ).map (· + ((Y i).x j : ℂ)) =
      ((Φ (D.f i) (π τ)).map (rA ℂ)).map (· + (l : ℂ) / 2) + ((Φ (D.f i) (π τ)).map (rB ℂ)).map (· - (l : ℂ) / 2) := by
    intro i
    have h6 := hIC F K A A' μ μ' π t hμ hμ' h2 hπ η κ T₀ (g i) (Y i) _ (LY i) hodd.1 hquad hηL
      (ev_of (V ∪ T) fun v hv => ⟨fun w => (bK i w).map (· * eK w), fun w hw => hgs i w (fun h => hv (hw ▸ (hOv w).1 h)), hY' i v hv⟩)
      (hgL i) (hLY i) τ
    beta_reduce at h6
    rw [← Multiset.map_coe, Multiset.coe_toList, map_rA_shift_eq_add_half, map_rB_shift_eq_sub_half] at h6
    rw [← h6]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvec F A μ p hμ hj c1 c2 _ (LY i j) τ (hYE i j) (hLY i j), Multiset.map_map]
    rfl
  rw [← h3, h4]
  simp only [h5, Finset.sum_add_distrib, multiset_map_finset_sum_eq]

theorem main : InductionPlaceByPlaceComparison → CMQuadraticCharacterExists → ExistsCMCharacterOfWeights → TwistedFormSatakeParameters → ArchimedeanListsOfTwist → ShiftedMultisetSeparation → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerExponentBound.St_cS → NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → WeakLiftUnitary → St_vec → QuadraticCMThetaSeriesExponents → St_ab := by
  intro hIC heta hchl htw hilW hsep hmod hcs hcS hup hsU hlun hvec hth h0 hA hL hS F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' π t Φ hμ hμ' h2 hj hπ hΦ f D L hE hfL hD
  have hU := hlun F K f D hE hD
  refine ⟨hU, fun τ => hsep _ _ _ ?_⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact step hIC heta hchl htw hilW hmod hcs hcS hup hsU hvec hth h0 hA hL hS F K A A' μ μ' π t Φ hμ hμ' h2 hj hπ hΦ f D L hE hfL hD hU τ l hl

end GeneralLinearForms.Proofs₂.ParameterBaseChange
