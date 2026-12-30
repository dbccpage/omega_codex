import Gln.Functoriality.Statements.AutomorphicRepresentations.ParameterExponents
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace ParameterExponents
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymmetricPowerDeduction.Loc (sup Unr)
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {n : ℕ}
def uc (π' : Cusp k (Fin n)) (h : 0 < n) (hU : π'.Unitary) : UC k := ⟨⟨n, π'⟩, h, hU⟩
theorem sat_eq (u : UC k) (v : Pl k) : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp u} v = satR u.1.2 v := Multiset.singleton_bind _ _
theorem ae_one (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (c3 : C3' k) (u : UC k) (v : Pl k) (s : (u.1.2.loc v).Sph)
    (h : ∀ z ∈ satR u.1.2 v, ‖z‖ = 1) : TotallyRealAndCMFunctoriality.Tempered u := by
  have hs : ∀ z ∈ SymmetricPowerDeduction.Loc.sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters u).fin v), ‖z‖ = 1 := by
    rw [(pu k u v).2 s]
    exact h
  exact c3 u (.inl ⟨v, cong_sup v (TotallyRealFunctoriality.ofUnitaryCusp u) (unr_zero _ _ ((pu k u v).1.1 s) hs)⟩)
theorem ae_case (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (c3 : C3' k) {rec : LocalCorrespondence.Rec} {σ : k ≃+* K} {ρ : Rep K n} {π' : Cusp k (Fin n)}
    (hk : IsRepresentationOfModelCuspForm rec σ ρ π') (h : 0 < n) (hU : π'.Unitary) (ht : ρ.RepTemperedAlmostEverywhere) : TotallyRealAndCMFunctoriality.Tempered (uc π' h hU) := by
  have : Infinite (Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, a, hs, hn⟩ := ht.exists
  obtain ⟨s, rfl⟩ := (hk.sat v a).1 hs
  exact ae_one pu c3 (uc π' h hU) _ s hn
theorem self_case (c : RankLeSixOrSevenClause k) {rec : LocalCorrespondence.Rec} {σ : k ≃+* K} {ρ : Rep K n} {π' : Cusp k (Fin n)}
    (lift : ∀ χ : Rep K 1, χ.Cuspidal → ∃ π'', IsRepresentationOfModelCuspForm rec σ χ π'') (hk : IsRepresentationOfModelCuspForm rec σ ρ π') (h : 0 < n) (hU : π'.Unitary)
    (h7 : n = 7) (hs : ρ.EssSelfDual) : TotallyRealAndCMFunctoriality.Tempered (uc π' h hU) := by
  obtain ⟨χ, hc, hχ, ev⟩ := hs
  obtain ⟨π'', hl⟩ := lift χ hc
  refine c (uc π' h hU) (.inr ⟨h7, uc π'' one_pos (hl.uni.1 hχ), rfl, ?_⟩)
  have key : ∀ v : Pl K, (∃ a c, ρ.HasSatakeParameters v a ∧ χ.HasSatakeParameters v {c} ∧ a.map (fun z => c * z⁻¹) = a) →
      ∃ c, AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp (uc π'' one_pos (hl.uni.1 hχ))} (plE σ v) = {c} ∧
        (AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp (uc π' h hU)} (plE σ v)).map (fun z => c * z⁻¹) = AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp (uc π' h hU)} (plE σ v) := by
    rintro v ⟨a, c, h1, h2, h3⟩
    refine ⟨c, ?_, ?_⟩
    · rw [sat_eq]; exact ((hl.sat v _).1 h2).2
    · rw [sat_eq]
      have e : satR (uc π' h hU).1.2 (plE σ v) = a := ((hk.sat v _).1 h1).2
      rw [e]; exact h3
  have ev' := ((plE σ).symm.injective.tendsto_cofinite).eventually ev
  filter_upwards [ev'] with v' hv
  have := key _ hv
  rwa [Equiv.apply_symm_apply] at this
end
end ParameterExponents
open RamanujanSelberg (Pl)
open SymmetricPowerDeduction.Loc (sup)
theorem ramanujan_temperedness_hypotheses_model : RamanujanTemperednessOnModel := by
  intro kit kd lift a ε rec hL k _ K _ _ σ hAd n ρ π' φ hk hU hF hyp
  have hn : 0 < n := hk.cusp.1
  have c3 := kd.c3 k hAd
  have c67 := kd.c67 k hAd
  change TotallyRealAndCMFunctoriality.Tempered (ParameterExponents.uc π' hn hU)
  rcases hyp with h | h | ⟨h7, h⟩ | ⟨v, h⟩ | ⟨τ, h⟩ | ⟨v, C, h⟩ | ⟨v, t, h⟩ | ⟨τ, b, l, s, w, h⟩
  · exact ParameterExponents.ae_case kit.parU c3 hk hn hU h
  · exact c67 _ (.inl h)
  · exact ParameterExponents.self_case c67 ((lift a ε rec hL k K σ 1).1) hk hn hU h7 h
  · exact kd.oneF k hAd (ParameterExponents.uc π' hn hU) ⟨_, (((kit.df.lc k K σ v).2.2.2 n _ _ (hF.1 v)).1.1 h)⟩
  · have e := (((kit.di.ex k K τ (τ.comp σ.toRingHom) n (famC π') (ParameterExponents.real_comp σ τ)).2 (φ.inf τ) (hF.2 τ)).2.1 0).1 h
    rw [ParameterExponents.atEmbedding_cuspFamily] at e
    exact kd.oneI k hAd (ParameterExponents.uc π' hn hU) ⟨τ.comp σ.toRingHom, ParameterExponents.int_inf (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) _ e⟩
  · exact c3 _ (.inl ⟨_, ParameterExponents.cong_sup _ (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU))
      (((kit.df.lc k K σ v).2.2.2 n _ _ (hF.1 v)).2.2.1 ⟨C, h⟩)⟩)
  · obtain ⟨x, hx⟩ := kit.gm.2.1 k K σ v n _ _ t (hF.1 v) h
    exact c3 _ (.inl ⟨_, ParameterExponents.cong_ess _ (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) x t hx⟩)
  · have e := ((kit.di.ex k K τ (τ.comp σ.toRingHom) n (famC π') (ParameterExponents.real_comp σ τ)).2 (φ.inf τ) (hF.2 τ)).2.2 b l s w
    rw [ParameterExponents.atEmbedding_cuspFamily] at e
    exact c3 _ (.inr ⟨τ.comp σ.toRingHom, ParameterExponents.cong_inf (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) _ l s e h⟩)
end AutomorphicRepComparison
end
