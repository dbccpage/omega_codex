import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.ExactTransfers_addG
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem place_under_inv_eq_gal_and_degree_eq_one (σ : Gal(K/ℚ)) (w : Pl K) : gU ((σ⁻¹ : Gal(K/ℚ)) : K →ₐ[ℚ] K) w = Hk.gal σ w ∧ gF ((σ⁻¹ : Gal(K/ℚ)) : K →ₐ[ℚ] K) w = 1 := by
  have G := separating_hecke_characters_galois_statement ℚ K
  refine ⟨?_, ?_⟩
  · have := (s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective ℚ K K (Hk.gal σ w)).1 (AlgHom.id ℚ K) σ⁻¹
    rw [← G.mul, inv_mul_cancel, G.one, placeUnder_id s_PlacesAndEmbeddings_placesAlongEmbeddingTower] at this
    exact this
  · obtain ⟨_, h⟩ := exists_galois_placeUnder_eq s_PlacesAndEmbeddings_placesAlongEmbeddingTower s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective separating_hecke_characters_galois_statement numberFieldPlaces_aux_holds ((σ⁻¹ : Gal(K/ℚ)) : K →ₐ[ℚ] K)
    exact (h w).2

theorem exists_split (dg : DegreeOnePlaceRules K) : ∃ w : Pl K, Function.Injective fun σ : Gal(K/ℚ) => Hk.gal σ w := by
  have G := separating_hecke_characters_galois_statement ℚ K
  obtain ⟨T, hT⟩ := number_field_places_unramified_statement ℚ K
  obtain ⟨w, h1, h2⟩ := (dg.inf.and_eventually (dg.up _ T.eventually_cofinite_notMem)).exists
  exact ⟨w, (G.split w (G.frob w (hT w h2)).1).1 h1⟩

theorem s_chi : St_chi := by
  intro dg ch wa K _ _ _
  have G := separating_hecke_characters_galois_statement ℚ K
  refine ⟨?_, ?_, fun fl S c σ ⟨⟨f, hf⟩, h1⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := exists_split (dg K)
    obtain ⟨μ, hμ, ho⟩ := GeneralLinearForms.Proofs₂.HeckeCharacterExistence.main separating_hecke_characters_avoidance separating_hecke_characters_aux_one exists_form_of_unramified_character ℚ K w
    refine ⟨μ, fun σ => ⟨hμ σ, fun hσ n hn h => ho σ 1 (fun e => hσ (hw e)) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)⟩⟩
    have c := (ch K).pow _ n ((ch K).mul _ _ (hμ σ) ((ch K).inv _ (hμ 1)))
    rw [div_eq_mul_inv]
    refine (ch K).ae _ c (h.mono fun v hv => ?_) w
    simpa only [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply, G.one, div_eq_mul_inv] using hv
  · refine (s_ExactTransfers_St_mk ℚ K K ⟨AlgHom.id ℚ K⟩).mono fun v hv b => (hv b).trans (Eq.symm ?_)
    refine Fintype.sum_bijective (fun σ : Gal(K/ℚ) => ((σ⁻¹ : Gal(K/ℚ)) : K →ₐ[ℚ] K)) ((algEquivEquivAlgHom ℚ K).bijective.comp inv_involutive.bijective) _ _ fun σ => ?_
    change _ = (b (gU _ v)).map (· ^ gF _ v)
    rw [(place_under_inv_eq_gal_and_degree_eq_one σ v).1, (place_under_inv_eq_gal_and_degree_eq_one σ v).2]
    simp
  · have inj : Function.Injective (Hk.gal σ : Pl K → Pl K) := Function.LeftInverse.injective (g := Hk.gal σ⁻¹) fun v => by
      rw [← G.mul, inv_mul_cancel, G.one]
    have ev : ∀ᶠ v in cofinite, Hk.gal σ v ∉ S := inj.tendsto_cofinite.eventually S.eventually_cofinite_notMem
    obtain ⟨Y, hY⟩ := weakBaseChange_algHom_self s_PlacesAndEmbeddings_placesAlongEmbeddingTower s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective separating_hecke_characters_galois_statement numberFieldPlaces_aux_holds every_place_aux_one ((σ⁻¹ : Gal(K/ℚ)) : K →ₐ[ℚ] K)
      satake_parameters_unique f (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv⟩)
    refine (wa K).ofI fl Y _ ((ev.and hY).mono fun v ⟨hv, h⟩ => ?_) (((dg K).inf.and_eventually ev).mono fun v hv => h1 _ hv.2)
    change ∀ a, Sat (gU _ v) f.φ a → Y.HasIsobaricSatakeParameters v (a.map (· ^ gF _ v)) at h
    rw [(place_under_inv_eq_gal_and_degree_eq_one σ v).1, (place_under_inv_eq_gal_and_degree_eq_one σ v).2] at h
    simpa using h _ (hf _ hv)

end GeneralLinearForms.LanglandsGroupStatements
