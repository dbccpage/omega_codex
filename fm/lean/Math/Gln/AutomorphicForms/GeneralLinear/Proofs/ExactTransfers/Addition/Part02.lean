import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Addition.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_addG
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransfers_add
variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]

theorem placeUnder_id (twr : PlacesAndEmbeddings.PlacesAlongEmbeddingTower) (P : Pl M) : RecurrencesAndSeparation.gU (AlgHom.id F M) P = P := by
  obtain ⟨w, rfl⟩ := (twr F M M (AlgHom.id F M)).2.1 P
  exact ((twr F M M (AlgHom.id F M)).2.2 M (AlgHom.id F M) w).symm

theorem exists_galois_placeUnder_eq (twr : PlacesAndEmbeddings.PlacesAlongEmbeddingTower) (ont : PlacesAndEmbeddings.PlacesFromEmbeddingsSurjective) (gal : Hk.St_gal) (up : NumberFieldPlaces.St_up) (g : M →ₐ[F] M) : ∃ σ : Gal(M/F), ∀ w, RecurrencesAndSeparation.gU g w = Hk.gal σ w ∧ RecurrencesAndSeparation.gF g w = 1 := by
  set τ : Gal(M/F) := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  have G := gal F M
  refine ⟨τ⁻¹, fun w => ?_⟩
  have e : RecurrencesAndSeparation.gU g w = Hk.gal τ⁻¹ w := by
    have := (ont F M M (Hk.gal τ⁻¹ w)).1 (AlgHom.id F M) τ
    rw [← G.mul, mul_inv_cancel, G.one, placeUnder_id twr] at this
    exact this
  refine ⟨e, ?_⟩
  have a := ((twr F M M g).1 w).2.1
  have b : _ = w.asIdeal.inertiaDeg (𝓞 F) := (G.under τ⁻¹ w).2.1
  rw [e, show (Hk.gal τ⁻¹ w).asIdeal.inertiaDeg (𝓞 F) = _ from b] at a
  exact (Nat.eq_of_mul_eq_mul_left ((up F M).2.2 w).1 (by rw [mul_one]; exact a)).symm

theorem weakBaseChange_algHom_self (twr : PlacesAndEmbeddings.PlacesAlongEmbeddingTower) (ont : PlacesAndEmbeddings.PlacesFromEmbeddingsSurjective) (gal : Hk.St_gal) (up : NumberFieldPlaces.St_up) (sig : Rq.St_sig) (g : M →ₐ[F] M) (satU : LocalZetaFunction.SatakeParametersUnique) : @WeakBaseChange M M _ _ _ _ g.toRingHom.toAlgebra := by
  intro f hf
  obtain ⟨σ, hσ⟩ := exists_galois_placeUnder_eq twr ont gal up g
  have G := gal F M
  have hf' : {v | ¬∃ a, Sat v f.φ a}.Finite := hf
  have : ∀ v, ∃ a, (∃ a, Sat v f.φ a) → Sat v f.φ a := fun v => by
    by_cases e : ∃ a, Sat v f.φ a
    · obtain ⟨a, e⟩ := e; exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose a ha using this
  obtain ⟨f', h⟩ := sig F M σ hf'.toFinset (hf'.toFinset.image (Hk.gal σ⁻¹)) a
    (fun w hw hh => hw (Finset.mem_image.2 ⟨_, hh, by rw [← G.mul, inv_mul_cancel, G.one]⟩)) ⟨f, fun v hv => ha v (by simpa using hv)⟩
  refine ⟨⟨1, fun _ => f', fun _ => 0⟩, ?_⟩
  filter_upwards [(hf'.toFinset.image (Hk.gal σ⁻¹)).eventually_cofinite_notMem] with w hw b hb
  change Sat (RecurrencesAndSeparation.gU g w) f.φ b at hb
  change RealIsobaricSum.HasIsobaricSatakeParameters _ w (b.map (· ^ RecurrencesAndSeparation.gF g w))
  rw [(hσ w).1] at hb
  rw [(hσ w).2, satU M _ _ _ _ _ f.cusp.ne hb (ha _ ⟨b, hb⟩)]
  exact ⟨fun _ => a (Hk.gal σ w), fun _ => h w hw, by simp⟩

theorem multiset_map_finset_sum₂₈ {ι : Type} (s : Finset ι) (X : ι → Multiset ℂ) (f : ℂ → ℂ) : (∑ i ∈ s, X i).map f = ∑ i ∈ s, (X i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) X s

theorem main : ProductsFromTransfers.MultisetSeparationByShifts → ArchimedeanConverse.InducedParameterProjectionFormula → PlacesAndEmbeddings.PlacesAlongEmbeddingTower → PlacesAndEmbeddings.PlacesFromEmbeddingsSurjective → Hk.St_gal → NumberFieldPlaces.St_up → Rq.St_sig → LocalZetaFunction.SatakeParametersUnique → ExactTransfers.IsobaricParameterRules → ExactTransfers.UnramifiedCharactersWithExponents → ExactTransfers.InductionInfinitesimalCharacters → ExactTransfers.St_hlP → ExactTransfers.BaseChangeInfinitesimalCharacters → ExactTransfers.St_mk → ExactTransfers.St_addG := by
  intro sep qP twr ont gal up sig satU hl hk hI hP hR mk F M _ _ _ _ _ _ wp ad wi wM
  refine addI_of hl fun a b A B C ha hb hc τ => ?_
  have ex : ∀ g : M →ₐ[F] M, ∃ D, HasIsobaricInfinitesimalCharacter₂ (ProductsFromTransfers.tn (letI := g.toRingHom.toAlgebra; res M a) b) D := fun g => by
    obtain ⟨L, l1, -⟩ := @hR M M _ _ _ _ g.toRingHom.toAlgebra (weakBaseChange_algHom_self twr ont gal up sig g satU) a A ha
    obtain ⟨D, d1, -⟩ := hP M wM _ _ _ _ l1 hb
    exact ⟨D, d1⟩
  choose D hD using ex
  have e1 : C = D (AlgHom.id F M) := (hl M).1 _ _ _ _ hc (hD _) (Eventually.of_forall fun w => by
    obtain ⟨σ, hσ⟩ := exists_galois_placeUnder_eq twr ont gal up (AlgHom.id F M)
    change ten (a w) (b w) = ten ((a (RecurrencesAndSeparation.gU (AlgHom.id F M) w)).map (· ^ RecurrencesAndSeparation.gF (AlgHom.id F M) w)) (b w)
    rw [placeUnder_id twr, (hσ w).2]; simp)
  obtain ⟨σ, hσ, hκ⟩ := hk M M
  rw [e1]
  refine congrFun (sep _ (fun g : M →ₐ[F] M => σ (τ.comp g.toRingHom)) (fun g => D g τ) (fun g => ap (A (τ.comp g.toRingHom)) (B τ)) (hσ.comp (emb_inj τ)) fun N => ?_) (AlgHom.id F M)
  rw [← emb_sum (AlgHom.id F M) τ fun τ' => (ap (A τ') (B τ)).map (· + (N : ℂ) * σ τ')]
  refine multiset_eq_of_sum_shift_eq sep σ hσ {τ' | τ'.comp (algebraMap F M) = τ.comp (algebraMap F M)} (fun τ => ∑ g : M →ₐ[F] M, (D g τ).map (· + (N : ℂ) * σ (τ.comp g.toRingHom)))
    (fun τ₁ => ∑ τ' with τ'.comp (algebraMap F M) = τ.comp (algebraMap F M), (ap (A τ') (B τ₁)).map (· + (N : ℂ) * σ τ')) (fun N' => ?_) τ (by simp)
  obtain ⟨κ, k1, k2⟩ := hκ N
  obtain ⟨κ', k3, -⟩ := hκ N'
  have T := (hl M).2.2.2.2.2
  have a1 := isobaric_condition_tensor hl hP wp ad (hI F M wi _ _ (T a A κ _ ha k1)) (hI F M wi _ _ (T b B κ' _ hb k3))
  have a2 := hI F M wi _ _ ((hl M).2.1 _ (ProductsFromTransfers.tn (res M (WhittakerExponentBound.ind M (SatakeSystemBackground.tw a κ) : Sys F)) (SatakeSystemBackground.tw b κ')) _
    (isobaric_condition_sum hl _ _ fun g : M →ₐ[F] M => T _ _ κ' _ (T _ _ _ _ (hD g) (k2 g.toRingHom)) k3) ((mk F M M ⟨AlgHom.id F M⟩).mono fun P hP => by
      simp only [ProductsFromTransfers.tn, hP, tensor_finset_sum_left₂]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [@res_tw M M _ _ _ _ g.toRingHom.toAlgebra a κ]
      exact (tensor_map_mul_map_mul _ _ _ _).symm))
  have e := congrFun ((hl F).1 _ _ _ _ a2 a1 (Eventually.of_forall fun v => (qP F M _ _ v).symm)) (τ.comp (algebraMap F M))
  simp only [ap_sum, ap_map] at e
  simp only [multiset_map_finset_sum₂₈]
  exact e

end GeneralLinearForms.Proofs₂.ExactTransfers_addG
