import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ExactLocalFactors
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
namespace ArtinSoluble.X.D10
open NumberField Filter ArtinSoluble.Z ArtinSoluble.Z.Form
namespace AutomorphicRepresentation₂
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}

open InfinitePlace InfinitePlace.Completion in
theorem exists_wt {ρ : AutomorphicRepresentation.Rep F n} (h : ρ.RecAt τ a) : ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u := by
  obtain r | c := (InfinitePlace.mk τ).isReal_or_isComplex
  · obtain ⟨b, l, u, _, _, -, w, -⟩ := h.1 (ringEquivRealOfIsReal r)
    exact ⟨b, l, u, w⟩
  obtain ⟨e, k, v⟩ : ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y := by
    have k : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
    have v (y : F) : ringEquivComplexOfIsComplex c (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y := extensionEmbedding_coe _ _
    generalize ringEquivComplexOfIsComplex c = e at k v
    obtain h | h := embedding_mk_eq τ <;> simp only [h] at v
    exacts [⟨e, k, v⟩, ⟨e.trans starRingAut, k.star, fun y => (congrArg star (v y)).trans (star_star _)⟩]
  obtain ⟨b, l, u, w, -⟩ := h.2 e k v
  exact ⟨b, l, u, w⟩

theorem finrank_wt (W : ArchimedeanLanglandsParameter.WeilCheck) {b l u} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (l' u') : Module.finrank ℂ (CompletedLFunctionResults.wt a l' u') = {i | l i = l' ∧ u i = u'}.ncard := by
  suffices e : CompletedLFunctionResults.wt a l' u' = .span ℂ (b '' {i | l i = l' ∧ u i = u'}) by
    rw [e, Set.image_eq_range]
    exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans Nat.card_eq_fintype_card.symm
  refine le_antisymm (fun y m => b.mem_span_image.2 fun i hi => AutomorphicRepresentationsGL.complexCharacter_injective fun z => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨x, e⟩ : ∃ x : ArchimedeanLanglandsParameter.W τ, x.1.val = z.1 := ⟨⟨z.map Quaternion.ofComplex.toMonoidHom, (W F τ _).2 (.inl ⟨rfl, rfl⟩)⟩, rfl⟩
    simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at m
    have : b.coord i ∘ₗ a x = ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z • b.coord i := b.ext fun j => by simp +contextual [h.1 x z j e, Finsupp.single_apply]
    have := LinearMap.congr_fun this y
    rw [LinearMap.comp_apply, m x z e, map_smul] at this
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hi) this.symm
  · rintro _ ⟨i, ⟨rfl, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, CompletedLFunctionResults.wt, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    exact fun x z => h.1 x z i
end AutomorphicRepresentation₂

theorem finiteFactorAgreementImplication_holds : ArtinGalois.ZZ.FiniteFactorAgreementImplication := by
  rintro ⟨fn, ⟨⟨uniq, link, -⟩, -⟩, -⟩ a ε r L π
  obtain ⟨ρ, c, u, s⟩ := (link π.K).2 π.f
  obtain ⟨φ, h⟩ := ((fn.1.2.2 a ε r L).1 _ _ ρ c).2.1
  refine ⟨ρ, φ, c, u, h, π.sph.mono fun w => .imp fun _ h => ⟨h, s _ _ h⟩, fun w V => ?_⟩
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison π.K π.f.n
  obtain ⟨P, o⟩ := AutomorphicRepComparison.dnR _ _ e he ρ c
  obtain ⟨-, -, un, -, loc, sat, -⟩ := AutomorphicRepComparison.ofR _ _ e he c.1 ρ P o
  obtain ⟨σ, i, par⟩ := IsCusp.par (π := π) (P := P) ⟨un.1 u, π.sph.mono fun w ⟨_, h⟩ => by rwa [((sat _ _).1 (s _ _ h)).2]⟩ L w
  obtain ⟨σ', l, i'⟩ := h.1 w
  have good : (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ).Good := let ⟨⟨y, n⟩, h⟩ := (LiftingRingComputation.irr_iff σ.π).1 σ.irr; ⟨σ.smooth, ⟨⟨y, 0, n⟩⟩, h⟩
  have := FC.iso_trans ((L.2.2.inj _ _ _ _).1 (uniq _ _ ρ w σ σ' ((loc w _ good).2 i) l)) i'
  exact (par V).trans ⟨fun h => FC.iso_trans (FC.iso_symm h) this, fun h => FC.iso_trans this (FC.iso_symm h)⟩

theorem exists_automorphicRepresentation_of_form : ArtinGalois.ZZ.LinkOfFinitePart := by
  rintro ⟨-, ⟨⟨-, link, -⟩, -⟩, -, -, -, ⟨-, ⟨W, -⟩, -, -, norm, conj, -⟩, -⟩ fin a ε r L π -
  obtain ⟨ρ, φ, c, un, h, s, par⟩ := fin a ε r L π
  obtain ⟨cusp, -, f, m, n, sat⟩ := (link π.K).1 _ ρ c un
  obtain ⟨P, hP⟩ := exists_isCusp π
  have lk := FC.link (P := P) c.1 (cusp f m n) <| by
    filter_upwards [s, hP.sat] with w ⟨_, s, t⟩ k
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P w (FC.link c.1 π.f.cusp hP.sat)).1 _ s).2]; exact sat _ _ t
  refine ⟨ρ, φ, c, un, h, s, par, fun σ => ?_⟩
  obtain ⟨b, l, u, w⟩ := AutomorphicRepresentation₂.exists_wt (h.2 σ)
  exact ⟨l, u, AutomorphicRepresentation₂.finrank_wt W w, (lk.2 _ _ (((norm _ _ ρ σ _ c (h.2 σ)).1 b l u w).2 f m)).symm.trans (hP.inf _),
    (lk.2 _ _ (conj _ _ ρ σ _ c (h.2 σ) b l u w f m)).symm.trans (hP.inf _)⟩

end ArtinSoluble.X.D10
