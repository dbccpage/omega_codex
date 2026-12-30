import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.FreeGenerators

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω'] {ι' : Kb k →+* Ω'}
  {J : Ω →+* Ω'} {res : (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω)} {m : ℕ} {y : Fin m → k}

def asR (h : IsRestrictionAlongEmbedding ι ι' J res) : Geo K Ω' →* Geo k Ω :=
  (res.comp (Geo K Ω').subtype).codRestrict _ fun γ => h.geo γ γ.2

theorem continuous_geometricRestriction (h : IsRestrictionAlongEmbedding ι ι' J res) : Continuous (asR h) :=
  (h.cont.comp continuous_subtype_val).subtype_mk _

theorem surjective_geometricRestriction (h : IsRestrictionAlongEmbedding ι ι' J res) : Function.Surjective (asR h) := fun δ => by
  obtain ⟨γ, h1, h2⟩ := h.onto δ δ.2
  exact ⟨⟨γ, h1⟩, Subtype.ext h2⟩

theorem admissible_comap_geometricRestriction (h : IsRestrictionAlongEmbedding ι ι' J res) (h' : RestrictionRespectsInertia ι ι' J res) {V : Subgroup (Geo k Ω)} (hV : Adm k y V) :
    Adm K (fun c : Fin m => algebraMap k K (y c)) (V.comap (asR h)) := by
  refine ⟨hV.1.comap _, hV.2.1.preimage (continuous_geometricRestriction h), fun δ hδ => ?_⟩
  rcases h'.out m y δ hδ with e | e
  · have : asR h δ = 1 := Subtype.ext e
    rw [Subgroup.mem_comap, this]; exact one_mem _
  · exact hV.2.2 (asR h δ) e

theorem tup_asR_of_constant_extension (h : IsRestrictionAlongEmbedding ι ι' J res) (h' : RestrictionRespectsInertia ι ι' J res) {δ : Fin (m + 1) → Geo K Ω'}
    (hδ : IsInertiaGeneratingTuple K (fun c : Fin m => algebraMap k K (y c)) δ) : IsInertiaGeneratingTuple k y fun c => asR h (δ c) := by
  refine ⟨fun c => ?_, ?_, fun V hV => ?_⟩
  · obtain ⟨O, h1, h2⟩ := hδ.1 c
    exact ⟨_, h'.liesOverPoint₄ O _ h1, h'.ine O _ h2⟩
  · obtain ⟨O, h1, h2⟩ := hδ.2.1
    exact ⟨_, h'.atI O h1, h'.ine O _ h2⟩
  · obtain ⟨h1, h2⟩ := hδ.2.2 _ (admissible_comap_geometricRestriction h h' hV)
    rw [Subgroup.mem_comap, map_list_prod, List.map_ofFn] at h1
    refine ⟨h1, top_unique fun f _ => ?_⟩
    obtain ⟨γ, rfl⟩ := surjective_geometricRestriction h f
    have h6 : (⊤ : Subgroup (Geo K Ω')) ≤ (Subgroup.closure (Set.range fun c => asR h (δ c)) ⊔ V).comap (asR h) := by
      rw [← h2]
      refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.comap_mono le_sup_right)
      rintro _ ⟨c, rfl⟩
      exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨c, rfl⟩)
    exact h6 trivial

theorem quotients_of_constantExtension (h : IsRestrictionAlongEmbedding ι ι' J res) (h' : RestrictionRespectsInertia ι ι' J res)
    (hk : ∀ V : Subgroup (Geo K Ω'), Adm K (fun c : Fin m => algebraMap k K (y c)) V → (asR h).ker ≤ V)
    (hQ : Quo K Ω' fun c : Fin m => algebraMap k K (y c)) : Quo k Ω y := by
  intro G _ _ g hg
  have := as_cpt (K := K) (Ω := Ω')
  obtain ⟨q, q1, q2⟩ := hQ G g hg
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨q', c1, c2⟩ := ge_fac (asR h) q (continuous_geometricRestriction h) (surjective_geometricRestriction h) (as_lc q q2.2.1).continuous (hk _ q2)
  refine ⟨q', fun a => ?_, inferInstance, (isOpen_discrete ({1} : Set G)).preimage c1, fun δ hδ => ?_⟩
  · obtain ⟨γ, rfl⟩ := q1 a
    exact ⟨asR h γ, c2 γ⟩
  · obtain ⟨γ, h1, g0, h2, h3⟩ := h'.up m y δ hδ
    have hγ : γ ∈ Geo K Ω' := (as_out h1).1
    have e : asR h ⟨γ, hγ⟩ = ⟨g0, h2⟩ * δ * ⟨g0, h2⟩⁻¹ := Subtype.ext h3
    have e2 := c2 ⟨γ, hγ⟩
    rw [e, MonoidHom.mem_ker.1 (q2.2.2 ⟨γ, hγ⟩ h1), map_mul, map_mul, map_inv, mul_inv_eq_one,
      mul_eq_left] at e2
    exact e2

theorem generatorsAndQuotients_of_complex (h1 : ComplexGeneratorTuple) (h2 : ComplexQuotients) (h3 : Dn_Cut) (h4 : Emb_Cut) (h5 : Res_Cut) : GeneratorsAndQuotients := by
  classical
  intro k _ _ Ω _ _ _ _ _ m y hk hy
  obtain ⟨j⟩ := h4 k hk
  let _ : Algebra k ℂ := j.toAlgebra
  let Ω' := AlgebraicClosure (RatFunc ℂ)
  let _ : Algebra k Ω' := ((algebraMap ℂ Ω').comp j).toAlgebra
  let ι' : Kb k →ₐ[k] Ω' := IsAlgClosed.lift
  obtain ⟨J, res, h, h'⟩ := h5 k Ω (rsι (K := k) (Ω := Ω)) ℂ Ω' ι'.toRingHom (fun c => constantsEmbedding_algebraMap c)
    (fun c => ι'.commutes c)
  have hy' : Function.Injective fun c : Fin m => algebraMap k ℂ (y c) := j.injective.comp hy
  obtain ⟨δ, hδ⟩ := h1 Ω' m _ hy'
  refine ⟨⟨_, tup_asR_of_constant_extension h h' hδ⟩, quotients_of_constantExtension h h' (fun V hV γ hγ => ?_) (h2 Ω' m _ hy')⟩
  have := isAlgClosed_of_isAlgClosure_ratFunc k Ω
  refine h3 ℂ Ω' m _ J.fieldRange (Finset.univ.image δ) (IsAlgClosed.of_ringEquiv Ω _ J.rangeRestrictFieldEquiv)
    ⟨_, h.mapCoordinate⟩ (fun c => ⟨_, (h.cst (algebraMap k (Kb k) (y c))).trans (ι'.commutes _)⟩) (fun V hV => ?_) V hV γ ?_
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (hδ.2.2 V hV).2
  · rintro _ ⟨z, rfl⟩
    have e : res γ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hγ)
    rw [← h.eqv, e]; rfl

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
