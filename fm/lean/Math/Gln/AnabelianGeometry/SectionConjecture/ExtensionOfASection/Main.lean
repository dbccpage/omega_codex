import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.InertiaLifts
import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.GroupTheory
import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.MarkedCurveConstruction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

variable {K F F₀ Φ L F₁ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
  [Algebra F₀ (unr K F ∅)] [IsScalarTower F F₀ (unr K F ∅)] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)] [Field Φ] [Algebra F Φ]
  [Field L] [Algebra Φ L] [Algebra F L] [IsScalarTower F Φ L] [Field F₁] [Algebra (AlgebraicClosure F) F₁] [Algebra Φ F₁] [Algebra F₁ L] [Algebra (AlgebraicClosure F) L]
  [IsScalarTower Φ F₁ L] [IsScalarTower (AlgebraicClosure F) F₁ L] [IsScalarTower F (AlgebraicClosure F) L]

theorem exists_nu (F' F₂ T : Type) [Field F'] [Field F₂] [Field T] [Algebra F' F₂] [Algebra F₂ T] [Algebra F' T] [IsScalarTower F' F₂ T]
    [Normal F' T] : ∃ ν : (T ≃ₐ[F₂] T) →ₜ* (T ≃ₐ[F'] T), Function.Injective ν ∧ ∀ δ y, ν δ y = δ y := by
  obtain ⟨ν, hν⟩ := exists_res (algebraMap F' F₂) (RingHom.id T) fun a => IsScalarTower.algebraMap_apply F' F₂ T a
  replace hν (δ y) : ν δ y = δ y := hν δ y
  exact ⟨ν, fun δ δ' h => AlgEquiv.ext fun y => by rw [← hν, h, hν], hν⟩

variable {ι : (AlgebraicClosure K) →ₐ[K] unr K F ∅} {i : F →+* Φ} {z₀ : Red F₀ (AlgebraicClosure F)} {η : ValuationSubring Φ} {i₁ : F₀ →+* F₁} {ηb : Place (AlgebraicClosure F) F₁}
  (G : Gen ι i z₀ η L i₁ ηb)
include G

theorem Gen.extOf (hS : GrothendieckSpecialisation) (hM : M) (hRE : RiemannExistenceStatement) (hU : U) (hC : ConstExt) (hR : RiemannRochStatement) (hg : 2 ≤ genus K F)
    (s : Gal K →ₜ* FundamentalGroupOutside K F ∅) (hs : ∀ σ a, s σ (ι a) = ι (σ a)) : ∃ X β, ExtOf ι s X β := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := G.m.galois
  have := G.m.galois₂
  obtain ⟨ν, iν, hν⟩ := exists_nu Φ F₁ L
  obtain ⟨e₂, c, hc, hec, he⟩ := G.exists_e₂ hU
  obtain ⟨r₁, hr₁⟩ := exists_res (algebraMap F Φ) (e₁ K F L) e₁_algebraMap
  obtain ⟨r₂, hr₂⟩ := exists_res i e₂ (G.e₂_algebraMap he)
  obtain ⟨c₁, g₁, -⟩ := hC.curve _ _ _ _ _ G.curve₀ G.m.ce
  have g₂ : 2 ≤ genus (AlgebraicClosure F) F₁ := (hg.trans (hC.curve _ _ _ _ _ G.curve G.h₀).2.1).trans g₁
  obtain ⟨g, hg₁, -⟩ := (hR _ _ c₁).riemannRoch
  obtain ⟨a, b, d, ht, hd⟩ := type_of_unr hRE ηb g G.cardΩ c₁ hg₁ G.m.isUnramified_geometric
  have centre := hM.centre _ _ L ηb G.cardΩ c₁ (one_le_two.trans g₂) G.m.isUnramified_geometric
  have eq₁ {γ τ} : r₁ γ = τ ↔ ∀ y, γ (e₁ K F L y) = e₁ K F L (τ y) :=
    ⟨fun h y => by rw [← h, hr₁], fun h => AlgEquiv.ext fun y => (e₁ K F L).injective ((hr₁ _ _).trans (h y))⟩
  obtain ⟨X, β, μ, iμ, kμ, hcu, hty, hβ, hp, hsec, hlift⟩ := exists_ext ν r₁ r₂ (pr F ι) s (cusps {ηb.1}) a b d ht hd iν
    ⟨by
      rintro _ ⟨σ, rfl⟩ γ
      obtain ⟨σ', h⟩ := G.exists_conj hν γ σ
      exact ⟨σ', eq_mul_inv_of_mul_eq h⟩⟩ centre (fun σ => (constantProjection_eq_iff _ _ _).2 (hs σ))
    (fun γ => (constantProjection_eq_iff _ _ _).2 fun y => (e₁ K F L).injective (by rw [hr₁, ← G.e₂_ι he, ← G.e₂_ι he, ι_pr, hr₂]))
    (fun δ => eq₁.2 fun y => by
      rw [hν, e₁_apply, IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L, δ.commutes, ← IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L]; rfl)
    (fun γ h => G.ker hν he hr₂ hS γ (eq₁.1 h))
    (fun τ h => by
      obtain ⟨δ, hδ⟩ := G.exists_over he hC τ ((constantProjection_eq_iff _ _ _).1 h)
      exact ⟨δ, AlgEquiv.ext fun y => e₂.injective (by rw [hr₂, hν, hδ])⟩)
    (G.m.conj_cusps hν)
    ⟨stab F₁ c, ⟨c, hc, rfl⟩, fun τ => by
      obtain ⟨σ, hσ⟩ := exists_liftΩ τ
      obtain ⟨γ, h1, h2⟩ := G.m.exists_fix hν c hc σ
      have h3 (y) : γ (e₁ K F L y) = e₁ K F L (τ y) := ((constantProjection_eq_iff _ _ _).1 h1 y).trans (congrArg (algebraMap (AlgebraicClosure F) L) (hσ y))
      refine ⟨γ, eq₁.2 h3, AlgEquiv.ext fun y => eq_of_sub c (e₁ K F L) (fun _ => Gen.const_mem hc _) ?_, ?_⟩
      · have h4 := (h2.nonunits _).2 (hec y)
        rw [map_sub, h3, ← hr₂] at h4
        simpa using sub_mem h4 (hec (r₂ γ y))
      · rw [G.m.conj_stab hν, (carries_push γ c).eq h2]⟩
  refine ⟨X, β, ⟨g, by exact_mod_cast hg₁ ▸ g₂, hty⟩, hβ, fun γ y => by rw [← hp, ι_pr], hsec, ?_⟩
  intro k F' _ _ _ _ i' j res z hk hres hi' hz
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := (j : (AlgebraicClosure K) →+* (AlgebraicClosure k)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k) := .of_algebraMap_eq fun a => (j.commutes a).symm
  obtain ⟨z', -, hz'⟩ := exists_comap z (algebraMap F₀ (unr K F ∅))
  obtain ⟨x, F₂, _, _, _, _, _, _, _, _, i₂, xb, m⟩ := exists_mk hU hC G.curve G.h₀ i' hi' z'
    (fun a => by rw [hz', G.hι]; exact hz.1 a) fun σ => by
      obtain ⟨a₀, ha⟩ := exists_restr₀ G.h₀ (s (res σ))
      exact ⟨a₀, fun y y' => by rw [hz', hz', ha, ← point_iff hz]⟩
  obtain ⟨e, he₁, he₂, he₃⟩ := G.loc hν hS hs m hk (res := res) hres (z₁ := z) hz hz'
  obtain ⟨ν', iν', hν'⟩ := exists_nu F' F₂ (unr k F' {x})
  obtain ⟨α, h1, h2, h3, h4⟩ := glue (ν'.comp ⟨e.toMonoidHom, he₁⟩) (pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) (unr k F' {x}))) μ X.pr res centre
    (iν'.comp e.injective) (fun γ => by rw [← m.mem_range hν', ← e.surjective.range_comp]; rfl) iμ kμ (constantProjection_surjective m.curve _) hres.inj
    fun h => by
      obtain ⟨γ, h1, h2⟩ := he₃ h
      obtain ⟨ε, h3, h4⟩ := hlift γ _ (eq₁.2 h1)
      refine ⟨ε, h3, fun δ => ?_⟩
      obtain ⟨δ', h5, h6⟩ := h2 δ
      exact ⟨δ', h4 _ _ h5, AlgEquiv.ext fun y => ((hν' _ _).trans (h6 y)).trans (congrArg h (hν' _ _).symm)⟩
  refine ⟨⟨x, m.place⟩, m.rat, m.curve, Set.finite_singleton x, fun v hv => hv ▸ m.place, _, α, h1, h2,
    fun γ σ h => by rw [h3, (constantProjection_eq_iff _ _ _).2 h], ?_⟩
  rw [hcu, m.cuspInertiaGroups_eq hν', ← he₂, Set.image_image, Set.image_image]
  refine Set.image_congr fun I _ => ?_
  rw [Subgroup.map_map, Subgroup.map_map]
  exact congrArg (I.map ·) (MonoidHom.ext fun δ => (h4 δ).symm)

end SectionExtension₂

open SectionExtension₂ Cardinal in
theorem exists_extension_of_section (hS : GrothendieckSpecialisation) (hM : M) (hRE : RiemannExistenceStatement) (hU : U) (hC : ConstExt) (hR : RiemannRochStatement) : E := by
  intro K F _ _ _ _ ι s hF hg hs
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨F₀, _, _, _, _, _, hι, h₀⟩ := exists_geo hF ι
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure F) :=
    ((algebraMap (unr K F ∅) (AlgebraicClosure F)).comp (ι : AlgebraicClosure K →+* unr K F ∅)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F) :=
    .of_algebraMap_eq fun a => congrArg Subtype.val (ι.commutes a).symm
  obtain ⟨Φ, _, _, i, hi⟩ := hC.ex K F F hF
  obtain ⟨z₀, hz⟩ := exists_ofHom ((algebraMap (unr K F ∅) (AlgebraicClosure F)).comp (algebraMap F₀ _))
  have := normal_of_constExt h₀
  obtain ⟨η, F₁, _, _, _, _, _, _, _, _, i₁, ηb, m⟩ := exists_mk hU hC hF h₀ i hi z₀
    (fun a => (hz _ _).2 (congrArg Subtype.val (hι a))) fun σ => by
      obtain ⟨τ, hτ⟩ := exists_restr (F := F) ((algebraMap (unr K F ∅) (AlgebraicClosure F)).comp (algebraMap F₀ _))
        ((σ : AlgebraicClosure F →+* AlgebraicClosure F).comp ((algebraMap (unr K F ∅) _).comp (algebraMap F₀ _))) fun a => by
          simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
          exact (σ.commutes a).symm
      exact ⟨τ, fun y y' => by rw [hz, hz, hτ]; exact σ.injective.eq_iff.symm⟩
  exact Gen.extOf ⟨hF, (hC.curve _ _ _ _ _ hF h₀).1, card_alg (F := ℚ) (by simp [aleph0_le_continuum]), h₀, hι, fun _ => rfl, hi, hz, m⟩
    hS hM hRE hU hC hR hg s hs

end SectionsAndComplements.FunctionField₂
