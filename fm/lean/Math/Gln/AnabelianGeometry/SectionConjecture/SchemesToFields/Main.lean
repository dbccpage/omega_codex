import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.EtalePath
import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Genus

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

theorem spec_one : spec (1 : Gal K) = 𝟙 _ := specMap_id₈ _

theorem spec_geom (x : RatPoint X) (σ : Gal K) : spec σ ≫ gp x.geometricPoint₂ = gp x.geometricPoint₂ := specMap_galois_comp σ (rp x)

section formal
variable {ξ ξ' ξ'' : GeomPoint X}

theorem hom_inv {Φ Ψ : Cover X ⥤ Type} (p : Φ ≅ Ψ) {Y : Cover X} (y : Ψ.obj Y) : p.hom.app Y (p.inv.app Y y) = y :=
  congr($(p.inv_hom_id_app Y) y)

theorem inv_hom {Φ Ψ : Cover X ⥤ Type} (p : Φ ≅ Ψ) {Y : Cover X} (y : Φ.obj Y) : p.inv.app Y (p.hom.app Y y) = y :=
  congr($(p.hom_inv_id_app Y) y)

theorem iso_ext {Φ Ψ : Cover X ⥤ Type} {p q : Φ ≅ Ψ} (h : ∀ Y y, p.hom.app Y y = q.hom.app Y y) : p = q := by
  refine Iso.ext ?_
  ext Y y
  exact h Y y

theorem above_symm {p : fibre ξ ≅ fibre ξ'} (h : Above p 1) : Above p.symm 1 := fun Y y L _ _ _ c hc => by
  have := h Y (p.inv.app Y y) L c hc
  rw [hom_inv, spec_one, Category.id_comp] at this
  rw [spec_one, Category.id_comp]
  exact this.symm

theorem above_trans {p : fibre ξ ≅ fibre ξ'} {q : fibre ξ' ≅ fibre ξ''} {σ τ : Gal K} (h : Above p σ) (h' : Above q τ) :
    Above (p ≪≫ q) (τ * σ) := fun Y y L _ _ _ c hc => by
  have := h' Y (p.hom.app Y y) L c hc
  rw [h Y y L c hc] at this
  exact this.trans (specMap_comp_assoc₂ _ _ _)

theorem isOf_conj {s t : Section ξ} {x : RatPoint X} (hs : s.IsSectionOfPoint x) (h : s.IsGeometricallyConjugate t) : t.IsSectionOfPoint x := by
  obtain ⟨p, hp, H⟩ := hs
  obtain ⟨δ, hδ, H'⟩ := h
  refine ⟨p ≪≫ δ, by simpa using above_trans hp hδ, fun σ Y y => ?_⟩
  rw [H']
  change δ.hom.app Y ((s.toHom σ).hom.app Y (δ.inv.app Y (δ.hom.app Y (p.hom.app Y y)))) = δ.hom.app Y (p.hom.app Y _)
  rw [inv_hom δ, H]

theorem conj_of_isOf {s t : Section ξ} {x : RatPoint X} (hs : s.IsSectionOfPoint x) (ht : t.IsSectionOfPoint x) : s.IsGeometricallyConjugate t := by
  obtain ⟨p, hp, H⟩ := hs
  obtain ⟨q, hq, H'⟩ := ht
  refine ⟨p.symm ≪≫ q, by simpa using above_trans (above_symm hp) hq, fun σ => iso_ext fun Y y => ?_⟩
  change _ = q.hom.app Y (p.inv.app Y ((s.toHom σ).hom.app Y (p.hom.app Y (q.inv.app Y y))))
  rw [H, inv_hom, ← H', hom_inv]

theorem equivalence_conj (ξ : GeomPoint X) : Equivalence (Section.IsGeometricallyConjugate (ξ := ξ)) where
  refl s := ⟨1, fun Y y L _ _ _ c _ => by rw [spec_one, Category.id_comp]; rfl, fun σ => by simp⟩
  symm := fun ⟨δ, hδ, H⟩ => ⟨δ⁻¹, above_symm hδ, fun σ => by rw [H]; group⟩
  trans := fun ⟨δ, hδ, H⟩ ⟨ε, hε, H'⟩ => ⟨ε * δ, (mul_one (1 : Gal K) ▸ above_trans hδ hε :), fun σ => by rw [H', H]; group⟩

theorem exists_isOf (x : RatPoint X) (p : fibre x.geometricPoint₂ ≅ fibre ξ) (hp : Above p 1) : ∃ s : Section ξ, s.IsSectionOfPoint x := by
  let a : Gal K →* EtaleFundamentalGroup x.geometricPoint₂ := galAut (AlgebraicClosure K) (rp x)
  have ha (σ : Gal K) : Above (a σ) σ := fun Y y L _ _ _ c _ => Category.assoc _ _ _
  have hs (σ : Gal K) : p.conjAut (a σ) = p.symm ≪≫ a σ ≪≫ p := p.conjAut_apply _
  refine ⟨⟨⟨p.conjAut.toMonoidHom.comp a, ?_⟩, fun σ => ?_⟩, p, hp, fun σ Y y => ?_⟩
  · refine continuous_iInf_rng.2 fun Y => continuous_iInf_rng.2 fun y => continuous_induced_rng.2 ?_
    let : TopologicalSpace ((fibre ξ).obj Y) := ⊥
    have : DiscreteTopology ((fibre ξ).obj Y) := ⟨rfl⟩
    refine continuous_discrete_rng.2 fun y' => ?_
    convert isOpen_galAut_eq (E := AlgebraicClosure K) (rp x) (p.inv.app Y y) (p.inv.app Y y') using 1
    ext σ
    change (p.conjAut (a σ)).hom.app Y y = y' ↔ (a σ).hom.app Y (p.inv.app Y y) = p.inv.app Y y'
    rw [hs]
    change p.hom.app Y ((a σ).hom.app Y (p.inv.app Y y)) = y' ↔ _
    exact ⟨fun h => by rw [← h, inv_hom], fun h => by rw [h, hom_inv]⟩
  · change Above (p.conjAut (a σ)) σ
    rw [hs]
    simpa using above_trans (above_symm hp) (above_trans (ha σ) hp)
  · change (p.conjAut (a σ)).hom.app Y _ = _
    rw [hs]
    change p.hom.app Y ((a σ).hom.app Y (p.inv.app Y (p.hom.app Y y))) = _
    rw [inv_hom]
    rfl

theorem geom_injective {x x' : RatPoint X} (h : x.geometricPoint₂ = x'.geometricPoint₂) : x = x' :=
  Over.OverMorphism.ext (specMap_cancel₂ (z := rp x) (z' := rp x') (algebraMap K (AlgebraicClosure K)) (congrArg gp h))
end formal

variable {F : Type} [Field F] [Algebra K F] [CharZero K] {ξ ξ' : GeomPoint X}

section separated
variable [IsSeparated X.hom] {G : Generic X F} {hF : IsCurve K F} {S : Set (ValuationSubring F)}
  {ι : AlgebraicClosure K →ₐ[K] unr K F S} {w w' : ValuationSubring (unr K F S)}

theorem Lies.above_one (h : Lies G hF ι w ξ) (h' : Lies G hF ι w' ξ') : Above (h.path.symm ≪≫ h'.path) 1 := by
  have := (h.above_iff h' 1 1).2 (map_one _)
  rwa [map_one] at this

theorem Lies.exists_path (h : Lies G hF ι w ξ) (p : fibre ξ' ≅ fibre ξ) (hp : Above p 1) :
    ∃ (w' : _) (h' : Lies G hF ι w' ξ'), p = h'.path.symm ≪≫ h.path := by
  obtain ⟨w₁, h₁⟩ := exists_lies G hF ι h.cusps ξ'
  obtain ⟨δ, hδ⟩ := (G.galAut_bijective hF h.cusps).2 (h₁.path ≪≫ p ≪≫ h.path.symm)
  have e : p = h₁.path.symm ≪≫ galAut _ G.η δ ≪≫ h.path := by rw [hδ]; simp
  have h1 : pr F ι δ = 1 := (h₁.above_iff h δ 1).1 (e ▸ hp)
  have h' := h₁.carries (ξ' := ξ') (carries_push δ w₁) (by rw [h1, spec_one, Category.id_comp])
  refine ⟨_, h', e.trans (iso_ext fun Y y => ?_)⟩
  change h.path.hom.app Y ((galAut _ G.η δ).hom.app Y (h₁.path.inv.app Y y)) = h.path.hom.app Y (h'.path.inv.app Y y)
  have := h₁.pt_path_galAut h' (carries_push δ w₁) (h₁.path.inv.app Y y)
  rw [h1, spec_one, Category.id_comp, hom_inv] at this
  conv_rhs => rw [← pt_ext this, inv_hom]

theorem Lies.carries_iff {x : RatPoint X} (h : Lies G hF ι w x.geometricPoint₂) (g : FundamentalGroupOutside K F S) : Carries g w w ↔
    ∀ Y y, h.path.hom.app Y ((galAut _ G.η g).hom.app Y y) = x.act (pr F ι g) (h.path.hom.app Y y) := by
  refine ⟨fun hg Y y => pt_ext (h.pt_path_galAut h hg y), fun H => ?_⟩
  have h' := h.carries (carries_push g w) (spec_geom x _)
  have : w = push g w := h.eq_of_path_eq h' (iso_ext fun Y y => by
    rw [← hom_inv (galAut _ G.η g) y, H]
    exact pt_ext (h.pt_path_galAut h' (carries_push g w) _).symm)
  exact fun a => by rw [← carries_push g w a, ← this]

theorem isOf_iff (h : Lies G hF ι w ξ) (s : Section ξ) (t : Gal K → FundamentalGroupOutside K F S)
    (ht : ∀ σ, s.toHom σ = h.path.symm ≪≫ galAut _ G.η (t σ) ≪≫ h.path) (x : RatPoint X) :
    s.IsSectionOfPoint x ↔ ∃ w', Lies G hF ι w' x.geometricPoint₂ ∧ ∀ σ, Carries (t σ) w' w' := by
  have hpr (σ : Gal K) : pr F ι (t σ) = σ := (h.above_iff h _ _).1 (ht σ ▸ s.above σ)
  have key {w'} (h' : Lies G hF ι w' x.geometricPoint₂) (σ : Gal K) : Carries (t σ) w' w' ↔ ∀ Y y, (s.toHom σ).hom.app Y
      ((h'.path.symm ≪≫ h.path).hom.app Y y) = (h'.path.symm ≪≫ h.path).hom.app Y (x.act σ y) := by
    rw [h'.carries_iff, hpr, ht]
    change _ ↔ ∀ Y y, h.path.hom.app Y ((galAut _ G.η (t σ)).hom.app Y (h.path.inv.app Y (h.path.hom.app Y
      (h'.path.inv.app Y y)))) = h.path.hom.app Y (h'.path.inv.app Y (x.act σ y))
    refine ⟨fun H Y y => ?_, fun H Y y => ?_⟩
    · have := H Y (h'.path.inv.app Y y)
      rw [hom_inv] at this
      rw [inv_hom, ← this, inv_hom]
    · have := congrArg (h.path.inv.app Y) (H Y (h'.path.hom.app Y y))
      rw [inv_hom, inv_hom, inv_hom, inv_hom] at this
      rw [this, hom_inv]
  constructor
  · rintro ⟨p, hp, H⟩
    obtain ⟨w', h', rfl⟩ := h.exists_path p hp
    exact ⟨w', h', fun σ => (key h' σ).2 (H σ)⟩
  · rintro ⟨w', h', H⟩
    exact ⟨_, h'.above_one h, fun σ => (key h' σ).1 (H σ)⟩
end separated

variable [IsProper X.hom]

omit [CharZero K] in
theorem Generic.cusps_empty (G : Generic X F) : G.Cusps ∅ := fun v hv =>
  ⟨fun _ => (existsUnique_centre G.overK v hv.mem).exists, fun _ h => h⟩

theorem existsUnique_isOf (G : Generic X F) (hF : IsCurve K F) (H : Fixes K F) (s : Section ξ) : ∃! x, s.IsSectionOfPoint x := by
  obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
  obtain ⟨w, h⟩ := exists_lies G hF ι G.cusps_empty ξ
  obtain ⟨e, he⟩ := G.exists_equiv hF h.cusps h.path
  let t : Gal K →ₜ* FundamentalGroupOutside K F ∅ := (e.symm : EtaleFundamentalGroup ξ →ₜ* FundamentalGroupOutside K F ∅).comp s.toHom
  have ht (σ : Gal K) : s.toHom σ = h.path.symm ≪≫ galAut _ G.η (t σ) ≪≫ h.path :=
    (e.apply_symm_apply _).symm.trans (he _)
  have hpr (σ : Gal K) : pr F ι (t σ) = σ := (h.above_iff h _ _).1 (ht σ ▸ s.above σ)
  obtain ⟨v, ⟨hv, hv'⟩, hu⟩ := H ι t fun σ => (constantProjection_eq_iff ι _ _).1 (hpr σ)
  obtain ⟨c, hc⟩ := (existsUnique_centre (G.ext_over _) v hv.mem).exists
  obtain ⟨ξ', hx⟩ := exists_geomPoint G hF ι h.cusps hv hc
  obtain ⟨x, rfl⟩ := hx.exists_ratPoint fun σ => ⟨t σ, hpr σ, hv' σ⟩
  refine ⟨x, (isOf_iff h s t ht x).2 ⟨v, hx, hv'⟩, fun x' hx' => ?_⟩
  obtain ⟨v', h', h''⟩ := (isOf_iff h s t ht x').1 hx'
  obtain rfl := hu v' ⟨h'.place, h''⟩
  exact geom_injective (h'.unique hx)

theorem conclusion (G : Generic X F) (hF : IsCurve K F) (H : Fixes K F) : Conclusion X where
  basePoint :=
    haveI : Nonempty X.left := ⟨G.η (IsLocalRing.closedPoint F)⟩
    nonempty_geomPoint
  projection ξ := by
    obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
    obtain ⟨w, h⟩ := exists_lies G hF ι G.cusps_empty ξ
    obtain ⟨e, he⟩ := G.exists_equiv hF h.cusps h.path
    refine ⟨(pr F ι).comp (e.symm : EtaleFundamentalGroup ξ →ₜ* FundamentalGroupOutside K F ∅), (constantProjection_surjective hF ι).comp e.symm.surjective, fun γ σ => ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective γ
    change pr F ι (e.symm (e g)) = σ ↔ _
    rw [e.symm_apply_apply, he, h.above_iff h]
  equivalence := equivalence_conj
  bijection ξ := by
    obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
    obtain ⟨w, h⟩ := exists_lies G hF ι G.cusps_empty ξ
    have (x : RatPoint X) : ∃ s : Section ξ, s.IsSectionOfPoint x :=
      let ⟨_, h'⟩ := exists_lies G hF ι G.cusps_empty x.geometricPoint₂
      exists_isOf x _ (h'.above_one h)
    choose f hf using this
    have key (x : RatPoint X) (s : Section ξ) : Quot.mk Section.IsGeometricallyConjugate (f x) = Quot.mk _ s ↔ s.IsSectionOfPoint x := by
      rw [Quot.eq, (equivalence_conj ξ).eqvGen_iff]
      exact ⟨isOf_conj (hf x), conj_of_isOf (hf x)⟩
    refine ⟨Equiv.ofBijective (fun x => Quot.mk _ (f x)) ⟨fun x x' e => ?_, ?_⟩, key⟩
    · exact (existsUnique_isOf G hF H (f x')).unique ((key _ _).1 e) (hf x')
    · rintro ⟨s⟩
      obtain ⟨x, hx⟩ := (existsUnique_isOf G hF H s).exists
      exact ⟨x, (key x s).2 hx⟩

theorem sectionConjecture_of_fieldForm (H : FieldForm) : SectionConjecture := fun K _ _ X _ _ _ hg => by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  obtain ⟨F, _, _, ⟨G⟩⟩ := exists_generic (X := X)
  exact conclusion G G.isCurve (H K F G.isCurve (hg.trans G.genus_le))

end SectionsAndComplements.SchemesToFields
