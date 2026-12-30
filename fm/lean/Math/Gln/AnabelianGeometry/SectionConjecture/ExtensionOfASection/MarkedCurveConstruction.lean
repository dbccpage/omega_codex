import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.MarkedCurve

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

variable {K F F₀ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
  {k F' : Type} [Field k] [Algebra K k] [Field F'] [Algebra k F'] [Algebra (AlgebraicClosure K) (AlgebraicClosure k)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k)]

theorem tr_range {A Λ T : Type} [Field A] [Field Λ] [Field T] [Algebra Λ T] (h : A →+* T) (g : A →+* Λ)
    (hg : ∀ a, h a = algebraMap Λ T (g a)) {y : T} (hy : Transcendental Λ y) : Transcendental h.fieldRange y := fun ha =>
  hy (ha.ringHom_of_comp_eq (g.comp h.rangeRestrictFieldEquiv.symm.toRingHom) (RingHom.id T) (RingHom.injective _) (by
    ext a
    obtain ⟨a, rfl⟩ := h.rangeRestrictFieldEquiv.surjective a
    simp [← hg]
    rfl))

theorem exists_fixed (hC : ConstExt) (hF : IsCurve K F) (h₀ : IsConstExt K F (AlgebraicClosure K) F₀ (algebraMap F F₀))
    (i : F →+* F') (hi : IsConstExt K F k F' i) (z₀ : Red F₀ (AlgebraicClosure k)) (hz : ∀ a : (AlgebraicClosure K), z₀.Sends (algebraMap _ _ a) (algebraMap _ _ a))
    (heq : ∀ σ : Gal k, ∃ τ : F₀ ≃ₐ[F] F₀, ∀ y y', z₀.Sends y y' ↔ z₀.Sends (τ y) (σ y'))
    {F₂ : Type} [Field F₂] [Algebra (AlgebraicClosure k) F₂] [Algebra F' F₂] [Algebra k F₂] [IsScalarTower k F' F₂] [IsScalarTower k (AlgebraicClosure k) F₂]
    (h₂ : IsConstExt k F' (AlgebraicClosure k) F₂ (algebraMap F' F₂)) :
    ∃ (i₂ : F₀ →+* F₂) (xb : Place (AlgebraicClosure k) F₂), IsConstExt (AlgebraicClosure K) F₀ (AlgebraicClosure k) F₂ i₂ ∧ (∀ a, i₂ (algebraMap F F₀ a) = algebraMap F' F₂ (i a)) ∧
      (∀ a b, z₀.Sends a b → i₂ a - algebraMap (AlgebraicClosure k) F₂ b ∈ xb.1.nonunits) ∧ ∀ g : F₂ ≃ₐ[F'] F₂, Carries g xb.1 xb.1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hF' := (hC.curve K F k F' i hF hi).1
  have hF₀ := (hC.curve K F (AlgebraicClosure K) F₀ _ hF h₀).1
  obtain ⟨t, ht⟩ := hi.free
  have ht₂ := ((hC.curve k F' (AlgebraicClosure k) F₂ _ hF' h₂).2.2 _ ht).1
  obtain ⟨i₂, ⟨e1, e2⟩, -⟩ := (hC.disjoint K F (AlgebraicClosure K) F₀ _ (trdeg_eq_one hF) hF.const h₀).2.1 F₂ ((algebraMap F' F₂).comp i)
    ((algebraMap (AlgebraicClosure k) F₂).comp (algebraMap (AlgebraicClosure K) (AlgebraicClosure k))) (fun a => by
      simp only [RingHom.comp_apply]
      rw [hi.comm, h₂.comm, ← IsScalarTower.algebraMap_apply K (AlgebraicClosure K) (AlgebraicClosure k), ← IsScalarTower.algebraMap_apply K k (AlgebraicClosure k)])
    ⟨t, tr_range _ (algebraMap (AlgebraicClosure K) (AlgebraicClosure k)) (fun _ => rfl) ht₂⟩
  have e1 (a) : i₂ (algebraMap F F₀ a) = algebraMap F' F₂ (i a) := congr($e1 a)
  have e2 (a) : i₂ (algebraMap (AlgebraicClosure K) F₀ a) = algebraMap (AlgebraicClosure k) F₂ (algebraMap (AlgebraicClosure K) (AlgebraicClosure k) a) := congr($e2 a)
  have ce : IsConstExt (AlgebraicClosure K) F₀ (AlgebraicClosure k) F₂ i₂ := ⟨e2, ⟨_, e1 t ▸ ht₂⟩, by
    rw [eq_top_iff, ← h₂.top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ IntermediateField.adjoin k (Set.range i) := hi.top ▸ IntermediateField.mem_top
    change algebraMap F' F₂ y ∈ IntermediateField.adjoin (AlgebraicClosure k) (Set.range i₂)
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact IntermediateField.subset_adjoin _ _ ⟨_, e1 a⟩
    | algebraMap a => rw [h₂.comm]; exact IntermediateField.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb⟩
  obtain ⟨xb, ⟨x1, x2⟩, xu⟩ := (hC.disjoint (AlgebraicClosure K) F₀ (AlgebraicClosure k) F₂ _ (trdeg_eq_one hF₀) hF₀.const ce).2.2 z₀ (.inl inferInstance) hz
  refine ⟨i₂, xb, ce, e1, x2, fun g => ?_⟩
  let σ := pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) F₂) g
  have hσ (a) : g (algebraMap (AlgebraicClosure k) F₂ a) = algebraMap (AlgebraicClosure k) F₂ (σ a) := (ι_pr (IsScalarTower.toAlgHom k (AlgebraicClosure k) F₂) g a).symm
  obtain ⟨τ, hτ⟩ := heq σ
  obtain ⟨ρ, hρ⟩ := exists_restr (F := K) (algebraMap (AlgebraicClosure K) F₀) ((τ : F₀ →+* F₀).comp (algebraMap (AlgebraicClosure K) F₀)) fun a => by
    rw [RingHom.comp_apply, ← h₀.comm]
    exact (τ.commutes _).symm
  have hρ (a) : τ (algebraMap (AlgebraicClosure K) F₀ a) = algebraMap (AlgebraicClosure K) F₀ (ρ a) := (hρ a).symm
  have hg := hom_ext h₀ ((g : F₂ →+* F₂).comp i₂) (i₂.comp (τ : F₀ →+* F₀)) (fun a => by simp [e1]) fun a => by
    change g (i₂ _) = i₂ (τ _)
    have := (hτ _ _).1 (hz a)
    rw [hρ] at this
    rw [hρ, e2, e2, hσ, sends_unique this (hz _)]
  have hg (y) : g (i₂ y) = i₂ (τ y) := congr($hg y)
  have hw : IsPlace (AlgebraicClosure k) (xb.1.comap (g : F₂ →+* F₂)) := ⟨fun e => xb.2.ne (eq_top_iff.2 fun y _ => by
      obtain ⟨y, rfl⟩ := g.surjective y
      exact (e.ge (ValuationSubring.mem_top y) :)), fun a => by
    change g _ ∈ xb.1
    rw [hσ]; exact xb.2.mem _⟩
  have := xu ⟨_, hw⟩ ⟨SetLike.ext fun y => ?_, fun a b h => ?_⟩
  · exact fun y => SetLike.ext_iff.1 (congrArg Subtype.val this) y
  · change g (i₂ y) ∈ xb.1 ↔ _
    rw [hg]
    refine (SetLike.ext_iff.1 x1 _).trans ⟨fun h => ?_, fun h => ((hτ _ _).1 ⟨h, rfl⟩).1⟩
    obtain ⟨b, hb⟩ := σ.surjective (z₀.r ⟨_, h⟩)
    exact ((hτ _ _).2 ⟨h, hb.symm⟩).1
  · rw [comap_nonunits]
    change g _ ∈ _
    rw [map_sub, hg, hσ]
    exact x2 _ _ ((hτ _ _).1 h)

theorem exists_mk (hU : U) (hC : ConstExt) (hF : IsCurve K F) (h₀ : IsConstExt K F (AlgebraicClosure K) F₀ (algebraMap F F₀))
    (i : F →+* F') (hi : IsConstExt K F k F' i) (z₀ : Red F₀ (AlgebraicClosure k)) (hz : ∀ a : (AlgebraicClosure K), z₀.Sends (algebraMap _ _ a) (algebraMap _ _ a))
    (heq : ∀ σ : Gal k, ∃ τ : F₀ ≃ₐ[F] F₀, ∀ y y', z₀.Sends y y' ↔ z₀.Sends (τ y) (σ y')) :
    ∃ (x : ValuationSubring F') (F₂ : Type) (_ : Field F₂) (_ : Algebra (AlgebraicClosure k) F₂) (_ : Algebra F' F₂) (_ : Algebra F₂ (unr k F' {x}))
      (_ : Algebra (AlgebraicClosure k) (unr k F' {x})) (_ : IsScalarTower F' F₂ (unr k F' {x})) (_ : IsScalarTower (AlgebraicClosure k) F₂ (unr k F' {x}))
      (_ : IsScalarTower k (AlgebraicClosure k) (unr k F' {x})) (i₂ : F₀ →+* F₂) (xb : Place (AlgebraicClosure k) F₂), MarkedCurve₂ K i z₀ x (unr k F' {x}) i₂ xb := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hF' := (hC.curve K F k F' i hF hi).1
  obtain ⟨F₂, _, _, j, h₂⟩ := hC.ex k F' (AlgebraicClosure k) hF'
  let : Algebra F' F₂ := j.toAlgebra
  let : Algebra k F₂ := (j.comp (algebraMap k F')).toAlgebra
  have : IsScalarTower k F' F₂ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure k) F₂ := .of_algebraMap_eq h₂.comm
  have h₂ : IsConstExt k F' (AlgebraicClosure k) F₂ (algebraMap F' F₂) := h₂
  have : Normal F' F₂ := normal_of_constExt h₂
  obtain ⟨i₂, xb, ce, e1, x2, fix⟩ := exists_fixed hC hF h₀ i hi z₀ hz heq h₂
  have hw : IsPlace k xb.1 := ⟨xb.2.ne, fun a => by rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure k)]; exact xb.2.mem _⟩
  generalize hx : xb.1.comap (algebraMap F' F₂) = x
  have above (v : ValuationSubring F₂) : v.comap (algebraMap F' F₂) = x ↔ v = xb.1 := ⟨fun h => by
    obtain ⟨g, hg⟩ := exists_carries (hx.trans h.symm)
    exact hg.eq (fix g), fun h => h ▸ hx⟩
  obtain ⟨ι⟩ := nonempty_ι (k := k) (F := F') {x}
  let : Algebra (AlgebraicClosure k) (unr k F' {x}) := (ι : (AlgebraicClosure k) →+* _).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (unr k F' {x}) := .of_algebraMap_eq fun a => (ι.commutes a).symm
  obtain ⟨t, ht, -⟩ := hF'.finite
  obtain ⟨u, ⟨u1, u2⟩, -⟩ := (hC.disjoint k F' (AlgebraicClosure k) F₂ _ (trdeg_eq_one hF') hF'.const h₂).2.1 (unr k F' {x}) (algebraMap _ _)
    (algebraMap _ _) (fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    ⟨t, tr_range _ (RingHom.id (AlgebraicClosure k)) (fun _ => rfl)
      (((transcendental_algebraMap_iff (algebraMap F' (unr k F' {x})).injective).2 ht).extendScalars (AlgebraicClosure k))⟩
  let : Algebra F₂ (unr k F' {x}) := u.toAlgebra
  have : IsScalarTower F' F₂ (unr k F' {x}) := .of_algebraMap_eq' u1.symm
  have : IsScalarTower (AlgebraicClosure k) F₂ (unr k F' {x}) := .of_algebraMap_eq' u2.symm
  refine ⟨x, F₂, _, _, _, _, _, ‹_›, ‹_›, ‹_›, i₂, xb, hF', hx ▸ (isPlace_comap_iff _).2 hw, fun a ha => ?_, ⟨.refl⟩, h₂, ce, e1, above, ?_, x2⟩
  · subst hx
    obtain ⟨b, hb⟩ := red_mem_range hF' (IsScalarTower.toAlgHom k (AlgebraicClosure k) F₂) hw (fun σ => by
      obtain ⟨g, hg⟩ := constantProjection_surjective hF' (IsScalarTower.toAlgHom k (AlgebraicClosure k) F₂) σ
      exact ⟨g, hg, fix g⟩) a ha
    refine ⟨b, ?_⟩
    rw [comap_nonunits, map_sub, h₂.comm]
    exact (red_eq_iff hF' _ hw _ _).1 hb.symm
  · have := hU.tower k F' (AlgebraicClosure k) F₂ (unr k F' {x}) {x} ⟨.refl⟩
    rwa [show {v : ValuationSubring F₂ | v.comap (algebraMap F' F₂) ∈ ({x} : Set _)} = {xb.1} from Set.ext above] at this

end SectionsAndComplements.FunctionField₂.SectionExtension₂
