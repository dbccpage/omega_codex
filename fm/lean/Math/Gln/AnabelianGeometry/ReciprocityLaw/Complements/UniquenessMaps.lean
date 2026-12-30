import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Uniqueness
open Layers.Places
open scoped TensorProduct

theorem exists_restriction {F F' Ω Ω' : Type} [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω'] [Normal F' Ω'] (f : F' → F) (θ : Ω' →+* Ω)
    (h : ∀ z, θ (algebraMap F' Ω' z) = algebraMap F Ω (f z)) (s : Ω ≃ₐ[F] Ω) :
    ∃ t : Ω' ≃ₐ[F'] Ω', ∀ x, θ (t x) = s (θ x) := by
  let := θ.toAlgebra
  let := (θ.comp (algebraMap F' Ω')).toAlgebra
  have : IsScalarTower F' Ω' Ω := .of_algebraMap_eq' rfl
  let s' : Ω ≃ₐ[F'] Ω := .ofRingEquiv (f := s.toRingEquiv) fun z =>
    (congrArg s (h z)).trans ((s.commutes _).trans (h z).symm)
  exact ⟨s'.restrictNormal Ω', s'.restrictNormal_commutes Ω'⟩

variable {K : Type} [Field K] {X : Extension K} (M M' : X.Model K)

theorem map_inertia_eq_one {V : ValuationSubring M.C.Ω} (hK : ∀ c, algebraMap K _ c ∈ V)
    (hV : V ≠ ⊤ → V.comap (algebraMap M.C.F M.C.Ω) ∉ M.C.cusps) {s} (hs : s ∈ M.C.inertia V) :
    M.f s = 1 := by
  by_cases h : V = ⊤
  · have hall (x) : x ∈ V := h ▸ ValuationSubring.mem_top x
    obtain rfl : s = 1 := AlgEquiv.ext fun x => sub_eq_zero.1 <|
      ((valuation_lt_one_iff V _).1 (hs x (hall x))).resolve_right fun h => h (hall _)
    exact map_one _
  · exact (M.ker.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨V, ⟨h, fun _ => mem_of_isAlgebraic hK⟩, hV h, hs⟩))).1

theorem exists_generators : ∃ A : Finset M.C.Ω, M.C.F = IntermediateField.adjoin K A ∧
    ∀ V : ValuationSubring M.C.Ω, (∀ c, algebraMap K _ c ∈ V) → (A : Set M.C.Ω) ⊆ V →
      ∀ s ∈ M.C.inertia V, M.f s = 1 := by
  classical
  obtain ⟨A, hA⟩ := M.C.fg
  have h (v : ValuationSubring M.C.F) : ∃ y, y ∈ v → ∀ z, z ∈ v := by
    by_cases h : ∀ z, z ∈ v
    · exact ⟨0, fun _ => h⟩
    · exact (not_forall.1 h).imp fun _ hy h => (hy h).elim
  choose y hy using h
  refine ⟨A ∪ M.C.finite.toFinset.image fun v => (y v).1, le_antisymm
    (hA.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ => Finset.mem_union_left _))
    (IntermediateField.adjoin_le_iff.2 fun x hx => ?_),
    fun V hK hV s => map_inertia_eq_one M hK fun htop hv => htop ?_⟩
  · obtain hx | hx := Finset.mem_union.1 hx
    · exact hA.le (IntermediateField.subset_adjoin _ _ hx)
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact (y v).2
  · have hF : ∀ z, algebraMap M.C.F M.C.Ω z ∈ V := hy (V.comap (algebraMap M.C.F M.C.Ω)) <| hV <|
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, M.C.finite.mem_toFinset.2 hv, rfl⟩)
    exact top_le_iff.1 fun x _ => mem_of_isAlgebraic hF (Algebra.IsAlgebraic.isAlgebraic x)

theorem exists_constants :
    ∃ e : AlgebraicClosure K ≃ₐ[K] algebraicClosure K M.C.Ω, ∀ y, (e y : M.C.Ω) = M.θ y := by
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  have h : θ.fieldRange = algebraicClosure K M.C.Ω := le_antisymm
    (fun _ ⟨y, hy⟩ => hy ▸ mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ))
    fun _ hx => (mem_algebraicClosure_iff'.1 hx).mem_range_algHom_of_minpoly_splits
      (IsAlgClosed.splits _) θ
  exact ⟨θ.equivFieldRange.trans (IntermediateField.equivOfEq h), fun _ => rfl⟩

theorem ker_eq_kernel : M.f.ker = M.C.kernel := by
  refine .trans (left_eq_inf.2 fun s hs => (M.C.mem_geometric s).2 fun x hx => ?_) M.ker
  obtain ⟨e, he⟩ := exists_constants M
  obtain ⟨y, hy⟩ := e.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
  obtain rfl : M.θ y = x := by rw [← he, hy]
  simp [← M.proj_apply, MonoidHom.mem_ker.1 hs]

theorem surjective [CharZero K] : Function.Surjective M.f := fun e => by
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X.proj e)
  have : X.proj (M.f s) = X.proj e :=
    AlgEquiv.ext fun y => M.θ.injective ((M.proj_apply s y).trans (hs y).symm)
  obtain ⟨t, -, ht⟩ := M.map.ge (show (M.f s)⁻¹ * e ∈ X.Δ by simp [this])
  exact ⟨s * t, by simp [ht]⟩

variable (K) in
theorem exists_embedding_padic [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ_[p] F), (⊤ : IntermediateField ℚ_[p] F).FG ∧
      Nonempty (K →+* F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ℚ_[p] ⊗[ℚ] K)
  let := Ideal.Quotient.field m
  exact ⟨_ ⧸ m, this, inferInstance, IntermediateField.fg_of_noetherian _,
    ⟨(Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom⟩⟩

theorem exists_equiv_constants : ∃ e : algebraicClosure K M'.C.Ω ≃ₐ[K] algebraicClosure K M.C.Ω,
    (∀ θ : M'.C.Ω →ₐ[K] M.C.Ω,
      (∀ x : algebraicClosure K M'.C.Ω, θ x = e x) ↔ ∀ y, θ (M'.θ y) = M.θ y) ∧
    ∀ s t, M.f s = M'.f t → ∀ x y : algebraicClosure K M'.C.Ω, (y : M'.C.Ω) = t x →
      (e y : M.C.Ω) = s (e x) := by
  obtain ⟨e, he⟩ := exists_constants M
  obtain ⟨e', he'⟩ := exists_constants M'
  refine ⟨e'.symm.trans e, fun θ => ?_, fun s t h => e'.surjective.forall₂.2 fun x y hxy => ?_⟩
  · simp only [e'.surjective.forall, AlgEquiv.trans_apply, e'.symm_apply_apply, he, he']
  · rw [he', he', ← M'.proj_apply, ← h, M'.θ.injective.eq_iff] at hxy
    simp only [AlgEquiv.trans_apply, e'.symm_apply_apply, he, hxy, M.proj_apply]

def InducesIdentity (f : M'.C.F →ₐ[K] M.C.F) : Prop :=
  ∃ θ : M'.C.Ω →ₐ[K] M.C.Ω, (∀ y, θ (M'.θ y) = M.θ y) ∧ (∀ z : M'.C.F, θ z = f z) ∧
    ∀ s t, (∀ x, θ (t x) = s (θ x)) → M'.f t = M.f s

theorem inducesIdentity_id : InducesIdentity M M (.id _ _) :=
  ⟨.id _ _, fun _ => rfl, fun _ => rfl, fun _ _ h => congrArg _ (AlgEquiv.ext h)⟩

variable {M M'} {f : M'.C.F →ₐ[K] M.C.F}

theorem InducesIdentity.comp {M'' : X.Model K} {g : M''.C.F →ₐ[K] M'.C.F}
    (hf : InducesIdentity M M' f) (hg : InducesIdentity M' M'' g) :
    InducesIdentity M M'' (f.comp g) := by
  obtain ⟨θ, hc, hf, hθ⟩ := hf
  obtain ⟨θ', hc', hg, hθ'⟩ := hg
  refine ⟨θ.comp θ', by simp [hc, hc'], fun z => (congrArg θ (hg z)).trans (hf _), fun s u h => ?_⟩
  obtain ⟨t, ht⟩ := exists_restriction f θ.toRingHom hf s
  exact (hθ' t u fun x => θ.injective ((h x).trans (ht _).symm)).trans (hθ s t ht)

theorem InducesIdentity.comap_mem_cusps (hf : InducesIdentity M M' f) (hX : X.IsHyperbolic)
    {v : ValuationSubring M.C.F} (hv : v ≠ ⊤) (hK : ∀ c, algebraMap K M.C.F c ∈ v)
    (h : v ∈ M.C.cusps) : v.comap f.toRingHom ∈ M'.C.cusps := by
  obtain ⟨θ, -, hf, hθ⟩ := hf
  obtain ⟨V, hV, rfl⟩ := M.C.exists_place_over v hv hK
  by_contra hn
  refine (hX.cuspGroup_spec (I := (M.C.inertiaGroup V).map M.f)
    (M.cuspGroups.superset ⟨V, hV, h, rfl⟩)).2.2 ((Subgroup.map_eq_bot_iff _).2 fun s hs => ?_)
  obtain ⟨t, ht⟩ := exists_restriction f θ.toRingHom hf s
  refine (hθ s t ht).symm.trans (map_inertia_eq_one M' (V := V.comap θ.toRingHom)
    (fun c => hV.2 _ ((isAlgebraic_algebraMap c).algHom θ)) (fun _ => ?_) fun x hx => ?_)
  · rwa [ValuationSubring.comap_comap, show θ.toRingHom.comp (algebraMap M'.C.F M'.C.Ω) =
      (algebraMap M.C.F M.C.Ω).comp f.toRingHom from RingHom.ext hf]
  · rw [valuation_comap_lt_one_iff, map_sub, ht]
    exact hs _ hx

theorem exists_matchesCusps (hX : X.IsHyperbolic)
    (H : ∀ M M' : X.Model K, ∃! f, InducesIdentity M M' f) (M M' : X.Model K) :
    ∃ e : M.C.F ≃ₐ[K] M'.C.F, MatchesCusps e := by
  obtain ⟨f, hf, -⟩ := H M' M
  obtain ⟨g, hg, -⟩ := H M M'
  have hfg := (H M' M').unique (hf.comp hg) (inducesIdentity_id M')
  refine ⟨.ofAlgHom f g hfg ((H M M).unique (hg.comp hf) (inducesIdentity_id M)),
    fun v hv hK => ⟨fun h => ?_, hf.comap_mem_cusps hX hv hK⟩⟩
  have e : (v.comap f.toRingHom).comap g.toRingHom = v :=
    congrArg (fun u : M'.C.F →ₐ[K] M'.C.F => v.comap u.toRingHom) hfg
  rw [← e]
  refine hg.comap_mem_cusps hX (fun htop => hv ?_) (fun c => by simpa using hK c) h
  rw [← e, htop]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Uniqueness
