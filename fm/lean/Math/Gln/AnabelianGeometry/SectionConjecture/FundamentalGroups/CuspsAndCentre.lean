import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SurfaceGroups
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import Gln.AnabelianGeometry.SectionConjecture.Places.OrderFunction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SurfaceGroups₃
open scoped Classical Topology IntermediateField Cardinal
open Filter

section closed
variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L]

theorem mem_stab {w : ValuationSubring L} {σ : L ≃ₐ[F] L} : σ ∈ stab F w ↔ Carries σ w w := Iff.rfl

theorem conj_mem_stab {u : L ≃ₐ[F] L} {w w' : ValuationSubring L} (h : Carries u w w') (σ : L ≃ₐ[F] L) :
    u * σ * u⁻¹ ∈ stab F w' ↔ σ ∈ stab F w := by
  refine ⟨fun H x => ?_, fun H x => ?_⟩
  · rw [← h, ← h x, ← H (u x)]; simp
  · obtain ⟨x, rfl⟩ := u.surjective x
    rw [h x, ← H x, ← h]; simp

theorem Carries.comap_eq {u : L ≃ₐ[F] L} {w w' : ValuationSubring L} (h : Carries u w w') :
    w'.comap (algebraMap F L) = w.comap (algebraMap F L) := by
  ext x
  simpa using h (algebraMap F L x)

structure Geo (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (ValuationSubring F)) (L : Type) [Field L] [Algebra F L] : Prop where
  card : #k ≤ 𝔠
  curve : IsCurve k F
  fin : S.Finite
  place : ∀ v ∈ S, IsPlace k v
  unr : IsUnr k F S L

variable {S : Set (ValuationSubring F)}

theorem Geo.layer (rr : RiemannRochStatement) (hU : U) [CharZero k] (h : Geo k F S L) (k₁ F₁ : Type) [Field k₁] [IsAlgClosed k₁] [Field F₁] [Algebra k k₁]
    [Algebra k₁ F₁] [Algebra F F₁] [Algebra k F₁] [IsScalarTower k F F₁] [IsScalarTower k k₁ F₁] [Algebra.IsAlgebraic k k₁]
    [Algebra F₁ L] [IsScalarTower F F₁ L] [Algebra.IsAlgebraic F F₁] (h₁ : IsCurve k₁ F₁) :
    Geo k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S} L := by
  have hp : ∀ v : ValuationSubring F₁, v.comap (algebraMap F F₁) ∈ S → IsPlace k₁ v := fun v hv =>
    have := (isPlace_comap_iff v).1 (h.place _ hv)
    ⟨this.ne, fun a => this.mem_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a).algebraMap⟩
  refine ⟨(Algebra.IsAlgebraic.cardinalMk_le_max k k₁).trans (max_le h.card Cardinal.aleph0_le_continuum), h₁, ?_, hp,
    hU.tower k F k₁ F₁ L S h.unr⟩
  refine h.fin.preimage' fun v hv => ?_
  rcases Set.eq_empty_or_nonempty ((fun w : ValuationSubring F₁ => w.comap (algebraMap F F₁)) ⁻¹' {v}) with e | ⟨w₀, hw₀⟩
  · exact e ▸ Set.finite_empty
  obtain ⟨f, hf⟩ : ∃ f, f ∉ v := by
    by_contra! H
    exact (h.place v hv).ne (eq_top_iff.2 fun x _ => H x)
  have hw₀ : w₀.comap (algebraMap F F₁) = v := hw₀
  have ht : Transcendental k₁ (algebraMap F F₁ f) := fun H => hf (hw₀ ▸ (hp w₀ (hw₀ ▸ hv)).mem_of_isAlgebraic H)
  obtain ⟨-, D, hD, -⟩ := (rr k₁ F₁ h₁).poles _ ht
  refine (D.support.finite_toSet.image Subtype.val).subset fun w (hw : w.comap _ = v) => ⟨⟨w, hp w (hw ▸ hv)⟩, ?_, rfl⟩
  have : algebraMap F F₁ f ∉ w := fun H => hf (hw ▸ H)
  rw [mem_iff_ord ((rr k₁ F₁ h₁).isDiscreteValuationRingPlace ⟨w, hp w (hw ▸ hv)⟩)] at this
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hD]
  omega

variable [IsAlgClosed k] [CharZero k] [IsGalois F L]

theorem Geo.type (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (h : Geo k F S L) : ∃ (g r : ℕ) (a b : Fin g → (L ≃ₐ[F] L)) (c : Fin r → (L ≃ₐ[F] L))
    (s : Fin r → ValuationSubring F), genus k F = g ∧ IsType a b c ∧
    (∀ j, ∃ w : ValuationSubring L, w.comap (algebraMap F L) ∈ S ∧ c j ∈ stab F w) ∧
    ∀ w : ValuationSubring L, w.comap (algebraMap F L) ∈ S → ∃ j u, w.comap (algebraMap F L) = s j ∧
      stab F w = (Subgroup.zpowers (u * c j * u⁻¹)).topologicalClosure := by
  obtain ⟨g, hg, -⟩ := (rr k F h.curve).riemannRoch
  obtain ⟨r, s, hs, rfl⟩ : ∃ (r : ℕ) (s : Fin r → Place k F), Function.Injective s ∧ S = Set.range fun j => (s j).1 := by
    obtain ⟨r, s, hs, e⟩ := h.fin.fin_param
    exact ⟨r, fun j => ⟨s j, h.place _ (e ▸ Set.mem_range_self j)⟩, fun i j H => hs (congrArg Subtype.val H), e.symm⟩
  obtain ⟨a, b, c, ht, hc⟩ := re k F g r s h.card h.curve hg hs
  obtain ⟨e⟩ := h.unr
  have c1 : Continuous e.symm.autCongr := continuous_autCongr _
  have c2 : Continuous e.symm.autCongr.symm := continuous_autCongr e
  have key : ∀ j, ∃ w : ValuationSubring L, w.comap (algebraMap F L) = (s j).1 ∧
      stab F w = (Subgroup.zpowers (e.symm.autCongr (c j))).topologicalClosure := fun j => by
    obtain ⟨w, hw, hw'⟩ := hc j
    refine ⟨w.comap (e : L →+* _), ?_, Subgroup.ext fun σ => ?_⟩
    · rw [← show _ = (s j).1 from hw]
      ext x; simp
    · obtain ⟨σ, rfl⟩ := e.symm.autCongr.surjective σ
      rw [mem_closure_equiv _ c1 c2, hw']
      refine ⟨fun H x => ?_, fun H x => ?_⟩
      · simpa using H (e.symm x)
      · simpa using H (e x)
  refine ⟨g, r, _, _, _, fun j => (s j).1, hg, isType_congr ht _ c1 c2, fun j => ?_, fun w ⟨j, hj⟩ => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := key j
    exact ⟨w, ⟨j, hw.symm⟩, hw' ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
  · obtain ⟨w', hw, hw'⟩ := key j
    obtain ⟨u, hu⟩ := exists_carries (hw.trans hj)
    refine ⟨j, u, hj.symm, Subgroup.ext fun σ => ?_⟩
    obtain ⟨σ, rfl⟩ := (MulAut.conj u).surjective σ
    refine (conj_mem_stab hu σ).trans (hw' ▸ (mem_closure_equiv (MulAut.conj u) ?_ ?_).symm)
    · exact show Continuous fun x => u * x * u⁻¹ by fun_prop
    · exact show Continuous fun x => u⁻¹ * x * u by fun_prop

theorem Geo.three (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (h : Geo k F S L) {w₁ w₂ w₃ : ValuationSubring L} (h₁ : w₁.comap (algebraMap F L) ∈ S)
    (h₂ : w₂.comap (algebraMap F L) ∈ S) (h₃ : w₃.comap (algebraMap F L) ∈ S)
    (h12 : w₁.comap (algebraMap F L) ≠ w₂.comap (algebraMap F L)) (h13 : w₁.comap (algebraMap F L) ≠ w₃.comap (algebraMap F L))
    (h23 : w₂.comap (algebraMap F L) ≠ w₃.comap (algebraMap F L)) :
    (∀ δ ∈ stab F w₁, δ ∈ stab F w₂ → δ = 1) ∧ ∃ δ ∈ stab F w₁, δ ≠ 1 := by
  obtain ⟨g, r, a, b, c, s, -, ht, -, hc⟩ := h.type re rr
  obtain ⟨j₁, u₁, e₁, f₁⟩ := hc _ h₁
  obtain ⟨j₂, u₂, e₂, f₂⟩ := hc _ h₂
  obtain ⟨j₃, u₃, e₃, -⟩ := hc _ h₃
  have H := fun (n : ℕ) [NeZero n] => exists_char ht (Multiplicative.ofAdd (1 : ZMod n)) (j₁ := j₁) (j₂ := j₂) (j₃ := j₃)
    (fun e => h12 (by rw [e₁, e₂, e])) (fun e => h13 (by rw [e₁, e₃, e])) (fun e => h23 (by rw [e₂, e₃, e]))
  rw [f₁, f₂]
  refine ⟨fun δ d₁ d₂ => eq_one d₁ fun n _ => ?_, _, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), fun e => ?_⟩
  · obtain ⟨χ, h0, h1, h2⟩ := H n
    exact ⟨χ, h0, by simp [h1], kill h0 (by simp [h2]) d₂⟩
  · obtain ⟨χ, -, h1, -⟩ := H 2
    rw [conj_eq_one_iff.1 e, map_one] at h1
    exact absurd h1 (by decide)

omit [IsAlgClosed k] [CharZero k] in
theorem exists_sep (H : Subgroup (L ≃ₐ[F] L)) (hH : IsClosed (H : Set (L ≃ₐ[F] L))) {w w' : ValuationSubring L} (hw : H ≤ stab F w)
    (hne : w ≠ w') : ∃ x ∈ IntermediateField.fixedField H, ¬(x ∈ w ↔ x ∈ w') := by
  by_contra! hx
  obtain ⟨u, hu⟩ := exists_carries (F := IntermediateField.fixedField H) (w := w) (w' := w') (SetLike.ext fun x : IntermediateField.fixedField H => hx x.1 x.2)
  have : u.restrictScalars F ∈ H := (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩).le u.commutes
  exact hne (Carries.eq (hw this) hu)

theorem Geo.three' (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (hU : U) (ba : Basics) (h : Geo k F S L) {w₁ w₂ w₃ : ValuationSubring L}
    (h₁ : w₁.comap (algebraMap F L) ∈ S) (h₂ : w₂.comap (algebraMap F L) ∈ S) (h₃ : w₃.comap (algebraMap F L) ∈ S)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) : (∀ δ ∈ stab F w₁, δ ∈ stab F w₂ → δ = 1) ∧ ∃ δ ∈ stab F w₁, δ ≠ 1 := by
  have hcl : IsClosed ((stab F w₁ ⊓ stab F w₂ : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) := by
    obtain ⟨g, r, a, b, c, s, -, -, -, hc⟩ := h.type re rr
    obtain ⟨j₁, u₁, -, f₁⟩ := hc _ h₁
    obtain ⟨j₂, u₂, -, f₂⟩ := hc _ h₂
    rw [f₁, f₂]
    exact (Subgroup.isClosed_topologicalClosure _).inter (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨x, hx, hx'⟩ := exists_sep _ hcl inf_le_left h12
  obtain ⟨y, hy, hy'⟩ := exists_sep _ hcl inf_le_left h13
  obtain ⟨z, hz, hz'⟩ := exists_sep _ hcl inf_le_right h23
  let F₁ := IntermediateField.adjoin F ({x, y, z} : Set L)
  have : FiniteDimensional F F₁ := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let : Algebra k F₁ := ((algebraMap F F₁).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F₁ := .of_algebraMap_eq fun _ => rfl
  have hle : F₁ ≤ IntermediateField.fixedField (stab F w₁ ⊓ stab F w₂) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ (rfl | rfl | rfl) <;> assumption)
  obtain ⟨H, δ, d, d'⟩ := (h.layer rr hU k F₁ (ba.index k F F₁ h.curve).1).three re rr (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) h₁ h₂ h₃
    (fun e => hx' (SetLike.ext_iff.1 e ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩))
    (fun e => hy' (SetLike.ext_iff.1 e ⟨y, IntermediateField.subset_adjoin _ _ (by simp)⟩))
    (fun e => hz' (SetLike.ext_iff.1 e ⟨z, IntermediateField.subset_adjoin _ _ (by simp)⟩))
  refine ⟨fun δ d₁ d₂ => AlgEquiv.ext fun t => ?_, δ.restrictScalars F, d, fun e => d' (AlgEquiv.ext fun t => (DFunLike.congr_fun e t :))⟩
  exact DFunLike.congr_fun (H (F₁.fixingSubgroupEquiv ⟨δ, (IntermediateField.le_iff_le _ _).1 hle ⟨d₁, d₂⟩⟩) d₁ d₂) t

theorem Geo.third (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (h : Geo k F S L) (hg : 1 ≤ genus k F) {w : ValuationSubring L}
    (hw : w.comap (algebraMap F L) ∈ S) (w' : ValuationSubring L) :
    ∃ w'' : ValuationSubring L, w''.comap (algebraMap F L) ∈ S ∧ w ≠ w'' ∧ w' ≠ w'' := by
  obtain ⟨g, r, a, b, c, s, e, ht, -, hc⟩ := h.type re rr
  obtain ⟨j, u, -, f⟩ := hc _ hw
  obtain ⟨χ, h0, h1, h2⟩ := exists_char' ht (Multiplicative.ofAdd (1 : ZMod 3))
  have hk : ∀ σ, Carries σ w w → χ σ = 1 := fun σ hσ => kill h0 (by simp [h2]) (f ▸ mem_stab.2 hσ)
  let α := a ⟨0, by rw [e] at hg; exact_mod_cast hg⟩
  have hα : χ α = .ofAdd 1 := h1 _
  have p := carries_push α w
  have q := carries_push α⁻¹ w
  by_contra! H
  have e₁ := H _ (Carries.comap_eq p ▸ hw) fun e => absurd (hα ▸ hk α (by rwa [← e] at p)) (by decide)
  have e₂ := H _ (Carries.comap_eq q ▸ hw) fun e => absurd (hα ▸ map_inv χ α ▸ hk α⁻¹ (by rwa [← e] at q)) (by decide)
  rw [← e₁] at p
  rw [← e₂] at q
  have := hk (α * α) fun x => by rw [← p x, ← q]; simp
  rw [map_mul, hα] at this
  exact absurd this (by decide)

theorem Geo.inj (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (hU : U) (ba : Basics) (h : Geo k F S L)
    (hg : 1 ≤ genus k F ∨ ∃ x y : L ≃ₐ[F] L, x * y ≠ y * x) {w w' : ValuationSubring L}
    (hw : w.comap (algebraMap F L) ∈ S) (hw' : w'.comap (algebraMap F L) ∈ S) (e : stab F w = stab F w') : w = w' := by
  by_contra hne
  obtain ⟨w'', h₃, h13, h23⟩ : ∃ w'' : ValuationSubring L, w''.comap (algebraMap F L) ∈ S ∧ w ≠ w'' ∧ w' ≠ w'' := by
    by_cases hg' : 1 ≤ genus k F
    · exact h.third re rr hg' hw w'
    obtain ⟨x, y, hxy⟩ := hg.resolve_left hg'
    by_contra! H
    obtain ⟨g, r, a, b, c, s, eg, ht, hc, hc'⟩ := h.type re rr
    obtain ⟨j, u, -, f⟩ := hc' _ hw
    obtain rfl : g = 0 := by
      by_contra h0
      exact hg' (by rw [eg]; exact_mod_cast Nat.pos_of_ne_zero h0)
    have top : stab F w = ⊤ := eq_top ht _ (f ▸ Subgroup.isClosed_topologicalClosure _) (·.elim0) (·.elim0) fun j => by
      obtain ⟨v, hv, hv'⟩ := hc j
      by_cases e' : w = v
      · exact e' ▸ hv'
      · rwa [e, H v hv e']
    rw [f] at top
    exact hxy (setLike_mul_comm (top ▸ Subgroup.mem_top x) (top ▸ Subgroup.mem_top y))
  obtain ⟨H, δ, d, d'⟩ := h.three' re rr hU ba hw hw' h₃ hne h13 h23
  exact d' (H δ d (e ▸ d))

theorem Geo.centre (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (hU : U) (ba : Basics) (h : Geo k F S L) (hg : 1 ≤ genus k F) (hS : S.Nonempty) :
    Subgroup.center (L ≃ₐ[F] L) = ⊥ := by
  refine eq_bot_iff.2 fun δ hδ => ?_
  have fix : ∀ w : ValuationSubring L, w.comap (algebraMap F L) ∈ S → δ ∈ stab F w := fun w hw => by
    have p := carries_push δ w
    have := h.inj re rr hU ba (.inl hg) hw (Carries.comap_eq p ▸ hw) (Subgroup.ext fun σ => by
      rw [← conj_mem_stab p, ← Subgroup.mem_center_iff.1 hδ σ, mul_inv_cancel_right])
    rwa [← this] at p
  obtain ⟨v, hv⟩ := hS
  obtain ⟨w, rfl⟩ := exists_comap_eq (E := L) v
  obtain ⟨w', hw', h12, -⟩ := h.third re rr hg hv w
  obtain ⟨w'', hw'', h13, h23⟩ := h.third re rr hg hv w'
  exact (h.three' re rr hU ba hv hw' hw'' h12 h13 h23).1 δ (fix _ hv) (fix _ hw')
end closed

theorem exists_geo (rr : RiemannRochStatement) (hU : U) (ce : ConstExt) {k F L : Type} [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L] [IsGalois F L] {S : Set (ValuationSubring F)} (h : Geo k F S L) (ι : AlgebraicClosure k →ₐ[k] L) :
    ∃ (F₁ : IntermediateField F L) (_ : Algebra (AlgebraicClosure k) F₁) (e : geo k F L ≃* (L ≃ₐ[F₁] L)),
      Geo (AlgebraicClosure k) F₁ {v | v.comap (algebraMap F F₁) ∈ S} L ∧ genus k F ≤ genus (AlgebraicClosure k) F₁ ∧
      Continuous e ∧ ∀ σ x, e σ x = σ.1 x := by
  let F₁ := IntermediateField.adjoin F (Set.range ι)
  let : Algebra (AlgebraicClosure k) F₁ :=
    ((ι : AlgebraicClosure k →+* L).codRestrict F₁ fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) F₁ := .of_algebraMap_eq fun a => Subtype.ext (ι.commutes a).symm
  have hc : IsConstExt k F (AlgebraicClosure k) F₁ (algebraMap F F₁) := by
    refine ⟨fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply], ?_, eq_top_iff.2 fun x _ => ?_⟩
    · obtain ⟨t, ht, -⟩ := h.curve.finite
      exact ⟨t, ((transcendental_algebraMap_iff (algebraMap F F₁).injective).2 ht).extendScalars _⟩
    · obtain ⟨x, hx⟩ := x
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact IntermediateField.algebraMap_mem _ a
      | algebraMap x => exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | inv x _ hx => exact inv_mem (hx trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  obtain ⟨h₁, h₂, -⟩ := ce.curve k F _ F₁ _ h.curve hc
  have hr : {x : L | IsAlgebraic k x} = Set.range ι := by
    let := (ι : AlgebraicClosure k →+* L).toAlgebra
    have : IsScalarTower k (AlgebraicClosure k) L := .of_algebraMap_eq fun a => (ι.commutes a).symm
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · exact minpoly.mem_range_of_degree_eq_one (AlgebraicClosure k) x (IsAlgClosed.degree_eq_one_of_irreducible _
        (minpoly.irreducible (IsAlgebraic.isIntegral hx).tower_top))
    · rintro ⟨a, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic a).algHom ι
  have hg : geo k F L = F₁.fixingSubgroup := by
    refine le_antisymm ((IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_le_iff.2 fun x hx σ => σ.2 ⟨x, hr ▸ hx⟩))
      fun σ hσ x => hσ ⟨x, IntermediateField.subset_adjoin _ _ (hr ▸ x.2)⟩
  let e := (MulEquiv.subgroupCongr hg).trans F₁.fixingSubgroupEquiv
  exact ⟨F₁, inferInstance, e, h.layer rr hU _ F₁ h₁, h₂, continuous_gal e.toMonoidHom fun x =>
    (continuous_subtype_val.tendsto (1 : geo k F L)).eventually (eventually_fix x), fun _ _ => rfl⟩

theorem nonabelian_centreFree_cusps_of_riemannExistence (re : RiemannExistenceStatement) (hQ : Q) (hU : U) (ce : ConstExt) (rr : RiemannRochStatement) (ba : Basics) : M where
  nonAb k F _ _ _ _ hk hF hg ℓ hℓ := by
    obtain ⟨F₁, _, e, h, hle, he, -⟩ := exists_geo rr hU ce (S := ∅) (L := unr k F ∅)
      ⟨hk, hF, Set.finite_empty, fun _ h => h.elim, ⟨.refl⟩⟩ (nonempty_ι _).some
    obtain ⟨g, r, a, b, c, s, eg, ht, -⟩ := h.type re rr
    obtain ⟨P, _, _, t, hP, h0, x, y, hxy⟩ := hQ.nonAb _ g r ℓ a b c ht (by exact_mod_cast eg ▸ hg.trans hle) hℓ
    exact ⟨P, _, ‹_›, t.comp e.toMonoidHom, hP, h0.comp_continuous he, e.symm x, e.symm y, by simpa using hxy⟩
  centre k F L _ _ _ _ _ _ _ η hk hF hg hL :=
    have := hU.galois k F L _ hL
    Geo.centre re rr hU ba ⟨hk, hF, Set.finite_singleton _, fun _ h => h ▸ η.2, hL⟩ hg (Set.singleton_nonempty _)
  cusp k F _ _ _ _ S c c' hk hF hS hS' hxy hc hc' hst := by
    obtain ⟨F₁, _, e, h, -, -, he⟩ := exists_geo rr hU ce (L := unr k F S) ⟨hk, hF, hS, hS', ⟨.refl⟩⟩ (nonempty_ι _).some
    obtain ⟨x, y, hxy⟩ := hxy
    refine h.inj re rr hU ba (.inr ⟨e x, e y, fun H => hxy (e.injective (by simpa using H))⟩) hc hc' (Subgroup.ext fun σ => ?_)
    obtain ⟨σ, rfl⟩ := e.surjective σ
    have := SetLike.ext_iff.1 hst σ.1
    simp only [Subgroup.mem_inf, σ.2, and_true] at this
    simpa only [mem_stab, Carries, he] using this

end SectionsAndComplements.FunctionField₂.SurfaceGroups₃
