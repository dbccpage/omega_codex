import Gln.AnabelianGeometry.ReciprocityLaw.Complements.UniquenessMaps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Places

variable {p : ℕ} {K : Type} [Field K] {X : Extension K} (M M' : ProModel p X K)

theorem exists_mul_ne [Fact p.Prime] {g : ℕ} {P : Type} [Group P] [TopologicalSpace P] (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) : ∃ x y : P, x * y ≠ y * x := by
  obtain ⟨-, a, b, -, h⟩ := hP
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨f, ⟨-, hf, -⟩, -⟩ := h (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p))
    (Fin.cons ⟨id, 1⟩ fun _ => ⟨1, .ofAdd 1⟩) 1
    (.of_card (n := p + 1) (by simp [RegularWreathProduct.card, pow_succ])) (by simp [surfaceWord])
  refine ⟨a 0, a 1, fun e => ?_⟩
  have h₀ : f (a 0) = ⟨id, 1⟩ := congrFun hf 0
  have h₁ : f (a 1) = ⟨1, .ofAdd 1⟩ := congrFun hf 1
  simpa [h₀, h₁] using congrArg (fun x => (f x).left (.ofAdd 1)) e

theorem map_inertia_eq_one {V : ValuationSubring M.C.Ω} (hK : ∀ c, algebraMap K _ c ∈ V) {s}
    (hs : s ∈ M.C.inertia V) : M.f s = 1 := by
  by_cases h : V = ⊤
  · have hall (x) : x ∈ V := h ▸ ValuationSubring.mem_top x
    obtain rfl : s = 1 := AlgEquiv.ext fun x => sub_eq_zero.1 <|
      ((valuation_lt_one_iff V _).1 (hs x (hall x))).resolve_right fun h => h (hall _)
    exact map_one _
  · have hs : s ∈ M.C.kernel := Subgroup.le_topologicalClosure _ <| Subgroup.subset_closure
      ⟨V, ⟨h, fun _ => mem_of_isAlgebraic hK⟩, fun e => M.cusps.subset e, hs⟩
    exact (M.eq_one_iff ⟨s, M.C.kernel_le_geometric hs⟩).2 fun _ h _ => h hs

theorem exists_constants :
    ∃ e : AlgebraicClosure K ≃ₐ[K] algebraicClosure K M.C.Ω, ∀ y, (e y : M.C.Ω) = M.θ y := by
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  have h : θ.fieldRange = algebraicClosure K M.C.Ω := le_antisymm
    (fun _ ⟨y, hy⟩ => hy ▸ mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ))
    fun _ hx => (mem_algebraicClosure_iff'.1 hx).mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ
  exact ⟨θ.equivFieldRange.trans (IntermediateField.equivOfEq h), fun _ => rfl⟩

theorem ker_le_geometric : M.f.ker ≤ M.C.geometric := fun s hs => (M.C.mem_geometric s).2 fun x hx => by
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

theorem exists_equiv_constants : ∃ e : algebraicClosure K M'.C.Ω ≃ₐ[K] algebraicClosure K M.C.Ω,
    (∀ θ : M'.C.Ω →ₐ[K] M.C.Ω, (∀ x : algebraicClosure K M'.C.Ω, θ x = e x) ↔ ∀ y, θ (M'.θ y) = M.θ y) ∧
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

variable {M M'} in
theorem InducesIdentity.comp {M'' : ProModel p X K} {f : M'.C.F →ₐ[K] M.C.F} {g : M''.C.F →ₐ[K] M'.C.F}
    (hf : InducesIdentity M M' f) (hg : InducesIdentity M' M'' g) : InducesIdentity M M'' (f.comp g) := by
  obtain ⟨θ, hc, hf, hθ⟩ := hf
  obtain ⟨θ', hc', hg, hθ'⟩ := hg
  refine ⟨θ.comp θ', by simp [hc, hc'], fun z => (congrArg θ (hg z)).trans (hf _), fun s u h => ?_⟩
  obtain ⟨t, ht⟩ := Complements.Uniqueness.exists_restriction f θ.toRingHom hf s
  exact (hθ' t u fun x => θ.injective ((h x).trans (ht _).symm)).trans (hθ s t ht)

theorem nonempty_algEquiv (H : ∀ M M' : ProModel p X K, ∃! f, InducesIdentity M M' f) :
    Nonempty (M.C.F ≃ₐ[K] M'.C.F) := by
  obtain ⟨f, hf, -⟩ := H M' M
  obtain ⟨g, hg, -⟩ := H M M'
  exact ⟨.ofAlgHom f g ((H M' M').unique (hf.comp hg) (inducesIdentity_id M'))
    ((H M M).unique (hg.comp hf) (inducesIdentity_id M))⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
