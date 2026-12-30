import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density.Magnus
open Function Matrix
open Forms.Rigidity (IsProPGroup IsProPresentation)

theorem trace_eq_add {k U V W : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V] {i : U →ₗ[k] V}
    {q : V →ₗ[k] W} (hi : Injective i) (hq : Surjective q) (h : Exact i q) (f₁ : Module.End k U)
    (f : Module.End k V) (f₂ : Module.End k W) (h₁ : f ∘ₗ i = i ∘ₗ f₁) (h₂ : q ∘ₗ f = f₂ ∘ₗ q) :
    LinearMap.trace k V f = LinearMap.trace k U f₁ + LinearMap.trace k W f₂ := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective q hq
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  obtain ⟨e, ei, eq⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  have : f = (f ∘ₗ i) ∘ₗ (LinearMap.fst k U W ∘ₗ e.toLinearMap) +
      (f ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr k U W) ∘ₗ q := by
    ext
    simp [ei, eq, ← map_add]
  rw [this, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' q,
    ← LinearMap.comp_assoc _ f q, h₁, h₂]
  congr 2 <;> ext <;> simp [ei, eq]

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] {t : Character p P} {a b : Fin g → P}
  {α : MulAut P} {J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (PadicAlgCl p)}

variable (t a b) in
def foxVector : Fin g ⊕ Fin g → PadicAlgCl p :=
  Sum.elim (fun i => 1 - (t (b i)).val) fun i => (t (a i)).val - 1

@[simp] theorem foxVector_one : foxVector (1 : Character p P) a b = 0 := by
  ext (_ | _) <;> simp [foxVector]

theorem foxVector_dotProduct (v : Fin g ⊕ Fin g → PadicAlgCl p) :
    foxVector t a b ⬝ᵥ v = foxRelation t a b (v ∘ .inl, v ∘ .inr) := by
  simp [foxVector, dotProduct, foxRelation_apply, Finset.sum_add_distrib]

variable [TopologicalSpace P]

variable (t a b α J) in
def IsFoxJacobian : Prop := ∀ c ∈ crossedHoms t, J *ᵥ (c ∘ Sum.elim a b) = c ∘ α ∘ Sum.elim a b

variable [IsTopologicalGroup P]

theorem apply_eq_of_fixesClass {A : Type} [CommGroup A] (φ : P →* A) (hφ : IsClosed (φ.ker : Set P))
    {y : P} (hy : FixesClass α y) : φ (α y) = φ y := by
  simpa [mul_inv_eq_one] using
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker φ) hφ hy

variable [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProPGroup p P)
  (h : IsProPresentation p a b)
include hP h

theorem foxVector_dotProduct_eq_zero_iff (ht : IsOpen (t.ker : Set P))
    (v : Fin g ⊕ Fin g → PadicAlgCl p) :
    foxVector t a b ⬝ᵥ v = 0 ↔ ∃ c : crossedHoms t, c.1 ∘ Sum.elim a b = v := by
  rw [foxVector_dotProduct, ← LinearMap.mem_ker, ← range_generatorValues hP h ht]
  simp [funext_iff]

theorem IsFoxJacobian.eq_one (hJ : IsFoxJacobian 1 a b α J) (hα : ∀ y, FixesClass α y) : J = 1 := by
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨⟨c, hc⟩, rfl⟩ := (foxVector_dotProduct_eq_zero_iff hP h (t := 1) (by simp) v).1 (by simp)
  rw [hJ c hc, one_mulVec]
  exact funext fun _ => apply_eq_of_fixesClass
    (.mk' (fun x => Multiplicative.ofAdd (c x)) fun x y => by simp [hc.2 x y])
    (isClosed_eq (X := PadicAlgCl p) hc.1 continuous_const) (hα _)

theorem IsFoxJacobian.vecMul_eq (hJ : IsFoxJacobian t a b α J) (ht : IsOpen (t.ker : Set P))
    (ne : t ≠ 1) (hα : FixesCharacter t α) :
    foxVector t a b ᵥ* J = (J.trace - 1 - memberTrace t α) • foxVector t a b := by
  let ρ := dotProductEquiv (PadicAlgCl p) _ (foxVector t a b)
  let i := LinearMap.funLeft (PadicAlgCl p) (PadicAlgCl p) (Sum.elim a b) ∘ₗ (crossedHoms t).subtype
  let f : Module.End (PadicAlgCl p) (crossedHoms t) := (LinearMap.funLeft _ _ α).restrict
    fun c hc => ⟨hc.1.comp hα.1, fun x y => by simp [hc.2 _ _, hα.2]⟩
  have exact : Exact i ρ := foxVector_dotProduct_eq_zero_iff hP h ht
  have hi : Injective i :=
    .of_comp (f := fun v => (v ∘ Sum.inl, v ∘ Sum.inr)) (generatorValues_injective hP h)
  have hρ : Surjective ρ := fun r =>
    let ⟨v, hv⟩ := LinearMap.surjective (foxRelation_ne_zero hP h ht ne) r
    ⟨Sum.elim v.1 v.2, (foxVector_dotProduct _).trans hv⟩
  have := FiniteDimensional.of_injective i hi
  obtain ⟨e, he⟩ := hρ 1
  have top (v) : ρ (J *ᵥ v) = ρ (J *ᵥ e) * ρ v := by
    obtain ⟨c, hc⟩ := (exact (v - ρ v • e)).1 (by simp [he])
    have := (exact (J *ᵥ i c)).2 ⟨f c, (hJ c c.2).symm⟩
    simpa [hc, mulVec_sub, mulVec_smul, sub_eq_zero, mul_comm] using this
  have h₁ := trace_eq_add hi hρ exact f J.toLin' (ρ (J *ᵥ e) • 1) (LinearMap.ext fun c => hJ c c.2)
    (LinearMap.ext top)
  have h₂ := trace_eq_add (i := .toSpanSingleton _ _ (coboundary ht))
    (smul_left_injective _ (coboundary_ne_zero ht ne)) (cohomologyClass_surjective ht ne)
    (LinearMap.exact_iff.2 ((ker_cohomologyClass ht ne).trans (LinearMap.span_singleton_eq_range ..)))
    1 f (pullback t t α)
    (LinearMap.ext fun r => Subtype.ext (funext fun x => congrArg (fun y => r * (y.val - 1)) (hα.2 x)))
    (LinearMap.ext fun c => (cohomologyClass_eq_iff ht).2 fun x hx =>
      ((pullback_apply hα.1 hα.2 ..).trans (cohomologyClass_apply ht c ((hα.2 x).trans hx))).symm)
  have := FiniteDimensional.of_surjective _ (cohomologyClass_surjective ht ne)
  have h₃ : memberTrace t α = LinearMap.trace _ _ (pullback t t α) := LinearMap.trace_transpose' _
  have : J.trace - 1 - memberTrace t α = ρ (J *ᵥ e) := by
    simp only [trace_toLin'_eq, map_smul, LinearMap.trace_one, Module.finrank_self, smul_eq_mul] at h₁ h₂
    linear_combination h₁ + h₂ - h₃
  refine dotProduct_eq _ _ fun v => ?_
  rw [this, ← dotProduct_mulVec, smul_dotProduct]
  exact top v

end MainClauses.AnabelianReciprocity.ProP.Density.Magnus
