import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem finrank_le_card_of_fixed₂ {E : Type} [Field E] (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G E] (E₁ F₁ : Subfield E) (hst : ∀ (g : G) (z : E), z ∈ E₁ → g • z ∈ E₁)
    (hF₁ : ∀ z ∈ E₁, (∀ g : G, g • z = z) → z ∈ F₁)
    (htop : ∀ K : Subfield E, F₁ ≤ K → E₁ ≤ K → K = ⊤) :
    FiniteDimensional F₁ E ∧ Module.finrank F₁ E ≤ Fintype.card G := by
  let act : MulSemiringAction G E₁ :=
    { smul := fun g z => ⟨g • (z : E), hst g z z.2⟩
      one_smul := fun z => Subtype.ext (one_smul G (z : E))
      mul_smul := fun g h z => Subtype.ext (mul_smul g h (z : E))
      smul_zero := fun g => Subtype.ext (smul_zero g)
      smul_add := fun g a b => Subtype.ext (smul_add g (a : E) b)
      smul_one := fun g => Subtype.ext (smul_one g)
      smul_mul := fun g a b => Subtype.ext (MulSemiringAction.smul_mul g (a : E) b) }
  have hact : ∀ (g : G) (z : E₁), ((g • z : E₁) : E) = g • (z : E) := fun _ _ => rfl
  have hFPle : Module.finrank (FixedPoints.subfield G E₁) E₁ ≤ Fintype.card G :=
    FixedPoints.finrank_le_card G E₁
  let b := Module.finBasis (FixedPoints.subfield G E₁) E₁
  let b' : Fin (Module.finrank (FixedPoints.subfield G E₁) E₁) → E := fun i => (b i : E)
  set W := Submodule.span F₁ (Set.range b') with hW
  have hFPmem : ∀ c : FixedPoints.subfield G E₁, ((c : E₁) : E) ∈ F₁ := by
    intro c
    refine hF₁ _ (c : E₁).2 (fun g => ?_)
    have := c.2 g
    rw [← hact]
    exact congrArg Subtype.val this
  have hE₁W : ∀ z ∈ E₁, z ∈ W := by
    intro z hz
    have h1 := congrArg (fun w : E₁ => (w : E)) (b.sum_repr ⟨z, hz⟩)
    simp only at h1
    rw [← h1]
    push_cast
    refine W.sum_mem (fun i _ => ?_)
    have h2 : (((b.repr ⟨z, hz⟩ i • b i : E₁)) : E) =
        (⟨_, hFPmem (b.repr ⟨z, hz⟩ i)⟩ : F₁) • b' i := by
      rw [Subfield.smul_def]
      rfl
    rw [h2]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  let A := Algebra.adjoin F₁ (E₁ : Set E)
  have hA : Subalgebra.toSubmodule A ≤ W := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.2 (fun z hz => hE₁W z ?_)
    have : Submonoid.closure (E₁ : Set E) ≤ E₁.toSubmonoid :=
      Submonoid.closure_le.2 (fun x hx => hx)
    exact this hz
  have hWfin : FiniteDimensional F₁ W := FiniteDimensional.span_of_finite F₁ (Set.finite_range b')
  have hAfin : FiniteDimensional F₁ (Subalgebra.toSubmodule A) := Submodule.finiteDimensional_of_le hA
  have hAfin' : FiniteDimensional F₁ A := hAfin
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := by
    intro x hx
    have h1 : IsAlgebraic F₁ (⟨x, hx⟩ : A) := Algebra.IsAlgebraic.isAlgebraic _
    exact Subalgebra.inv_mem_of_algebraic A (x := ⟨x, hx⟩) (h1.algHom A.val)
  let K := (A.toIntermediateField hinv).toSubfield
  have hK : K = ⊤ := by
    refine htop K (fun c hc => ?_) (fun z hz => Algebra.subset_adjoin hz)
    exact A.algebraMap_mem (⟨c, hc⟩ : F₁)
  have hWtop : W = ⊤ := by
    refine eq_top_iff.2 (fun x _ => hA ?_)
    have : x ∈ K := by rw [hK]; exact Subfield.mem_top x
    exact this
  have h3 : Module.finrank F₁ E = Module.finrank F₁ W := by
    rw [hWtop, finrank_top]
  have h4 : Module.finrank F₁ W ≤ Fintype.card (Fin (Module.finrank (FixedPoints.subfield G E₁) E₁)) :=
    finrank_range_le_card b'
  rw [Fintype.card_fin] at h4
  refine ⟨?_, by omega⟩
  have : FiniteDimensional F₁ (⊤ : Submodule F₁ E) := hWtop ▸ hWfin
  exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)

end PadicSections.G.Mv
