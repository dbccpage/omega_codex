import Mathlib
namespace ArtinSoluble.X.D9.FlathDecomposition

theorem isotypic_module {R Y M : Type} [Ring R] [AddCommGroup Y] [AddCommGroup M] [Module R Y] [Module R M] [IsSimpleModule R Y]
    {x : M} (h : x ∈ isotypicComponent R M Y) (x0 : x ≠ 0) :
    (∃ j : Y →ₗ[R] M, Function.Injective j ∧ ∀ y, ∃ r : R, r • x = j y) ∧ ∃ y : Y, y ≠ 0 ∧ ∀ r : R, r • x = x → r • y = y := by
  have le := (Submodule.span_singleton_le_iff_mem _ _).2 h
  have : IsSemisimpleModule R (R ∙ x) := .of_injective _ (Submodule.inclusion_injective le)
  let z : R ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
  have : Nontrivial (R ∙ x) := ⟨z, 0, fun e => x0 (congrArg Subtype.val e)⟩
  obtain ⟨P, _⟩ := IsSemisimpleModule.exists_simple_submodule R (R ∙ x)
  obtain ⟨e⟩ := (IsIsotypicOfType.isotypicComponent R M Y).of_injective _ (Submodule.inclusion_injective le) P
  obtain ⟨i, hi⟩ : ∃ i : Y →ₗ[R] R ∙ x, Function.Injective i := ⟨P.subtype ∘ₗ e.symm.toLinearMap, P.injective_subtype.comp e.symm.injective⟩
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property i hi .id
  refine ⟨⟨Submodule.subtype _ ∘ₗ i, Subtype.val_injective.comp hi, fun y => Submodule.mem_span_singleton.1 (i y).2⟩, q z, fun e => ?_,
    fun r hr => by rw [← map_smul]; exact congrArg q (Subtype.ext hr)⟩
  have := IsSimpleModule.nontrivial R Y
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (i y).2
  have : q (i y) = y := LinearMap.congr_fun hq y
  rw [← show r • z = i y from Subtype.ext hr, map_smul, e, smul_zero] at this
  exact hy this.symm

theorem isotypic {G Y M : Type} [Group G] [AddCommGroup Y] [AddCommGroup M] [Module ℂ Y] [Module ℂ M] [Nontrivial Y]
    (ρ : Representation ℂ G Y) (τ : Representation ℂ G M) (irr : ∀ W : Submodule ℂ Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤) {x : M}
    (h : x ∈ Submodule.span ℂ {x | ∃ (j : Y →ₗ[ℂ] M) (y : Y), (∀ g y, j (ρ g y) = τ g (j y)) ∧ x = j y}) (x0 : x ≠ 0) :
    (∃ j : Y →ₗ[ℂ] M, Function.Injective j ∧ (∀ g y, j (ρ g y) = τ g (j y)) ∧
      ∀ N : Submodule ℂ M, (∀ g, τ g x ∈ N) → ∀ y, j y ∈ N) ∧ ∃ y : Y, y ≠ 0 ∧ ∀ g, τ g x = x → ρ g y = y := by
  let _ : Module (MonoidAlgebra ℂ G) Y := .compHom Y ρ.asAlgebraHom.toRingHom
  let _ : Module (MonoidAlgebra ℂ G) M := .compHom M τ.asAlgebraHom.toRingHom
  have a (r : MonoidAlgebra ℂ G) (y : Y) : r • y = ρ.asAlgebraHom r y := rfl
  have b (r : MonoidAlgebra ℂ G) (y : M) : r • y = τ.asAlgebraHom r y := rfl
  have : IsScalarTower ℂ (MonoidAlgebra ℂ G) Y := ⟨by simp [a]⟩
  have : IsScalarTower ℂ (MonoidAlgebra ℂ G) M := ⟨by simp [b]⟩
  replace a (g) (y : Y) : ρ g y = MonoidAlgebra.of ℂ G g • y := by simp [a]
  replace b (g) (y : M) : τ g y = MonoidAlgebra.of ℂ G g • y := by simp [b]
  simp only [a, b] at irr h ⊢
  have : IsSimpleModule (MonoidAlgebra ℂ G) Y := (isSimpleModule_iff _ _).2
    ⟨fun W => by simpa using irr (W.restrictScalars ℂ) fun g _ => W.smul_mem _⟩
  have m : x ∈ (isotypicComponent (MonoidAlgebra ℂ G) M Y).restrictScalars ℂ := by
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨j, y, hj, rfl⟩
    have lin (r : MonoidAlgebra ℂ G) (y) : j (r • y) = r • j y :=
      MonoidAlgebra.induction_on (motive := fun r => j (r • y) = r • j y) r (hj · y) (fun _ _ c d => by simp only [add_smul, map_add, c, d])
        fun _ _ c => by simp only [smul_assoc, map_smul, c]
    let J : Y →ₗ[MonoidAlgebra ℂ G] M := ⟨j.toAddHom, lin⟩
    have : ⊤ ≤ isotypicComponent (MonoidAlgebra ℂ G) Y Y := le_sSup ⟨Submodule.topEquiv⟩
    exact J.le_comap_isotypicComponent Y (this trivial)
  obtain ⟨⟨j, inj, hj⟩, y, y0, hy⟩ := isotypic_module (R := MonoidAlgebra ℂ G) (Y := Y) m x0
  refine ⟨⟨j.restrictScalars ℂ, inj, fun _ => j.map_smul _, fun N hN y => ?_⟩, y, y0, fun _ => hy _⟩
  obtain ⟨r, hr⟩ := hj y
  rw [LinearMap.restrictScalars_apply, ← hr]
  exact MonoidAlgebra.induction_on (motive := fun r => r • x ∈ N) r hN (fun _ _ c d => by rw [add_smul]; exact add_mem c d)
    fun _ _ c => by rw [smul_assoc]; exact N.smul_mem _ c

end ArtinSoluble.X.D9.FlathDecomposition
