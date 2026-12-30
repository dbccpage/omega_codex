import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.FlagStabilizerDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  [AddCommGroup P] [Module R P] [DifferentialGrading P] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N) (l : IsDifferentialGraded R P)

theorem shortExact_toHom {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hf : IsHom 0 f) (hg : IsHom 0 g) (inj : Function.Injective f)
    (ex : Function.Exact f g) (su : Function.Surjective g) :
    ∃ w, (ShortComplex.mk (h.toHom k f) (k.toHom l g) w).ShortExact := by
  have z : h.toHom k f ≫ k.toHom l g = 0 := by rw [← h.toHom_comp k l hf hg, ex.linearMap_comp_eq_zero, IsDifferentialGraded.toHom_zero]
  refine ⟨z, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_⟩
  have pre : ∀ {M N : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] (h : IsDifferentialGraded R M)
      (k : IsDifferentialGraded R N) {f : M →ₗ[R] N}, IsHom 0 f → ∀ y, (∃ x, f x = k.val i y) → ∃ x, ((h.toHom k f).f i).hom x = y :=
    fun h k f hf y ⟨x, e⟩ => ⟨⟨h.part (-i) x, h.part_mem _ _⟩, k.val_injective ((h.val_toHom k hf _).trans
      ((hf.deg.map_part h k (-i) x).trans (by rw [e, add_zero, k.part_self (k.val_mem y)])))⟩
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun y e =>
        pre h k hf y ((ex _).1 ((k.val_toHom l hg y).symm.trans (congrArg (l.val i) e)))
      mono_f := (ModuleCat.mono_iff_injective _).2 fun a b e => h.val_injective (inj
        ((h.val_toHom k hf a).symm.trans ((congrArg (k.val i) e).trans (h.val_toHom k hf b))))
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun y => pre k l hg y (su _) }

end

theorem module_finite_middle_of_exact {R M₁ M₂ M₃ : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (ex : Function.Exact f g) (h₁ : Module.Finite R M₁) (h₃ : Module.Finite R M₃) : Module.Finite R M₂ := by
  have := isNoetherian_of_isNoetherianRing_of_finite R M₃
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, ex.linearMap_ker_eq, LinearMap.range_eq_map]
  exact h₁.1.map f

section
variable {R : Type} [CommRing R] [IsNoetherianRing R] {Sc : ShortComplex (ArtinAllFields.OperatorCalculus.Cx R)} (se : Sc.ShortExact)
include se

theorem fin_mid (i : ℤ) (a : Module.Finite R (Sc.X₁.homology i)) (c : Module.Finite R (Sc.X₃.homology i)) :
    Module.Finite R (Sc.X₂.homology i) :=
  module_finite_middle_of_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (se.homology_exact₂ i)) a c

theorem fin_right (i : ℤ) (b : Module.Finite R (Sc.X₂.homology i)) (a : Module.Finite R (Sc.X₁.homology (i + 1))) :
    Module.Finite R (Sc.X₃.homology i) :=
  module_finite_middle_of_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (se.homology_exact₃ i (i + 1) rfl)) b a

end

end ArtinAllFieldsProofs.NeatLevelResolution
