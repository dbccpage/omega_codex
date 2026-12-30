import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.Statement

namespace PadicSections
namespace G
namespace ConjugationHomTrace
open PadicSections.G.ConjugationTraceFormula

variable {A k : Type} [CommRing A] [CommRing k] [Algebra A k] {G : Type} [Group G]
  {P M : Type} [AddCommGroup P] [Module A P] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower A k M]

noncomputable def eqv {Γ : Subgroup G} (ρP : Representation A G P) (ρM : Representation k G M) {ι : Type}
    (b : Module.Basis (Γ × ι) A P)
    (hb : ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i)) :
    homSub Γ ρP ρM ≃ₗ[k] (ι → M) where
  toFun φ i := φ.1 (b (1, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨b.constr A (fun y => ρM y.1 (m y.2)), by
    intro γ
    refine b.ext (fun y => ?_)
    obtain ⟨δ, i⟩ := y
    simp only [LinearMap.comp_apply, hb, Module.Basis.constr_basis,
      LinearMap.restrictScalars_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply]⟩
  left_inv φ := by
    apply Subtype.ext
    refine b.ext (fun y => ?_)
    obtain ⟨δ, i⟩ := y
    simp only [Module.Basis.constr_basis]
    have h := congrArg (fun f => f (b (1, i))) (φ.2 δ)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hb, mul_one] at h
    exact h.symm
  right_inv m := by
    funext i
    simp [Module.Basis.constr_basis]

theorem conj_eval {Γ : Subgroup G} [Fintype Γ] (hΓ : Γ.Normal) (ρP : Representation A G P)
    (ρM : Representation k G M) {ι : Type} [Fintype ι] (b : Module.Basis (Γ × ι) A P)
    (hb : ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i)) (σ : G) (m : ι → M) (j : ι) :
    (eqv ρP ρM b hb).conj (conjHom hΓ ρP ρM σ) m j =
      ∑ y : Γ × ι, algebraMap A k (b.repr (ρP σ⁻¹ (b (1, j))) y) • ρM (σ * y.1) (m y.2) := by
  change ρM σ ((b.constr A (fun y => ρM y.1 (m y.2))) (ρP σ⁻¹ (b (1, j)))) = _
  conv_lhs => rw [← b.sum_repr (ρP σ⁻¹ (b (1, j)))]
  simp only [map_sum, map_smul, LinearMap.map_smul_of_tower, Module.Basis.constr_basis,
    map_mul, Module.End.mul_apply, algebraMap_smul]

theorem tr_single {ι : Type} [Fintype ι] [DecidableEq ι] [Module.Free k M] [Module.Finite k M]
    (g : M →ₗ[k] M) (l j : ι) :
    LinearMap.trace k (ι → M) (LinearMap.single k (fun _ : ι => M) j ∘ₗ g ∘ₗ LinearMap.proj l) =
      if l = j then LinearMap.trace k M g else 0 := by
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  split_ifs with h
  · subst h; rw [LinearMap.proj_comp_single_same, LinearMap.comp_id]
  · rw [LinearMap.proj_comp_single_ne (R := k) (φ := fun _ : ι => M) l j h,
      LinearMap.comp_zero, map_zero]

theorem trace_conjHom {Γ : Subgroup G} [Fintype Γ] (hΓ : Γ.Normal) (ρP : Representation A G P)
    (ρM : Representation k G M) {ι : Type} [Fintype ι] (b : Module.Basis (Γ × ι) A P)
    (hb : ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i))
    [Module.Free k M] [Module.Finite k M] (σ : G) :
    LinearMap.trace k _ (conjHom hΓ ρP ρM σ) = ∑ δ : Γ, ∑ i : ι,
      algebraMap A k (b.repr (ρP σ⁻¹ (b (1, i))) (δ, i)) * LinearMap.trace k M (ρM (σ * δ)) := by
  classical
  rw [← LinearMap.trace_conj' _ (eqv ρP ρM b hb)]
  have key : (eqv ρP ρM b hb).conj (conjHom hΓ ρP ρM σ) = ∑ y : Γ × ι, ∑ j : ι,
      algebraMap A k (b.repr (ρP σ⁻¹ (b (1, j))) y) •
        (LinearMap.single k (fun _ : ι => M) j ∘ₗ ρM (σ * y.1) ∘ₗ LinearMap.proj y.2) := by
    apply LinearMap.ext; intro m; funext j'
    rw [conj_eval hΓ ρP ρM b hb]
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      LinearMap.comp_apply, LinearMap.coe_single, LinearMap.coe_proj, Function.eval,
      Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [key, Fintype.sum_prod_type]
  simp only [map_sum, map_smul, tr_single, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end ConjugationHomTrace
end G
end PadicSections
