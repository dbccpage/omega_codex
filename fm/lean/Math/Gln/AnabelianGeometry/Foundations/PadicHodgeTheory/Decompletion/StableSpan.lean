import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem exists_coordinate_norm_bound (M : Submodule ℚ_[l] ℂ_[l]) [FiniteDimensional ℚ_[l] M]
    (f : M →ₗ[ℚ_[l]] ℚ_[l]) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x : M, ‖f x‖ ≤ C0 * ‖(x : ℂ_[l])‖ := by
  let g := LinearMap.toContinuousLinearMap f
  exact ⟨‖g‖, norm_nonneg _, fun x => g.le_opNorm x⟩

def AutToLinearMap (k : FinitePadicSubfield l) (σ : Au l) (hσ : ∀ a ∈ k.1, σ a = a) : ℂ_[l] →ₗ[k.1] ℂ_[l] where
  toFun := σ
  map_add' := map_add σ
  map_smul' := fun a x => by
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
    rw [show (algebraMap k.1 ℂ_[l]) a = (a : ℂ_[l]) from rfl, hσ _ a.2]

theorem span_stable_of_mulVec_eq (k : FinitePadicSubfield l) (σ : Au l) (hσ : ∀ a ∈ k.1, σ a = a) {n : Type} [Fintype n]
    (v : n → ℂ_[l]) (V : Matrix n n ℂ_[l]) (hV : ∀ i j, V i j ∈ k.1)
    (h : V *ᵥ (fun i => σ (v i)) = v) :
    ∀ x ∈ Submodule.span k.1 (Set.range v), σ x ∈ Submodule.span k.1 (Set.range v) := by
  set M := Submodule.span k.1 (Set.range v)
  set σL := AutToLinearMap k σ hσ
  have hinj : Function.Injective σL := σ.injective
  have hmap : M.map σL = Submodule.span k.1 (Set.range fun i => σ (v i)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hle : M ≤ M.map σL := by
    rw [hmap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := congrFun h i
    rw [← hi, Matrix.mulVec, dotProduct]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : V i j * σ (v j) = (⟨V i j, hV i j⟩ : k.1) • σ (v j) := by rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrk : Module.finrank k.1 M = Module.finrank k.1 (M.map σL) :=
    (Submodule.equivMapOfInjective σL hinj M).finrank_eq
  have : FiniteDimensional k.1 M := FiniteDimensional.span_of_finite _ (Set.finite_range v)
  have : FiniteDimensional k.1 (M.map σL) := inferInstance
  have heq : M = M.map σL := Submodule.eq_of_le_of_finrank_eq hle hrk
  intro x hx
  rw [heq]
  exact Submodule.mem_map_of_mem hx

end PadicSections.G.SectionDatumSenTheory
