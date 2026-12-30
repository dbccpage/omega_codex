import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.CentralizerProduct
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace PadicSections.G.FunctionFieldLanglands

def SubfieldMatrixTuples {k K : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K) {N : ℕ}
    (d : Fin N → ℕ) : Subalgebra k ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) K) where
  carrier := {x | ∀ i a b, x i a b ∈ E}
  mul_mem' hx hy i a b := by
    rw [Pi.mul_apply, Matrix.mul_apply]
    exact E.sum_mem fun c _ => E.mul_mem (hx _ _ _) (hy _ _ _)
  add_mem' hx hy i a b := E.add_mem (hx _ _ _) (hy _ _ _)
  algebraMap_mem' c i a b := by
    rw [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact E.algebraMap_mem c
    · exact E.zero_mem

theorem finiteDimensional_subfieldMatrixTuples {k K : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    [FiniteDimensional k E] {N : ℕ} (d : Fin N → ℕ) : FiniteDimensional k (SubfieldMatrixTuples E d) := by
  let f : SubfieldMatrixTuples E d →ₗ[k] ((i : Fin N) → Fin (d i) → Fin (d i) → E) :=
    { toFun := fun x i a b => ⟨x.1 i a b, x.2 i a b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun x y h => ?_
  ext i a b
  exact congrArg Subtype.val (congrFun (congrFun (congrFun h i) a) b)

theorem matrix_semiprime_of_span_eq_top {K : Type} [Field K] {n : ℕ} (s : Set (Matrix (Fin n) (Fin n) K))
    (hs : Submodule.span K s = ⊤) (b : Matrix (Fin n) (Fin n) K) (h : ∀ x ∈ s, b * x * b = 0) :
    b = 0 := by
  have h1 : ∀ x ∈ Submodule.span K s, b * x * b = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]
  ext i j
  have := congrFun (congrFun (h1 (Matrix.single j i 1) (hs ▸ trivial)) i) j
  simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using this

theorem LocalSystemEquidistribution.cen_holds : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Cen := by
  intro r _ G _ _ _ _ _ G₀ _ F N d ρ hc hd hρ ⟨E, hE, hm⟩ hs
  have := finiteDimensional_subfieldMatrixTuples E d
  let π : G →* SubfieldMatrixTuples E d :=
    { toFun := fun g => ⟨fun i => (ρ i g).val, fun i a b => hm i g a b⟩
      map_one' := Subtype.ext (funext fun i => by simp)
      map_mul' := fun g h => Subtype.ext (funext fun i => by simp) }
  obtain ⟨n, hn, g, hg, H⟩ := exists_pow_mul_mem_center_image (r := r) G₀ F hc (commutator_mem_of_closure_sup_zpowers G₀ F hc hd) π.toHomUnits
    (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => continuous_pi fun b =>
      hρ i a b) _)
    (fun b hb => Subtype.ext (funext fun i => matrix_semiprime_of_span_eq_top _ (hs i) _ (by
      rintro _ ⟨g, rfl⟩
      exact congrFun (congrArg Subtype.val (hb g)) i)))
  refine ⟨n, hn, g, hg, fun i => Subgroup.mem_center_iff.2 fun u => Units.ext ?_⟩
  have h1 : ∀ x ∈ Submodule.span (PadicAlgCl r) (Set.range fun g => (ρ i g).val),
      Commute (ρ i (F ^ n * g)).val x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact congrFun (congrArg Subtype.val (congrArg Units.val (H h).eq)) i
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul c x _ hx => exact hx.smul_right c
  exact (h1 u.val (hs i ▸ trivial)).symm.eq
end PadicSections.G.FunctionFieldLanglands
