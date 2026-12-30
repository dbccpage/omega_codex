import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.DiscriminantBound

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

def CoordFiltrationStep {n : ℕ} (bs : Module.Basis (Fin n) F E) (r : ℕ) : Submodule k E where
  carrier := {z | ∀ j : Fin n, r ≤ j.val → bs.repr z j = 0}
  zero_mem' := fun j _ => by simp
  add_mem' := fun {a b} ha hb j hj => by rw [map_add, Finsupp.add_apply, ha j hj, hb j hj, add_zero]
  smul_mem' := fun c z hz j hj => by
    rw [← algebraMap_smul F c z, map_smul, Finsupp.smul_apply, hz j hj, smul_zero]

theorem finrank_le_sum_finrank_of_repr_mem {n : ℕ} (bs : Module.Basis (Fin n) F E) (L : Submodule k E)
    [FiniteDimensional k L] (M : Fin n → Submodule k F) [∀ i, FiniteDimensional k (M i)]
    (h : ∀ i z, z ∈ L → (∀ j, i < j → bs.repr z j = 0) → bs.repr z i ∈ M i) :
    Module.finrank k L ≤ ∑ i, Module.finrank k (M i) := by
  let f : ℕ → ℕ := fun r => if hr : r < n then Module.finrank k (M ⟨r, hr⟩) else 0
  have key : ∀ r, r ≤ n → Module.finrank k ↥(L ⊓ CoordFiltrationStep (k := k) bs r) ≤
      ∑ s ∈ Finset.range r, f s := by
    intro r
    induction r with
    | zero =>
      intro _
      have : L ⊓ CoordFiltrationStep (k := k) bs 0 = ⊥ := by
        refine eq_bot_iff.2 fun z hz => ?_
        rw [Submodule.mem_bot]
        refine bs.repr.injective ?_
        ext j
        rw [map_zero, Finsupp.zero_apply]
        exact hz.2 j (Nat.zero_le _)
      rw [this, finrank_bot]; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have hrn : r < n := hr
      let i : Fin n := ⟨r, hrn⟩
      let S := L ⊓ CoordFiltrationStep (k := k) bs (r + 1)
      have : FiniteDimensional k S := Submodule.finiteDimensional_of_le inf_le_left
      have : FiniteDimensional k ↥(L ⊓ CoordFiltrationStep (k := k) bs r) :=
        Submodule.finiteDimensional_of_le inf_le_left
      let φ : S →ₗ[k] F := ((bs.coord i).restrictScalars k).comp S.subtype
      have hφ : ∀ z : S, φ z = bs.repr z i := fun z => rfl
      have hrange : LinearMap.range φ ≤ M i := by
        rintro _ ⟨z, rfl⟩
        rw [hφ]
        refine h i z z.2.1 fun j hj => z.2.2 j ?_
        have : r < j.val := hj
        omega
      have hker : Module.finrank k (LinearMap.ker φ) ≤
          Module.finrank k ↥(L ⊓ CoordFiltrationStep (k := k) bs r) := by
        rw [← Submodule.finrank_map_subtype_eq]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨z.2.1, fun j hj => ?_⟩
        by_cases hjr : j.val = r
        · have : j = i := Fin.ext hjr
          rw [this]; exact hz
        · exact z.2.2 j (by omega)
      have hrn' := LinearMap.finrank_range_add_finrank_ker φ
      have hR := Submodule.finrank_mono hrange
      show Module.finrank k S ≤ _
      rw [Finset.sum_range_succ]
      have hf : f r = Module.finrank k (M i) := dif_pos hrn
      have := ih (Nat.le_of_lt hrn)
      omega
  have hL : L ⊓ CoordFiltrationStep (k := k) bs n = L :=
    inf_eq_left.2 fun z _ j hj => absurd j.2 (by omega)
  have := key n le_rfl
  rw [hL] at this
  refine this.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact dif_pos i.2

end G
end PadicSections
