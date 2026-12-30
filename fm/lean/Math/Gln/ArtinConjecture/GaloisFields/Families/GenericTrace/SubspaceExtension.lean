import Mathlib
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace
variable {k L : Type} [Field k] [Field L] [Algebra k L]
local instance instInhabited_artinConjecture : Inhabited k := ⟨0⟩

def up {r : Type} (w : r → k) : r → L := fun i => algebraMap k L (w i)

def ext {r : ℕ} (W : Submodule k (Fin r → k)) : Submodule L (Fin r → L) :=
  Submodule.span L (up '' (W : Set (Fin r → k)))

theorem up_mem {r : ℕ} {W : Submodule k (Fin r → k)} {w : Fin r → k} (h : w ∈ W) : (up w : Fin r → L) ∈ ext W :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem proj_up {r : Type} (π : L →ₗ[k] k) (a : L) (w : r → k) : ⇑π ∘ (a • up w) = π a • w := by
  funext i
  show π (a * algebraMap k L (w i)) = π a * w i
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem proj_add {r : Type} (π : L →ₗ[k] k) (x y : r → L) : ⇑π ∘ (x + y) = ⇑π ∘ x + ⇑π ∘ y :=
  funext fun i => map_add π (x i) (y i)

theorem proj_sub {r : Type} (π : L →ₗ[k] k) (x y : r → L) : ⇑π ∘ (x - y) = ⇑π ∘ x - ⇑π ∘ y :=
  funext fun i => map_sub π (x i) (y i)

theorem proj_sum {r ι : Type} (s : Finset ι) (π : L →ₗ[k] k) (x : ι → r → L) :
    ⇑π ∘ (∑ j ∈ s, x j) = ∑ j ∈ s, ⇑π ∘ x j := by
  funext i
  simp [Finset.sum_apply, map_sum]

theorem exists_proj_one : ∃ π : L →ₗ[k] k, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L)
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  refine ⟨π, ?_⟩
  have := LinearMap.congr_fun hπ 1
  simpa using this

theorem proj_up_one {r : Type} {π : L →ₗ[k] k} (h : π 1 = 1) (w : r → k) : ⇑π ∘ (up w : r → L) = w := by
  simpa [h] using proj_up π 1 w

theorem eq_zero_of_proj {a : L} (h : ∀ π : L →ₗ[k] k, π a = 0) : a = 0 := by
  by_contra ha
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k L a)
    (LinearMap.ker_eq_bot.2 (smul_left_injective k ha))
  have := LinearMap.congr_fun hπ 1
  simp [h π] at this

theorem decomp {r : Type} [Fintype r] (x : r → L) :
    ∃ (S : Type) (_ : Fintype S) (a : S → L) (π : S → L →ₗ[k] k), x = ∑ j, a j • up (⇑(π j) ∘ x) := by
  let e := Module.Basis.ofVectorSpace k L
  let S := Finset.univ.biUnion fun i => (e.repr (x i)).support
  refine ⟨{a // a ∈ S}, inferInstance, fun j => e j.1, fun j => e.coord j.1, ?_⟩
  funext i
  rw [Finset.sum_apply, Finset.univ_eq_attach, Finset.sum_attach S fun α => (e α • up (⇑(e.coord α) ∘ x) : r → L) i]
  have h1 : (e.repr (x i)).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun i => (e.repr (x i)).support) (Finset.mem_univ i)
  conv_lhs => rw [← e.linearCombination_repr (x i)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h1 _ (by simp)]
  refine Finset.sum_congr rfl fun α _ => ?_
  show (e.repr (x i)) α • e α = e α * algebraMap k L ((e.repr (x i)) α)
  rw [Algebra.smul_def, mul_comm]

theorem mem_ext_iff {r : ℕ} {W : Submodule k (Fin r → k)} {x : Fin r → L} :
    x ∈ ext W ↔ ∀ π : L →ₗ[k] k, ⇑π ∘ x ∈ W := by
  constructor
  · intro h π
    induction h using Submodule.span_induction generalizing π with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      rw [← one_smul L (up w : Fin r → L), proj_up]
      exact W.smul_mem _ hw
    | zero =>
      rw [show ⇑π ∘ (0 : Fin r → L) = 0 from funext fun i => map_zero π]
      exact W.zero_mem
    | add u v _ _ hu hv =>
      rw [proj_add]
      exact W.add_mem (hu π) (hv π)
    | smul a v _ hv => exact hv (π ∘ₗ LinearMap.mulLeft k a)
  · intro h
    obtain ⟨S, _, a, π, e⟩ := decomp (k := k) x
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (up_mem (h (π j)))

theorem up_mem_iff {r : ℕ} {W : Submodule k (Fin r → k)} {w : Fin r → k} : (up w : Fin r → L) ∈ ext W ↔ w ∈ W := by
  refine ⟨fun h => ?_, up_mem⟩
  obtain ⟨π, hπ⟩ := exists_proj_one (k := k) (L := L)
  simpa only [proj_up_one hπ] using mem_ext_iff.1 h π

theorem map_up {r s : Type} [Fintype s] (A : Matrix r s k) (w : s → k) :
    A.map (algebraMap k L) *ᵥ up w = up (A *ᵥ w) := by
  funext i
  simp [up, Matrix.mulVec, dotProduct, map_sum]

theorem proj_map {r s : Type} [Fintype s] (π : L →ₗ[k] k) (A : Matrix r s k) (x : s → L) :
    ⇑π ∘ (A.map (algebraMap k L) *ᵥ x) = A *ᵥ (⇑π ∘ x) := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem proj_mul_up {r s : Type} [Fintype s] (π : L →ₗ[k] k) (A : Matrix r s L) (w : s → k) :
    ⇑π ∘ (A *ᵥ up w) = A.map π *ᵥ w := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, up]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem ext_bot {r : ℕ} : (ext (⊥ : Submodule k (Fin r → k)) : Submodule L (Fin r → L)) = ⊥ := by
  rw [ext, Submodule.span_eq_bot]
  rintro _ ⟨w, hw, rfl⟩
  obtain rfl : w = 0 := (Submodule.mem_bot k).1 hw
  exact funext fun i => map_zero _

theorem ker_map {r q : ℕ} (d : Matrix (Fin q) (Fin r) k) :
    LinearMap.ker (d.map (algebraMap k L)).mulVecLin = ext (LinearMap.ker d.mulVecLin) := by
  ext x
  rw [mem_ext_iff]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← proj_map]
  refine ⟨fun h π => ?_, fun h => funext fun i => eq_zero_of_proj fun π => congrFun (h π) i⟩
  rw [h]
  exact funext fun i => map_zero π

theorem range_map {r s : ℕ} (b : Matrix (Fin r) (Fin s) k) :
    LinearMap.range (b.map (algebraMap k L)).mulVecLin = ext (LinearMap.range b.mulVecLin) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact mem_ext_iff.2 fun π => ⟨⇑π ∘ z, (proj_map π b z).symm⟩
  · rw [ext, Submodule.span_le]
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨up z, map_up b z⟩

theorem stable_map {r : ℕ} (W : Submodule k (Fin r → k)) (M : Matrix (Fin r) (Fin r) k) :
    (∀ x ∈ (ext W : Submodule L (Fin r → L)), M.map (algebraMap k L) *ᵥ x ∈ (ext W : Submodule L (Fin r → L))) ↔
      ∀ x ∈ W, M *ᵥ x ∈ W := by
  refine ⟨fun h x hx => ?_, fun h x hx => mem_ext_iff.2 fun π => ?_⟩
  · have := h _ (up_mem hx)
    rwa [map_up, up_mem_iff] at this
  · rw [proj_map]
    exact h _ (mem_ext_iff.1 hx π)

end ArtinGaloisProofs.BoundaryPreservingTrace
