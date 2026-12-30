import Gln.ArtinConjecture.GaloisFields.Topology.BarycentricSubdivision.Boundary
import Gln.ArtinConjecture.GaloisFields.Topology.BarycentricSubdivision.HomotopyBoundary
import Gln.ArtinConjecture.GaloisFields.Topology.BarycentricSubdivision.ConvexHull
import Gln.ArtinConjecture.GaloisFields.Topology.BarycentricSubdivision.Naturality
import Gln.ArtinConjecture.GaloisFields.Topology.BarycentricSubdivision.Mesh
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.FineTriangulation
open scoped Classical

def ForallSupport {α : Type} (P : α → Prop) (c : α →₀ ℤ) : Prop := ∀ s ∈ c.support, P s

section Gen
variable {α : Type} {P : α → Prop}

theorem forallSupport_zero : ForallSupport P 0 := fun s hs => by simp at hs

theorem forallSupport_add {c d : α →₀ ℤ} (hc : ForallSupport P c) (hd : ForallSupport P d) : ForallSupport P (c + d) := fun s hs => by
  rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
  · exact hc s h
  · exact hd s h

theorem forallSupport_neg {c : α →₀ ℤ} (hc : ForallSupport P c) : ForallSupport P (-c) := fun s hs => by
  rw [Finsupp.support_neg] at hs
  exact hc s hs

theorem forallSupport_sub {c d : α →₀ ℤ} (hc : ForallSupport P c) (hd : ForallSupport P d) : ForallSupport P (c - d) := by
  rw [sub_eq_add_neg]
  exact forallSupport_add hc (forallSupport_neg hd)

theorem forallSupport_smul (r : ℤ) {c : α →₀ ℤ} (hc : ForallSupport P c) : ForallSupport P (r • c) := fun s hs =>
  hc s (Finsupp.support_smul hs)

theorem forallSupport_sum {ι : Type} (I : Finset ι) (c : ι → α →₀ ℤ) (h : ∀ i ∈ I, ForallSupport P (c i)) :
    ForallSupport P (∑ i ∈ I, c i) := by
  induction I using Finset.induction_on with
  | empty => simpa using (forallSupport_zero : ForallSupport P 0)
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact forallSupport_add (h a (Finset.mem_insert_self a I)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem forallSupport_linearCombination {β : Type} (v : β → α →₀ ℤ) (c : β →₀ ℤ) (h : ∀ t ∈ c.support, ForallSupport P (v t)) :
    ForallSupport P (Finsupp.linearCombination ℤ v c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact forallSupport_sum _ _ fun t ht => forallSupport_smul _ (h t ht)

theorem forallSupport_single {a : α} {r : ℤ} (h : P a) : ForallSupport P (Finsupp.single a r) := fun s hs => by
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  exact this ▸ h

theorem forallSupport_mapDomain {β : Type} {Q : β → Prop} (f : α → β) {c : α →₀ ℤ} (hf : ∀ s ∈ c.support, Q (f s)) :
    ForallSupport Q (Finsupp.mapDomain f c) := fun s hs => by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
  exact hf t ht

theorem forallSupport_mono {Q : α → Prop} (hPQ : ∀ s, P s → Q s) {c : α →₀ ℤ} (h : ForallSupport P c) : ForallSupport Q c :=
  fun s hs => hPQ s (h s hs)
end Gen

section Alg
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def sdM (k : ℕ) : ((Fin (k + 1) → V) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (sdS k)
def hoM (k : ℕ) : ((Fin (k + 1) → V) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 2) → V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (hoS k)
def bdM (k : ℕ) : ((Fin (k + 2) → V) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun t => bdS t)

theorem subdivisionMap_single (k : ℕ) (t : Fin (k + 1) → V) (r : ℤ) : sdM k (Finsupp.single t r) = r • sdS k t := by
  simp [sdM, Finsupp.linearCombination_single]
theorem homotopyMap_single (k : ℕ) (t : Fin (k + 1) → V) (r : ℤ) : hoM k (Finsupp.single t r) = r • hoS k t := by
  simp [hoM, Finsupp.linearCombination_single]
theorem boundaryMap_single (k : ℕ) (t : Fin (k + 2) → V) (r : ℤ) : bdM k (Finsupp.single t r) = r • bdS t := by
  simp [bdM, Finsupp.linearCombination_single]

theorem boundaryMap_eq_boundaryChain (k : ℕ) (c : (Fin (k + 2) → V) →₀ ℤ) : bdM k c = bdC c := by
  simp only [bdM, bdC, Finsupp.linearCombination_apply]
theorem subdivisionMap_eq_barycentricSubdivisionChain (k : ℕ) (c : (Fin (k + 1) → V) →₀ ℤ) : sdM k c = barycentricSubdivisionChain c := by
  simp only [sdM, barycentricSubdivisionChain, Finsupp.linearCombination_apply]

theorem homotopyMap_boundarySimplex (k : ℕ) (t : Fin (k + 2) → V) :
    hoM k (bdS t) = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove) := by
  rw [bdS, map_sum]
  simp only [homotopyMap_single]

theorem bd_sd (k : ℕ) (c : (Fin (k + 2) → V) →₀ ℤ) : bdM k (sdM (k + 1) c) = sdM k (bdM k c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [subdivisionMap_single, map_zsmul, boundaryMap_single, map_zsmul, boundaryMap_eq_boundaryChain, sdBd_holds V k t, subdivisionMap_eq_barycentricSubdivisionChain]

theorem bd_ho (k : ℕ) (c : (Fin (k + 2) → V) →₀ ℤ) :
    bdM (k + 1) (hoM (k + 1) c) = sdM (k + 1) c - c - hoM k (bdM k c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by
    simp only [map_add, hx, hy]; abel) fun t r => ?_
  rw [homotopyMap_single, map_zsmul, boundaryMap_eq_boundaryChain, hoBd_holds V k t, subdivisionMap_single, boundaryMap_single, map_zsmul, homotopyMap_boundarySimplex,
    ← Finsupp.smul_single_one t r]
  simp only [smul_sub]

theorem boundaryMap_subdivisionMap_pow (k j : ℕ) (c : (Fin (k + 2) → V) →₀ ℤ) :
    bdM k ((sdM (k + 1) ^ j) c) = (sdM k ^ j) (bdM k c) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, bd_sd, pow_succ, Module.End.mul_apply]

theorem subdivision_homotopy_telescope (k j : ℕ) (c : (Fin (k + 2) → V) →₀ ℤ) :
    c = (sdM (k + 1) ^ j) c - bdM (k + 1) (∑ i ∈ Finset.range j, hoM (k + 1) ((sdM (k + 1) ^ i) c)) -
      ∑ i ∈ Finset.range j, hoM k ((sdM k ^ i) (bdM k c)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, bd_ho, boundaryMap_subdivisionMap_pow,
      show (sdM (k + 1) ^ (j + 1)) c = sdM (k + 1) ((sdM (k + 1) ^ j) c) by rw [pow_succ', Module.End.mul_apply]]
    have e : ∀ x y z w u : (Fin (k + 2) → V) →₀ ℤ, y - (z + (y - x - u)) - (w + u) = x - z - w := fun _ _ _ _ _ => by abel
    rw [e]
    exact ih

def VerticesIn (S : Set V) {d : ℕ} (s : Fin d → V) : Prop := ∀ i, s i ∈ S

theorem convexHull_subset_of_verticesIn {S : Set V} (hS : Convex ℝ S) {d : ℕ} {t : Fin d → V} (ht : VerticesIn S t) :
    convexHull ℝ (Set.range t) ⊆ S :=
  convexHull_min (Set.range_subset_iff.2 ht) hS

theorem verticesIn_subdivisionMap {S : Set V} (hS : Convex ℝ S) (k : ℕ) {c : (Fin (k + 1) → V) →₀ ℤ} (h : ForallSupport (VerticesIn S) c) :
    ForallSupport (VerticesIn S) (sdM k c) :=
  forallSupport_linearCombination _ _ fun t ht s hs i => convexHull_subset_of_verticesIn hS (h t ht) ((sdHull_holds V k t).1 s hs i)

theorem verticesIn_homotopyMap {S : Set V} (hS : Convex ℝ S) (k : ℕ) {c : (Fin (k + 1) → V) →₀ ℤ} (h : ForallSupport (VerticesIn S) c) :
    ForallSupport (VerticesIn S) (hoM k c) :=
  forallSupport_linearCombination _ _ fun t ht s hs i => convexHull_subset_of_verticesIn hS (h t ht) ((sdHull_holds V k t).2 s hs i)

theorem verticesIn_subdivisionMap_pow {S : Set V} (hS : Convex ℝ S) (k j : ℕ) {c : (Fin (k + 1) → V) →₀ ℤ} (h : ForallSupport (VerticesIn S) c) :
    ForallSupport (VerticesIn S) ((sdM k ^ j) c) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact verticesIn_subdivisionMap hS k ih
end Alg

section Mesh
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def MeshLe (D : ℝ) {d : ℕ} (s : Fin d → V) : Prop := ∀ i j, ‖s i - s j‖ ≤ D

theorem meshLe_subdivisionMap_pow (k j : ℕ) (D : ℝ) {c : (Fin (k + 1) → V) →₀ ℤ} (h : ForallSupport (MeshLe D) c) :
    ForallSupport (MeshLe (((k : ℝ) / (k + 1)) ^ j * D)) ((sdM k ^ j) c) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ' (sdM k), Module.End.mul_apply]
    refine forallSupport_linearCombination _ _ fun t ht s hs i i' => ?_
    have := sdMesh_holds V k t _ (ih t ht) s hs i i'
    calc ‖s i - s i'‖ ≤ (k : ℝ) / (k + 1) * (((k : ℝ) / (k + 1)) ^ j * D) := this
      _ = ((k : ℝ) / (k + 1)) ^ (j + 1) * D := by ring
end Mesh
end ArtinGaloisProofs.SubdivisionArgument
