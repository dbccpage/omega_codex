import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open Matrix

variable {L L' : Type} [Field L] [Field L'] (ι : L →+* L')

structure FieldExtensionCoordinates where
  J : Type
  b : J → L'
  φ : J → L' → L
  add : ∀ j z w, φ j (z + w) = φ j z + φ j w
  smul : ∀ j c z, φ j (ι c * z) = c * φ j z
  rc : ∀ s : Finset L', ∃ S : Finset J, ∀ z ∈ s, z = ∑ j ∈ S, ι (φ j z) * b j
  one : ∃ j, φ j 1 ≠ 0

theorem nonempty_fieldExtensionCoordinates : Nonempty (FieldExtensionCoordinates ι) := by
  classical
  let _ := ι.toAlgebra
  let B := Module.Free.chooseBasis L L'
  refine ⟨⟨_, B, fun j z => B.repr z j, fun j z w => by simp, fun j c z => ?_, fun s => ?_, ?_⟩⟩
  · have : ι c * z = c • z := (Algebra.smul_def c z).symm
    rw [this]; simp
  · refine ⟨s.biUnion fun z => (B.repr z).support, fun z hz => ?_⟩
    have h1 := B.linearCombination_repr z
    rw [Finsupp.linearCombination_apply] at h1
    rw [Finsupp.sum_of_support_subset (B.repr z) (Finset.subset_biUnion_of_mem (fun z => (B.repr z).support) hz)
      (fun i a => a • B i) (fun i _ => zero_smul _ _)] at h1
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  · by_contra h
    push Not at h
    have : B.repr 1 = 0 := Finsupp.ext h
    exact one_ne_zero (B.repr.map_eq_zero_iff.1 this)

variable {ι} (C : FieldExtensionCoordinates ι)

theorem FieldExtensionCoordinates.zero (j : C.J) : C.φ j 0 = 0 := by
  have := C.add j 0 0; simp at this; exact this

theorem FieldExtensionCoordinates.sum {α : Type} (j : C.J) (s : Finset α) (f : α → L') : C.φ j (∑ a ∈ s, f a) = ∑ a ∈ s, C.φ j (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [C.zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C.add, ih]

theorem FieldExtensionCoordinates.map (j : C.J) (c : L) : C.φ j (ι c) = c * C.φ j 1 := by
  rw [← C.smul, mul_one]

def FieldExtensionCoordinates.cv (j : C.J) {n : ℕ} (x : Fin n → L') : Fin n → L := fun a => C.φ j (x a)

theorem FieldExtensionCoordinates.coordinateVector_map_mulVec (j : C.J) {m n : ℕ} (M : Matrix (Fin m) (Fin n) L) (x : Fin n → L') :
    C.cv j (M.map ι *ᵥ x) = M *ᵥ C.cv j x := by
  funext a
  simp only [FieldExtensionCoordinates.cv, mulVec, dotProduct, Matrix.map_apply]
  rw [C.sum]
  exact Finset.sum_congr rfl fun k _ => C.smul j _ _

theorem FieldExtensionCoordinates.coordinateVector_add (j : C.J) {n : ℕ} (x z : Fin n → L') : C.cv j (x + z) = C.cv j x + C.cv j z := by
  funext a; exact C.add j _ _

theorem FieldExtensionCoordinates.coordinateVector_sub (j : C.J) {n : ℕ} (x z : Fin n → L') : C.cv j (x - z) = C.cv j x - C.cv j z := by
  have := C.coordinateVector_add j (x - z) z
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem FieldExtensionCoordinates.coordinateVector_zero (j : C.J) {n : ℕ} : C.cv j (0 : Fin n → L') = 0 := by
  funext a; exact C.zero j

theorem FieldExtensionCoordinates.coordinateVector_map (j : C.J) {n : ℕ} (x : Fin n → L) : C.cv j (fun a => ι (x a)) = C.φ j 1 • x := by
  funext a; simp [FieldExtensionCoordinates.cv, C.map, mul_comm]

theorem FieldExtensionCoordinates.coordinateVector_map_smul (j : C.J) {n : ℕ} (c : L) (x : Fin n → L') : C.cv j (ι c • x) = c • C.cv j x := by
  funext a; simp [FieldExtensionCoordinates.cv, C.smul]

theorem FieldExtensionCoordinates.rec_vec {n : ℕ} (x : Fin n → L') : ∃ S : Finset C.J, x = ∑ j ∈ S, C.b j • (fun a => ι (C.cv j x a)) := by
  classical
  obtain ⟨S, hS⟩ := C.rc (Finset.univ.image x)
  refine ⟨S, funext fun a => ?_⟩
  rw [Finset.sum_apply]
  conv_lhs => rw [hS (x a) (Finset.mem_image_of_mem x (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [FieldExtensionCoordinates.cv, mul_comm]

theorem FieldExtensionCoordinates.rec_vec_of {n : ℕ} (x : Fin n → L') (S : Finset C.J) (hS : ∀ a, x a = ∑ j ∈ S, ι (C.φ j (x a)) * C.b j) :
    x = ∑ j ∈ S, C.b j • (fun a => ι (C.cv j x a)) := by
  funext a
  rw [Finset.sum_apply, hS a]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [FieldExtensionCoordinates.cv, mul_comm]

theorem map_mulVec' {m n : ℕ} (M : Matrix (Fin m) (Fin n) L) (w : Fin n → L) :
    (fun a => ι ((M *ᵥ w) a)) = M.map ι *ᵥ (fun a => ι (w a)) := by
  funext a; exact RingHom.map_mulVec ι M w a

variable {m n : ℕ} (M : Matrix (Fin m) (Fin n) L)

theorem FieldExtensionCoordinates.ker_iff (x : Fin n → L') : M.map ι *ᵥ x = 0 ↔ ∀ j, M *ᵥ C.cv j x = 0 := by
  constructor
  · intro h j; rw [← C.coordinateVector_map_mulVec, h, C.coordinateVector_zero]
  · intro h
    obtain ⟨S, hS⟩ := C.rec_vec x
    rw [hS, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mulVec_smul, ← map_mulVec', h j]
    funext a; simp

theorem FieldExtensionCoordinates.range_iff (x : Fin m → L') : x ∈ LinearMap.range (M.map ι).mulVecLin ↔
    ∀ j, C.cv j x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨w, rfl⟩ j
    exact ⟨C.cv j w, (C.coordinateVector_map_mulVec j M w).symm⟩
  · intro h
    choose w hw using h
    obtain ⟨S, hS⟩ := C.rec_vec x
    refine ⟨∑ j ∈ S, C.b j • (fun a => ι (w j a)), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum, hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, ← map_mulVec']
    simp only [Matrix.mulVecLin_apply] at hw
    rw [hw j]

include C in
theorem FieldExtensionCoordinates.range_map_iff (x : Fin m → L) : (fun a => ι (x a)) ∈ LinearMap.range (M.map ι).mulVecLin ↔
    x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := C.one
    have := (C.range_iff M _).1 h j
    rw [C.coordinateVector_map] at this
    have := Submodule.smul_mem _ (C.φ j 1)⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at this
  · rintro ⟨w, rfl⟩
    exact ⟨fun a => ι (w a), (map_mulVec' M w).symm⟩

end ArtinGaloisProofs.f6_63v
