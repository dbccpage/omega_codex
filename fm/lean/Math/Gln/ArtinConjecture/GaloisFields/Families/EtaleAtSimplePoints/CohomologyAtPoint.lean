import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.FieldExtensionCoordinates
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open Matrix

structure Dat (L : Type) [Field L] (T H : Type) (rk : ℕ → ℕ) where
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) L
  op : T → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L
  ev : T → L
  hY : H → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L

variable {L L' : Type} [Field L] [Field L'] {T H : Type} {rk : ℕ → ℕ}

namespace Dat
variable (D : Dat L T H rk)
def B : ∀ i, Submodule L (Fin (rk i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (D.d i).mulVecLin
def Z (i : ℕ) : Submodule L (Fin (rk i) → L) := LinearMap.ker (D.d i).mulVecLin
def GeneralizedEigenvectorCycles (i : ℕ) : Set (Fin (rk i) → L) :=
  {x | x ∈ D.Z i ∧ ∀ t, ∃ k : ℕ, (D.op t i - D.ev t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ D.B i}
def EigensystemOccursInDegree (i : ℕ) : Prop := ∃ x ∈ D.GeneralizedEigenvectorCycles i, x ∉ D.B i
def Simple (β : ℕ) : Prop := (∀ i < β, ¬ D.EigensystemOccursInDegree i) ∧ D.EigensystemOccursInDegree β ∧
  ∀ f : Module.End L (Fin (rk β) → L), (∀ x ∈ D.GeneralizedEigenvectorCycles β, f x ∈ D.GeneralizedEigenvectorCycles β) → (∀ x ∈ D.B β, f x ∈ D.B β) →
    ∃ m ∈ Submodule.span L (Set.range fun h : H => D.hY h β), ∀ x ∈ D.GeneralizedEigenvectorCycles β, m *ᵥ x - f x ∈ D.B β
def map (ι : L →+* L') : Dat L' T H rk where
  d i := (D.d i).map ι
  op t i := (D.op t i).map ι
  ev t := ι (D.ev t)
  hY h i := (D.hY h i).map ι
def Pres (i : ℕ) : Prop := ∀ t (x : Fin (rk i) → L), x ∈ D.B i → (D.op t i - D.ev t • (1 : Matrix _ _ L)) *ᵥ x ∈ D.B i
end Dat

theorem map_pow' (ι : L →+* L') {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (k : ℕ) : (M.map ι) ^ k = (M ^ k).map ι := by
  have := map_pow ι.mapMatrix M k
  simpa using this.symm

variable {ι : L →+* L'} (C : FieldExtensionCoordinates ι) (D : Dat L T H rk)

theorem N_map (t : T) (i : ℕ) (k : ℕ) :
    ((D.map ι).op t i - (D.map ι).ev t • (1 : Matrix _ _ L')) ^ k =
      ((D.op t i - D.ev t • (1 : Matrix _ _ L)) ^ k).map ι := by
  have : (D.map ι).op t i - (D.map ι).ev t • (1 : Matrix _ _ L') = (D.op t i - D.ev t • (1 : Matrix _ _ L)).map ι := by
    ext a b
    simp only [Dat.map, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this, map_pow']
theorem B_iff (i : ℕ) (x : Fin (rk i) → L') : x ∈ (D.map ι).B i ↔ ∀ j, C.cv j x ∈ D.B i := by
  cases i with
  | zero =>
    simp only [Dat.B, Submodule.mem_bot]
    constructor
    · rintro rfl j; exact C.coordinateVector_zero j
    · intro h
      obtain ⟨S, hS⟩ := C.rec_vec x
      rw [hS]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h j]; funext a; simp only [Pi.smul_apply, Pi.zero_apply, map_zero, smul_zero]
  | succ i => exact C.range_iff (D.d i) x

include C in
theorem B_map_iff (i : ℕ) (x : Fin (rk i) → L) : (fun a => ι (x a)) ∈ (D.map ι).B i ↔ x ∈ D.B i := by
  cases i with
  | zero =>
    simp only [Dat.B, Submodule.mem_bot]
    constructor
    · intro h; funext a
      have := congrFun h a
      simp only [Pi.zero_apply] at this
      exact ι.injective (this.trans (map_zero ι).symm)
    · rintro rfl; funext a; exact map_zero ι
  | succ i => exact C.range_map_iff (D.d i) x

theorem Z_iff (i : ℕ) (x : Fin (rk i) → L') : x ∈ (D.map ι).Z i ↔ ∀ j, C.cv j x ∈ D.Z i := by
  simp only [Dat.Z, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact C.ker_iff (D.d i) x

theorem Z_map_iff (i : ℕ) (x : Fin (rk i) → L) : (fun a => ι (x a)) ∈ (D.map ι).Z i ↔ x ∈ D.Z i := by
  simp only [Dat.Z, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  show (D.d i).map ι *ᵥ (fun a => ι (x a)) = 0 ↔ _
  rw [← map_mulVec']
  constructor
  · intro h; funext a; exact ι.injective (by simpa using congrFun h a)
  · intro h; rw [h]; funext a; simp

theorem coordinateVector_mem_genEigenvectors {i : ℕ} {x : Fin (rk i) → L'} (hx : x ∈ (D.map ι).GeneralizedEigenvectorCycles i) (j : C.J) : C.cv j x ∈ D.GeneralizedEigenvectorCycles i := by
  refine ⟨(Z_iff C D i x).1 hx.1 j, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  refine ⟨k, ?_⟩
  rw [N_map] at hk
  have := (B_iff C D i _).1 hk j
  rwa [C.coordinateVector_map_mulVec] at this

include C in
theorem GE_map {i : ℕ} {x : Fin (rk i) → L} (hx : x ∈ D.GeneralizedEigenvectorCycles i) : (fun a => ι (x a)) ∈ (D.map ι).GeneralizedEigenvectorCycles i := by
  refine ⟨(Z_map_iff D i x).2 hx.1, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  refine ⟨k, ?_⟩
  rw [N_map, ← map_mulVec']
  exact (B_map_iff C D i _).2 hk

include C in
theorem occurs_map_iff_occurs (i : ℕ) : (D.map ι).EigensystemOccursInDegree i ↔ D.EigensystemOccursInDegree i := by
  constructor
  · rintro ⟨x, hx, hn⟩
    by_contra h
    refine hn ((B_iff C D i x).2 fun j => ?_)
    by_contra hj
    exact h ⟨_, coordinateVector_mem_genEigenvectors C D hx j, hj⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨_, GE_map C D hx, fun h => hn ((B_map_iff C D i x).1 h)⟩

theorem sum_mem_B {i : ℕ} (S : Finset C.J) (w : C.J → Fin (rk i) → L) (hw : ∀ j ∈ S, w j ∈ D.B i) :
    ∑ j ∈ S, C.b j • (fun a => ι (w j a)) ∈ (D.map ι).B i :=
  Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ((B_map_iff C D i _).2 (hw j hj))

theorem pow_pres {i : ℕ} (hp : D.Pres i) (t : T) (k : ℕ) {x : Fin (rk i) → L} (hx : x ∈ D.B i) :
    (D.op t i - D.ev t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ D.B i := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hp t _ ih

theorem mem_genEigenvectors_of_coordinateVector {i : ℕ} (hp : D.Pres i) {x : Fin (rk i) → L'} (h : ∀ j, C.cv j x ∈ D.GeneralizedEigenvectorCycles i) : x ∈ (D.map ι).GeneralizedEigenvectorCycles i := by
  refine ⟨(Z_iff C D i x).2 fun j => (h j).1, fun t => ?_⟩
  obtain ⟨S, hS⟩ := C.rec_vec x
  choose k hk using fun j => (h j).2 t
  refine ⟨∑ j ∈ S, k j, ?_⟩
  rw [N_map, hS, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [Matrix.mulVec_smul, ← map_mulVec']
  refine Submodule.smul_mem _ _ ((B_map_iff C D i _).2 ?_)
  have hle : k j ≤ ∑ j ∈ S, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  rw [← Nat.sub_add_cancel hle, pow_add, ← Matrix.mulVec_mulVec]
  exact pow_pres D hp t _ (hk j)

end ArtinGaloisProofs.f6_63v
