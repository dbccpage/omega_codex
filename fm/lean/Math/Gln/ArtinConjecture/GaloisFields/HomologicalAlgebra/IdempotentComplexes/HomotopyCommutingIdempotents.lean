import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.HomotopyInverseMatrices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section prod
variable {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

def CommuteUpToHomotopy (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : Prop :=
  MatrixFamiliesHomotopic d d (fun i => a i * b i) (fun i => b i * a i)

theorem cohomologyMap_congr {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hF : IsCM d d F) (hG : IsCM d d G)
    (h : ∀ i, F i = G i) (i : ℕ) : cohomologyMapOfChainMap hF i = cohomologyMapOfChainMap hG i := by
  have e : F = G := funext h
  subst e; rfl

theorem hc_symm {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (H : CommuteUpToHomotopy d a b) : CommuteUpToHomotopy d b a := matrixFamiliesHomotopic_symm H

theorem hc_mul {a b c : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hb : IsCM d d b) (hc : IsCM d d c)
    (Hb : CommuteUpToHomotopy d a b) (Hc : CommuteUpToHomotopy d a c) : CommuteUpToHomotopy d a (fun i => b i * c i) := by
  have s1 := matrixFamiliesHomotopic_mul_right hc Hb
  have s2 := matrixFamiliesHomotopic_mul_left hb Hc
  have t1 := matrixFamiliesHomotopic_congr s1 (fun i => Matrix.mul_assoc _ _ _) (fun i => Matrix.mul_assoc _ _ _)
  have t2 := matrixFamiliesHomotopic_congr s2 (fun i => rfl) (fun i => (Matrix.mul_assoc _ _ _).symm)
  exact matrixFamiliesHomotopic_trans t1 t2

theorem hc_one (a : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : CommuteUpToHomotopy d a (fun _ => 1) :=
  matrixFamiliesHomotopic_of_eq (fun i => by simp)

theorem isChainMap_pow_of_isChainMap {b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hb : IsCM d d b) :
    ∀ N, IsCM d d (fun i => b i ^ N)
  | 0 => fun i => by simp only [pow_zero]; exact isChainMap_id i
  | N + 1 => by
    have := isChainMap_comp (isChainMap_pow_of_isChainMap hb N) hb
    intro i; have e := this i; simp only [pow_succ]; exact e

theorem hc_pow {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hb : IsCM d d b) (H : CommuteUpToHomotopy d a b) (N : ℕ) :
    CommuteUpToHomotopy d a (fun i => b i ^ N) := by
  induction N with
  | zero => exact matrixFamiliesHomotopic_congr (hc_one a) (fun i => by simp) (fun i => by simp)
  | succ N ih =>
    have := hc_mul (isChainMap_pow_of_isChainMap hb N) hb ih H
    exact matrixFamiliesHomotopic_congr this (fun i => by simp only [pow_succ]) (fun i => by simp only [pow_succ])

theorem hc_one_sub {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (H : CommuteUpToHomotopy d a b) :
    CommuteUpToHomotopy d a (fun i => 1 - b i) := by
  have := matrixFamiliesHomotopic_sub (matrixFamiliesHomotopic_refl (dY := d) (dZ := d) a) H
  exact matrixFamiliesHomotopic_congr this (fun i => by simp [Matrix.mul_sub]) (fun i => by simp [Matrix.sub_mul])

variable {X : Type} {n : ℕ} (σ : Fin n → X) (p : X → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R)

def PartialIdempotentProduct : ℕ → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R
  | 0 => fun _ => 1
  | k + 1 => if h : k < n then fun i => p (σ ⟨k, h⟩) i * PartialIdempotentProduct k i else PartialIdempotentProduct k

theorem Qp_succ_of_lt (k : ℕ) (h : k < n) : PartialIdempotentProduct σ p (k + 1) = fun i => p (σ ⟨k, h⟩) i * PartialIdempotentProduct σ p k i := by
  simp [PartialIdempotentProduct, h]

theorem Qp_succ_of_not_lt (k : ℕ) (h : ¬ k < n) : PartialIdempotentProduct σ p (k + 1) = PartialIdempotentProduct σ p k := by
  simp [PartialIdempotentProduct, h]

variable {σ p}

theorem isCM_Qp (hp : ∀ x, IsCM d d (p x)) : ∀ k, IsCM d d (PartialIdempotentProduct σ p k)
  | 0 => isChainMap_id
  | k + 1 => by
    by_cases h : k < n
    · rw [Qp_succ_of_lt σ p k h]; exact isChainMap_comp (hp _) (isCM_Qp hp k)
    · rw [Qp_succ_of_not_lt σ p k h]; exact isCM_Qp hp k

theorem HC_Qp {a : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hp : ∀ x, IsCM d d (p x)) (H : ∀ x, CommuteUpToHomotopy d a (p x)) :
    ∀ k, CommuteUpToHomotopy d a (PartialIdempotentProduct σ p k)
  | 0 => hc_one a
  | k + 1 => by
    by_cases h : k < n
    · rw [Qp_succ_of_lt σ p k h]; exact hc_mul (hp _) (isCM_Qp hp k) (H _) (HC_Qp hp H k)
    · rw [Qp_succ_of_not_lt σ p k h]; exact HC_Qp hp H k

theorem Qp_mul_self_homotopic (hp : ∀ x, IsCM d d (p x)) (hpp : ∀ x i, p x i * p x i = p x i) (H : ∀ x y, CommuteUpToHomotopy d (p x) (p y)) :
    ∀ k, MatrixFamiliesHomotopic d d (fun i => PartialIdempotentProduct σ p k i * PartialIdempotentProduct σ p k i) (PartialIdempotentProduct σ p k)
  | 0 => matrixFamiliesHomotopic_of_eq (fun i => by simp [PartialIdempotentProduct])
  | k + 1 => by
    by_cases h : k < n
    · rw [Qp_succ_of_lt σ p k h]
      set f := p (σ ⟨k, h⟩)
      set Q := PartialIdempotentProduct σ p k
      have hf : IsCM d d f := hp _
      have hQ : IsCM d d Q := isCM_Qp hp k
      have hfQ : CommuteUpToHomotopy d f Q := HC_Qp hp (fun y => H _ y) k
      have s1 := matrixFamiliesHomotopic_mul_right hQ (matrixFamiliesHomotopic_mul_left hf (hc_symm hfQ))
      have t1 : MatrixFamiliesHomotopic d d (fun i => f i * Q i * (f i * Q i)) (fun i => f i * (Q i * Q i)) :=
        matrixFamiliesHomotopic_congr s1 (fun i => by simp only [Matrix.mul_assoc])
          (fun i => by rw [← Matrix.mul_assoc (f i), hpp, Matrix.mul_assoc])
      have t2 := matrixFamiliesHomotopic_mul_left hf (Qp_mul_self_homotopic hp hpp H k)
      exact matrixFamiliesHomotopic_trans t1 t2
    · rw [Qp_succ_of_not_lt σ p k h]; exact Qp_mul_self_homotopic hp hpp H k

theorem pow_of_idem {Q : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hQ : IsCM d d Q)
    (H : MatrixFamiliesHomotopic d d (fun i => Q i * Q i) Q) : ∀ N, 0 < N → MatrixFamiliesHomotopic d d (fun i => Q i ^ N) Q
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => matrixFamiliesHomotopic_of_eq (fun i => pow_one _)
  | N + 2, _ => by
    have ih := pow_of_idem hQ H (N + 1) (Nat.succ_pos N)
    have s := matrixFamiliesHomotopic_mul_right hQ ih
    exact matrixFamiliesHomotopic_trans (matrixFamiliesHomotopic_congr s (fun i => (pow_succ _ _).symm) (fun i => rfl)) H

theorem partialIdempotentProduct_map {S : Type} [CommRing S] (φ : R →+* S) (k : ℕ) (i : ℕ) :
    (PartialIdempotentProduct σ p k i).map φ = PartialIdempotentProduct σ (fun x i => (p x i).map φ) k i := by
  induction k with
  | zero => simp [PartialIdempotentProduct, Matrix.map_one]
  | succ k ih =>
    by_cases h : k < n
    · rw [Qp_succ_of_lt σ p k h, Qp_succ_of_lt σ _ k h]; simp only; rw [Matrix.map_mul, ih]
    · rw [Qp_succ_of_not_lt σ p k h, Qp_succ_of_not_lt σ _ k h, ih]

theorem range_comp_idem {V : Type} [AddCommGroup V] [Module R V] (S T : V →ₗ[R] V) (hS : S ∘ₗ S = S)
    (hT : T ∘ₗ T = T) (hST : S ∘ₗ T = T ∘ₗ S) : LinearMap.range (S ∘ₗ T) = LinearMap.range S ⊓ LinearMap.range T := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨T w, rfl⟩, ⟨S w, ?_⟩⟩
    rw [← LinearMap.comp_apply, ← hST]
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    refine ⟨S a, ?_⟩
    have hT' : T (S a) = S a := by rw [← hb, ← LinearMap.comp_apply, hT]
    rw [LinearMap.comp_apply, hT', ← LinearMap.comp_apply, hS]

theorem mem_range_hmapF_Qp (hp : ∀ x, IsCM d d (p x)) (hpp : ∀ x i, p x i * p x i = p x i) (H : ∀ x y, CommuteUpToHomotopy d (p x) (p y))
    (i : ℕ) : ∀ k (v : MatrixComplexCohomology d i), v ∈ LinearMap.range (cohomologyMapOfChainMap (isCM_Qp (σ := σ) hp k) i) ↔
      ∀ j (hj : j < n), j < k → v ∈ LinearMap.range (cohomologyMapOfChainMap (hp (σ ⟨j, hj⟩)) i)
  | 0, v => by
    have e : cohomologyMapOfChainMap (isCM_Qp (σ := σ) hp 0) i = LinearMap.id := by
      rw [cohomologyMap_congr (isCM_Qp hp 0) isChainMap_id (fun _ => rfl)]; exact cohomologyMap_id i
    rw [e]; simp
  | k + 1, v => by
    by_cases h : k < n
    · have hQ := isCM_Qp (σ := σ) hp k
      have e : cohomologyMapOfChainMap (isCM_Qp (σ := σ) hp (k + 1)) i = cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i ∘ₗ cohomologyMapOfChainMap hQ i := by
        rw [cohomologyMap_congr (isCM_Qp hp (k + 1)) (isChainMap_comp (hp _) hQ) (fun i' => by rw [Qp_succ_of_lt σ p k h]),
          cohomologyMap_comp₂]
      have hS : cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i ∘ₗ cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i = cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i := by
        rw [← cohomologyMap_comp₂]; exact cohomologyMap_congr _ _ (fun i' => hpp _ i') i
      have hT : cohomologyMapOfChainMap hQ i ∘ₗ cohomologyMapOfChainMap hQ i = cohomologyMapOfChainMap hQ i := by
        rw [← cohomologyMap_comp₂]; exact hmapF_eq_of_homotopic₂ _ _ (Qp_mul_self_homotopic hp hpp H k) i
      have hST : cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i ∘ₗ cohomologyMapOfChainMap hQ i = cohomologyMapOfChainMap hQ i ∘ₗ cohomologyMapOfChainMap (hp (σ ⟨k, h⟩)) i := by
        rw [← cohomologyMap_comp₂, ← cohomologyMap_comp₂]
        exact hmapF_eq_of_homotopic₂ _ _ (HC_Qp hp (fun y => H _ y) k) i
      rw [e, range_comp_idem _ _ hS hT hST, Submodule.mem_inf, mem_range_hmapF_Qp hp hpp H i k v]
      constructor
      · rintro ⟨h1, h2⟩ j hj hjk
        by_cases hjk' : j = k
        · subst hjk'; exact h1
        · exact h2 j hj (by omega)
      · intro h2
        exact ⟨h2 k h (by omega), fun j hj hjk => h2 j hj (by omega)⟩
    · have e : cohomologyMapOfChainMap (isCM_Qp (σ := σ) hp (k + 1)) i = cohomologyMapOfChainMap (isCM_Qp (σ := σ) hp k) i :=
        cohomologyMap_congr _ _ (fun i' => by rw [Qp_succ_of_not_lt σ p k h]) i
      rw [e, mem_range_hmapF_Qp hp hpp H i k v]
      constructor
      · intro h2 j hj _; exact h2 j hj (by omega)
      · intro h2 j hj _; exact h2 j hj (by omega)

end prod
end ArtinGaloisProofs.IdempotentComplexCone
