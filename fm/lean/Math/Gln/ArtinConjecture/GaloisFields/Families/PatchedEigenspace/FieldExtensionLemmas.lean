import Gln.ArtinConjecture.GaloisFields.Families.Patching.Occurrence
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FieldExtensionEigenCoefficients

section lin
variable {K L : Type} [Field K] [Field L] (σ : K →+* L)

theorem exists_dual {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (x : Fin m → K)
    (hx : x ∉ LinearMap.range A.mulVecLin) : ∃ u : Fin m → K, vecMul u A = 0 ∧ u ⬝ᵥ x ≠ 0 := by
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨fun i => φ (Pi.single i 1), ?_, ?_⟩
  · funext j
    have h1 : φ (A.mulVecLin (Pi.single j 1)) = 0 := by
      have : φ (A.mulVecLin (Pi.single j 1)) ∈ Submodule.map φ (LinearMap.range A.mulVecLin) :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      rw [hφ] at this
      exact (Submodule.mem_bot K).1 this
    have h2 : A.mulVecLin (Pi.single j 1) = ∑ i, A i j • (Pi.single i 1 : Fin m → K) := by
      funext a
      simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [h2, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    simp only [vecMul, dotProduct, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have h3 : x = ∑ i, x i • (Pi.single i 1 : Fin m → K) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    intro h
    apply hφx
    rw [h3, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← h]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem not_mem_range_map {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (x : Fin m → K)
    (hx : x ∉ LinearMap.range A.mulVecLin) : (σ ∘ x) ∉ LinearMap.range (A.map σ).mulVecLin := by
  obtain ⟨u, hu, hux⟩ := exists_dual A x hx
  rintro ⟨z, hz⟩
  have e1 : (σ ∘ u) ⬝ᵥ (σ ∘ x) = σ (u ⬝ᵥ x) := by
    simp [dotProduct, map_sum]
  have e2 : vecMul (σ ∘ u) (A.map σ) = 0 := by
    funext j
    rw [← RingHom.map_vecMul, hu]
    simp
  have e3 : (σ ∘ u) ⬝ᵥ (σ ∘ x) = 0 := by
    rw [← hz, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, e2, zero_dotProduct]
  rw [e1] at e3
  exact hux ((map_eq_zero σ).1 e3)

theorem mem_range_map {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (x : Fin m → K)
    (hx : x ∈ LinearMap.range A.mulVecLin) : (σ ∘ x) ∈ LinearMap.range (A.map σ).mulVecLin := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨σ ∘ z, ?_⟩
  funext a
  simp only [Matrix.mulVecLin_apply, Function.comp_apply]
  rw [RingHom.map_mulVec]

theorem mulVec_map {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (x : Fin k → K) :
    (A.map σ) *ᵥ (σ ∘ x) = σ ∘ (A *ᵥ x) := by
  funext a
  simp only [Function.comp_apply]
  rw [RingHom.map_mulVec]

theorem pow_sub_map {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (s : K) (k : ℕ) :
    (A.map σ - σ s • (1 : Matrix (Fin m) (Fin m) L)) ^ k = ((A - s • 1) ^ k).map σ := by
  have : A.map σ - σ s • (1 : Matrix (Fin m) (Fin m) L) = σ.mapMatrix (A - s • 1) := by
    rw [map_sub]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this, ← map_pow]
  rfl
end lin

theorem ofRoots_coeff {R : Type} [CommRing R] (a : Multiset R) (j : ℕ) :
    (ArtinSoluble.Z.ofRoots a).coeff j = (-1) ^ j * a.esymm j := by
  induction a using Multiset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [ArtinSoluble.Z.ofRoots, Multiset.esymm]
    | succ j =>
      simp only [ArtinSoluble.Z.ofRoots, Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one, Multiset.esymm]
      rw [Multiset.powersetCard_eq_empty _ (by simp)]
      simp
  | cons α s ih =>
    have e : ArtinSoluble.Z.ofRoots (α ::ₘ s) = (1 - Polynomial.C α * Polynomial.X) * ArtinSoluble.Z.ofRoots s := by
      simp [ArtinSoluble.Z.ofRoots]
    rw [e]
    cases j with
    | zero =>
      simp [Polynomial.mul_coeff_zero, ih, Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ j =>
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        ih, ih]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_def, Multiset.prod_cons]
      rw [Multiset.sum_map_mul_left]
      ring
end ArtinGaloisProofs.FieldExtensionEigenCoefficients
