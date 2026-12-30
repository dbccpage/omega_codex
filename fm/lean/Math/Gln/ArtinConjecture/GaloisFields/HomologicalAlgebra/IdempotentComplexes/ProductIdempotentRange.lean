import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.KonigLemma
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section parts
variable {A : Type} [CommRing A] {rankAtPoint rkZ : ℕ → ℕ}

theorem map_pow' {R : Type} [CommRing R] (φ : A →+* R) {a : ℕ} (M : Matrix (Fin a) (Fin a) A) (N : ℕ) :
    (M ^ N).map φ = (M.map φ) ^ N := by
  simpa using map_pow φ.mapMatrix M N

variable {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}

theorem rangeU {R : Type} [CommRing R] (φ : A →+* R) {u e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A}
    (hu : IsCM d d u) (he : IsCM d d e) {N : ℕ} (hN0 : 0 < N) (h1 : ∀ i, (e i).map φ = (u i ^ N).map φ)
    (h2 : ∀ i, (u i ^ N).map φ * (u i ^ N).map φ = (u i ^ N).map φ) (i : ℕ) :
    LinearMap.range (cohomologyMapOfChainMap (he.map φ) i) = fittingInvertiblePart (cohomologyMapOfChainMap (hu.map φ) i) := by
  have e : cohomologyMapOfChainMap (he.map φ) i = cohomologyMapOfChainMap (hu.map φ) i ^ N := by
    rw [cohomologyMap_congr _ (isChainMap_pow_of_isChainMap (hu.map φ) N) (fun i' => by rw [h1, map_pow']), cohomologyMap_pow_eq_pow]
  have h3 : cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i ∘ₗ cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i = cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i := by
    rw [← cohomologyMap_comp₂ (isChainMap_pow_of_isChainMap (hu.map φ) N) (isChainMap_pow_of_isChainMap (hu.map φ) N)]
    exact cohomologyMap_congr _ _ (fun i' => by rw [← map_pow', h2]) i
  rw [cohomologyMap_pow_eq_pow, ← Module.End.mul_eq_comp] at h3
  rw [e, fittingInvertiblePart_of _ hN0 h3]

theorem rangeSub {R : Type} [CommRing R] (φ : A →+* R) {e f : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A}
    (he : IsCM d d e) (hf : IsCM d d f) (hfe : ∀ i, f i = 1 - e i) (hee : ∀ i, e i * e i = e i) (i : ℕ) :
    LinearMap.range (cohomologyMapOfChainMap (hf.map φ) i) = LinearMap.ker (cohomologyMapOfChainMap (he.map φ) i) := by
  have e1 : cohomologyMapOfChainMap (hf.map φ) i = LinearMap.id - cohomologyMapOfChainMap (he.map φ) i := by
    rw [cohomologyMap_congr _ (isChainMap_sub_of_isChainMap isChainMap_id (he.map φ)) (fun i' => by
      rw [hfe, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]),
      cohomologyMap_sub_eq_sub isChainMap_id (he.map φ), cohomologyMap_id]
  have idem : cohomologyMapOfChainMap (he.map φ) i ∘ₗ cohomologyMapOfChainMap (he.map φ) i = cohomologyMapOfChainMap (he.map φ) i := by
    rw [← cohomologyMap_comp₂]
    exact cohomologyMap_congr _ _ (fun i' => by rw [← Matrix.map_mul, hee]) i
  rw [e1, range_one_sub _ idem]

theorem rangeN {R : Type} [CommRing R] (φ : A →+* R) {u e f : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A}
    (hu : IsCM d d u) (he : IsCM d d e) (hf : IsCM d d f) (hfe : ∀ i, f i = 1 - e i) (hee : ∀ i, e i * e i = e i)
    {N : ℕ} (hN0 : 0 < N) (h1 : ∀ i, (e i).map φ = (u i ^ N).map φ)
    (h2 : ∀ i, (u i ^ N).map φ * (u i ^ N).map φ = (u i ^ N).map φ) (i : ℕ) :
    LinearMap.range (cohomologyMapOfChainMap (hf.map φ) i) = fittingNilpotentPart (cohomologyMapOfChainMap (hu.map φ) i) := by
  rw [rangeSub φ he hf hfe hee i]
  have e : cohomologyMapOfChainMap (he.map φ) i = cohomologyMapOfChainMap (hu.map φ) i ^ N := by
    rw [cohomologyMap_congr _ (isChainMap_pow_of_isChainMap (hu.map φ) N) (fun i' => by rw [h1, map_pow']), cohomologyMap_pow_eq_pow]
  have h3 : cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i ∘ₗ cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i = cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap (hu.map φ) N) i := by
    rw [← cohomologyMap_comp₂ (isChainMap_pow_of_isChainMap (hu.map φ) N) (isChainMap_pow_of_isChainMap (hu.map φ) N)]
    exact cohomologyMap_congr _ _ (fun i' => by rw [← map_pow', h2]) i
  rw [cohomologyMap_pow_eq_pow, ← Module.End.mul_eq_comp] at h3
  rw [e, fittingNilpotentPart_of _ hN0 h3]

theorem gen_range {X : Type} {n : ℕ} (σ : Fin n → X) (hσ : Function.Surjective σ)
    (p : X → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (hp : ∀ x, IsCM d d (p x)) (hpp : ∀ x i, p x i * p x i = p x i)
    (Hpp : ∀ x y, CommuteUpToHomotopy d (p x) (p y)) {E : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hE : IsCM d d E)
    (hEP : MatrixFamiliesHomotopic d d E (PartialIdempotentProduct σ p n)) {S : Type} [CommRing S] (φ : A →+* S) (i : ℕ) (v : MatrixComplexCohomology (fun i => (d i).map φ) i) :
    v ∈ LinearMap.range (cohomologyMapOfChainMap (hE.map φ) i) ↔ ∀ x, v ∈ LinearMap.range (cohomologyMapOfChainMap ((hp x).map φ) i) := by
  have hpφ : ∀ x, IsCM (fun i => (d i).map φ) (fun i => (d i).map φ) (fun i => (p x i).map φ) :=
    fun x => (hp x).map φ
  have hppφ : ∀ x i, (p x i).map φ * (p x i).map φ = (p x i).map φ := fun x i => by
    rw [← Matrix.map_mul, hpp]
  have Hppφ : ∀ x y, CommuteUpToHomotopy (fun i => (d i).map φ) (fun i => (p x i).map φ) (fun i => (p y i).map φ) :=
    fun x y => matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ (Hpp x y) φ) (fun i => Matrix.map_mul) (fun i => Matrix.map_mul)
  have e1 : cohomologyMapOfChainMap (hE.map φ) i = cohomologyMapOfChainMap ((isCM_Qp (σ := σ) hp n).map φ) i :=
    hmapF_eq_of_homotopic₂ _ _ (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ hEP φ) i
  have e2 : cohomologyMapOfChainMap ((isCM_Qp (σ := σ) hp n).map φ) i = cohomologyMapOfChainMap (isCM_Qp (σ := σ) hpφ n) i :=
    cohomologyMap_congr _ _ (fun i => partialIdempotentProduct_map φ n i) i
  rw [e1, e2, mem_range_hmapF_Qp hpφ hppφ Hppφ i n v]
  constructor
  · intro h x
    obtain ⟨j, rfl⟩ := hσ x
    exact h j.1 j.2 j.2
  · intro h j hj _
    exact h _

end parts
end ArtinGaloisProofs.IdempotentComplexCone
