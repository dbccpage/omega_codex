import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.ProductIdempotentRange
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section good
variable {A : Type} [CommRing A] {rankAtPoint rkZ : ℕ → ℕ} {τ : Type}
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
  (E : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) A) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)

def Good {R : Type} [CommRing R] (φ : A →+* R) (g : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R)
    (gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) R) : Prop :=
  IsCM (fun i => (dY i).map φ) (fun i => (dZ i).map φ) g ∧
  IsCM (fun i => (dZ i).map φ) (fun i => (dY i).map φ) gb ∧
  MatrixFamiliesHomotopic (fun i => (dY i).map φ) (fun i => (dY i).map φ) (fun _ => 1) (fun i => gb i * g i) ∧
  MatrixFamiliesHomotopic (fun i => (dZ i).map φ) (fun i => (dZ i).map φ) (fun i => g i * gb i) (fun i => (E i).map φ) ∧
  ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map φ) (fun i => (dZ i).map φ)
    (fun i => g i * (tY t i).map φ) (fun i => (tZ t i).map φ * g i)

variable {dY dZ E tY tZ}

theorem good_comp {R S : Type} [CommRing R] [CommRing S] (φ : A →+* R) (ψ : R →+* S)
    {g : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} {gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) R}
    (h : Good dY dZ E tY tZ φ g gb) :
    Good dY dZ E tY tZ (ψ.comp φ) (fun i => (g i).map ψ) (fun i => (gb i).map ψ) := by
  have ef : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) A), (M.map φ).map ψ = M.map (ψ.comp φ) := fun M => matrix_map_map_ringHom φ ψ M
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨cm_d (h1.map _) (fun i => ef _) (fun i => ef _) (fun i => rfl),
    cm_d (h2.map _) (fun i => ef _) (fun i => ef _) (fun i => rfl), ?_, ?_, fun t => ?_⟩
  · exact matrixFamiliesHomotopic_congr_differential (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ h3 _) (fun i => Matrix.map_one _ (map_zero _) (map_one _))
      (fun i => Matrix.map_mul)) (fun i => ef _) (fun i => ef _)
  · exact matrixFamiliesHomotopic_congr_differential (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ h4 _) (fun i => Matrix.map_mul) (fun i => ef _))
      (fun i => ef _) (fun i => ef _)
  · exact matrixFamiliesHomotopic_congr_differential (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ (h5 t) _) (fun i => by rw [Matrix.map_mul, ef])
      (fun i => by rw [Matrix.map_mul, ef])) (fun i => ef _) (fun i => ef _)

set_option maxHeartbeats 800000 in
theorem good_level {R : Type} [CommRing R] (φ : A →+* R) (hdY : ∀ i, dY (i + 1) * dY i = 0)
    (hdZ : ∀ i, dZ (i + 1) * dZ i = 0) (hE : IsCM dZ dZ E) (hEE : ∀ i, E i * E i = E i)
    (HtE : ∀ t, CommuteUpToHomotopy dZ (tZ t) E) (m0 : ℕ) (hm0 : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R) (hF : IsCM (fun i => (dY i).map φ) (fun i => (dZ i).map φ) F)
    (hinj : ∀ i, Function.Injective (cohomologyMapOfChainMap hF i))
    (hrng : ∀ i, LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (cohomologyMapOfChainMap (hE.map φ) i))
    (htF : ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map φ) (fun i => (dZ i).map φ) (fun i => F i * (tY t i).map φ)
      (fun i => (tZ t i).map φ * F i)) :
    ∃ g gb, Good dY dZ E tY tZ φ g gb := by
  have hEm := hE.map φ
  have hEEm : ∀ i, (E i).map φ * (E i).map φ = (E i).map φ := fun i => by rw [← Matrix.map_mul, hEE]
  have hdYm : ∀ i, (dY (i + 1)).map φ * (dY i).map φ = 0 :=
    fun i => by rw [← Matrix.map_mul, hdY, Matrix.map_zero _ (map_zero _)]
  have hdZm : ∀ i, (dZ (i + 1)).map φ * (dZ i).map φ = 0 :=
    fun i => by rw [← Matrix.map_mul, hdZ, Matrix.map_zero _ (map_zero _)]
  obtain ⟨Gb, hGb, H1, H2⟩ := level2 hdYm hdZm hF hEm hEEm m0 hm0 hinj hrng
  refine ⟨fun i => (E i).map φ * F i, Gb, isChainMap_comp hEm hF, hGb, H1, H2, fun t => ?_⟩
  have s1 := matrixFamiliesHomotopic_mul_left hEm (htF t)
  have HtEm : MatrixFamiliesHomotopic (fun i => (dZ i).map φ) (fun i => (dZ i).map φ)
      (fun i => (E i).map φ * (tZ t i).map φ) (fun i => (tZ t i).map φ * (E i).map φ) :=
    matrixFamiliesHomotopic_symm (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ (HtE t) φ) (fun i => Matrix.map_mul) (fun i => Matrix.map_mul))
  have s2 := matrixFamiliesHomotopic_mul_right hF HtEm
  exact matrixFamiliesHomotopic_trans (matrixFamiliesHomotopic_congr s1 (fun i => (Matrix.mul_assoc _ _ _).symm) (fun i => (Matrix.mul_assoc _ _ _).symm))
    (matrixFamiliesHomotopic_congr s2 (fun i => rfl) (fun i => Matrix.mul_assoc _ _ _))

set_option maxHeartbeats 800000 in
theorem good_A (I : ℕ → Ideal A) (hmono : ∀ m, I (m + 1) ≤ I m) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0) (m0 : ℕ) (hm0 : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A) (Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) A)
    (hw : ∀ m, Good dY dZ E tY tZ (Ideal.Quotient.mk (I m)) (fun i => (G i).map (Ideal.Quotient.mk (I m)))
      (fun i => (Gb i).map (Ideal.Quotient.mk (I m)))) :
    IsCM dY dZ G ∧ IsCM dZ dY Gb ∧ MatrixFamiliesHomotopic dY dY (fun _ => 1) (fun i => Gb i * G i) ∧
      MatrixFamiliesHomotopic dZ dZ (fun i => G i * Gb i) E := by
  refine ⟨fun i => ArtinGaloisProofs.CompleteRingCompactness.eq_of_map I hsep (fun m => by
      rw [Matrix.map_mul, Matrix.map_mul]; exact (hw m).1 i),
    fun i => ArtinGaloisProofs.CompleteRingCompactness.eq_of_map I hsep (fun m => by
      rw [Matrix.map_mul, Matrix.map_mul]; exact (hw m).2.1 i), ?_, ?_⟩
  · exact ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_of_forall_quotient₂ I hmono hfin hcomp hsep m0 (fun i hi => ⟨(hm0 i hi).1, (hm0 i hi).1⟩) dY dY _ _
      (fun m => matrixFamiliesHomotopic_congr (hw m).2.2.1 (fun i => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
        (fun i => Matrix.map_mul.symm))
  · exact ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_of_forall_quotient₂ I hmono hfin hcomp hsep m0 (fun i hi => ⟨(hm0 i hi).2, (hm0 i hi).2⟩) dZ dZ _ _
      (fun m => matrixFamiliesHomotopic_congr (hw m).2.2.2.1 (fun i => Matrix.map_mul.symm) (fun i => rfl))

theorem good_Q {R : Type} [CommRing R] (φ : A →+* R) {G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A}
    {Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) A} (hG : IsCM dY dZ G) (hGb : IsCM dZ dY Gb) (hE : IsCM dZ dZ E)
    (HGb : MatrixFamiliesHomotopic dY dY (fun _ => 1) (fun i => Gb i * G i)) (HGG : MatrixFamiliesHomotopic dZ dZ (fun i => G i * Gb i) E) (i : ℕ) :
    Function.Injective (cohomologyMapOfChainMap (hG.map φ) i) ∧
      LinearMap.range (cohomologyMapOfChainMap (hG.map φ) i) = LinearMap.range (cohomologyMapOfChainMap (hE.map φ) i) := by
  have hGQ := hG.map φ
  have hGbQ := hGb.map φ
  have c1 : cohomologyMapOfChainMap hGbQ i ∘ₗ cohomologyMapOfChainMap hGQ i = LinearMap.id := by
    rw [← cohomologyMap_comp₂, hmapF_eq_of_homotopic₂ _ isChainMap_id (matrixFamiliesHomotopic_symm (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ HGb φ)
      (fun i => Matrix.map_one _ (map_zero _) (map_one _)) (fun i => Matrix.map_mul))) i, cohomologyMap_id]
  have c2 : cohomologyMapOfChainMap hGQ i ∘ₗ cohomologyMapOfChainMap hGbQ i = cohomologyMapOfChainMap (hE.map φ) i := by
    rw [← cohomologyMap_comp₂, hmapF_eq_of_homotopic₂ _ _ (matrixFamiliesHomotopic_congr (ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ HGG φ) (fun i => Matrix.map_mul)
      (fun i => rfl)) i]
  refine ⟨fun a b h => ?_, ?_⟩
  · have := congrArg (cohomologyMapOfChainMap hGbQ i) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, c1, LinearMap.id_apply, LinearMap.id_apply] at this
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    refine ⟨cohomologyMapOfChainMap hGQ i w, ?_⟩
    rw [← c2, LinearMap.comp_apply, ← LinearMap.comp_apply (cohomologyMapOfChainMap hGbQ i), c1, LinearMap.id_apply]
  · rintro v ⟨w, rfl⟩
    exact ⟨cohomologyMapOfChainMap hGbQ i w, by rw [← c2, LinearMap.comp_apply]⟩

end good
end ArtinGaloisProofs.IdempotentComplexCone
