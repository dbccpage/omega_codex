import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.MatrixComplexes
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.AdicCompactness
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam

variable {A : Type} [CommRing A] {rankAtPoint rkZ : ℕ → ℕ}

def hOf (m0 : ℕ) (w : (Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint (i.1 + 1))) → A) :
    ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint (i + 1))) A := fun i =>
  if hi : i < m0 + 1 then Matrix.of fun a b => w ⟨⟨i, hi⟩, (a, b)⟩ else 0

def HomotopyEquationsAlong {R : Type} [CommRing R] (φ : A →+* R) (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A)
    (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (P Q : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A)
    (h : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint (i + 1))) A) : Prop :=
  (P 0).map φ - (Q 0).map φ = (h 0).map φ * (dY 0).map φ ∧
    ∀ i, (P (i + 1)).map φ - (Q (i + 1)).map φ = (dZ i).map φ * (h i).map φ + (h (i + 1)).map φ * (dY (i + 1)).map φ

theorem HomotopyEquationsAlong.comp {R R' : Type} [CommRing R] [CommRing R'] {φ : A →+* R}
    {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A}
    {P Q : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A} {h : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint (i + 1))) A}
    (H : HomotopyEquationsAlong φ dY dZ P Q h) (ψ : R →+* R') : HomotopyEquationsAlong (ψ.comp φ) dY dZ P Q h := by
  have e : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) A), M.map (ψ.comp φ) = (M.map φ).map ψ := fun M => by
    rw [Matrix.map_map]; rfl
  refine ⟨?_, fun i => ?_⟩
  · have := congrArg (fun M => M.map ψ) H.1
    simpa only [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, e] using this
  · have := congrArg (fun M => M.map ψ) (H.2 i)
    simpa only [Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), Matrix.map_mul, e] using this

theorem eq_of_map (I : ℕ → Ideal A) (hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0) {a b : ℕ}
    {M N : Matrix (Fin a) (Fin b) A} (h : ∀ m, M.map (Ideal.Quotient.mk (I m)) = N.map (Ideal.Quotient.mk (I m))) :
    M = N := by
  ext x y
  rw [← sub_eq_zero]
  exact hsep _ fun m => Ideal.Quotient.eq.mp (congrFun (congrFun (h m) x) y)

theorem matrixFamiliesHomotopic_of_forall_quotient₂ (I : ℕ → Ideal A) (hmono : ∀ m, I (m + 1) ≤ I m) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0) (m0 : ℕ) (hrk : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
    (P Q : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A)
    (H : ∀ m, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => (P i).map (Ideal.Quotient.mk (I m))) (fun i => (Q i).map (Ideal.Quotient.mk (I m)))) :
    MatrixFamiliesHomotopic dY dZ P Q := by
  let S : ℕ → Set ((Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint (i.1 + 1))) → A) := fun m =>
    {w | HomotopyEquationsAlong (Ideal.Quotient.mk (I m)) dY dZ P Q (hOf m0 w)}
  have hz : ∀ i, m0 + 1 ≤ i → ∀ {R : Type} [CommRing R] (M M' : Matrix (Fin (rkZ i)) (Fin (rankAtPoint (i + 1))) R),
      M = M' := fun i hi R _ M M' => by
    ext a
    have h2 : rkZ i = 0 := (hrk i (by omega)).2
    have := a.isLt
    exact (by omega : False).elim
  have hmap : ∀ m (w w' : (Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint (i.1 + 1))) → A),
      (∀ k, w' k - w k ∈ I m) → ∀ i,
      (hOf (rankAtPoint := rankAtPoint) (rkZ := rkZ) m0 w' i).map (Ideal.Quotient.mk (I m)) =
        (hOf (rankAtPoint := rankAtPoint) (rkZ := rkZ) m0 w i).map (Ideal.Quotient.mk (I m)) := by
    intro m w w' hw i
    by_cases hi : i < m0 + 1
    · ext a b
      simp only [hOf, hi, dif_pos, Matrix.map_apply, Matrix.of_apply]
      exact Ideal.Quotient.eq.mpr (hw _)
    · exact hz i (by omega) _ _
  obtain ⟨w, hw⟩ := lim_pt I hmono hfin hcomp S
    (fun m w w' hw' hk => by
      simp only [S, Set.mem_ofPred_eq, HomotopyEquationsAlong] at hw' ⊢
      simp only [hmap m w w' hk]
      exact hw')
    (fun m w hw' => by
      have := HomotopyEquationsAlong.comp hw' (Ideal.Quotient.factor (hmono m))
      rwa [Ideal.Quotient.factor_comp_mk] at this)
    (fun m => by
      obtain ⟨h, h0, hs⟩ := H m
      choose f hf using fun x : (Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint (i.1 + 1))) =>
        Ideal.Quotient.mk_surjective (h x.1 x.2.1 x.2.2)
      have e : ∀ i, (hOf m0 f i).map (Ideal.Quotient.mk (I m)) = h i := by
        intro i
        by_cases hi : i < m0 + 1
        · ext a b
          simp only [hOf, hi, dif_pos, Matrix.map_apply, Matrix.of_apply]
          exact hf ⟨⟨i, hi⟩, (a, b)⟩
        · exact hz i (by omega) _ _
      refine ⟨f, ?_, fun i => ?_⟩
      · rw [e]; exact h0
      · rw [e, e]; exact hs i)
  refine ⟨hOf m0 w, eq_of_map I hsep fun m => ?_, fun i => eq_of_map I hsep fun m => ?_⟩
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul]; exact (hw m).1
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
    exact (hw m).2 i

end ArtinGaloisProofs.CompleteRingCompactness
