import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.HomotopyLift
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.IdempotentPower
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.RationalCohomology
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem zero_rows {R X : Type} {n : ℕ} (hn : n = 0) (M M' : Matrix (Fin n) X R) : M = M' := by
  ext a
  have := a.isLt
  exact (by omega : False).elim

abbrev GradedSquareMatrices (R : Type) [CommRing R] (m0 : ℕ) (rk : ℕ → ℕ) : Type := ∀ j : Fin (m0 + 1), Matrix (Fin (rk j)) (Fin (rk j)) R

set_option maxHeartbeats 800000 in
theorem exists_fitting_idempotent_chainMap (B : Base) (A : Subring (Ql B.p)) (I : ℕ → Ideal A)
    (hn1 : ∀ a : A, ‖(a : Ql B.p)‖ ≤ 1)
    (hI : ∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0)
    {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} (m0 : ℕ) (hrk : ∀ i, m0 < i → rk i = 0)
    {u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hu : IsCM d d u) :
    ∃ (e v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (he : IsCM d d e) (hv : IsCM d d v),
      (∀ i, e i * e i = e i ∧ u i * e i = e i * u i ∧ v i * u i = e i) ∧
      (∀ m, ∃ N, 0 < N ∧ ∀ i, (e i).map (Ideal.Quotient.mk (I m)) = (u i ^ N).map (Ideal.Quotient.mk (I m)) ∧
        (u i ^ N).map (Ideal.Quotient.mk (I m)) * (u i ^ N).map (Ideal.Quotient.mk (I m)) =
          (u i ^ N).map (Ideal.Quotient.mk (I m))) ∧
      ∀ i, LinearMap.range (cohomologyMapOfChainMap (he.map A.subtype) i) = unitPart (B := B) (cohomologyMapOfChainMap (hu.map A.subtype) i) ∧
        LinearMap.ker (cohomologyMapOfChainMap (he.map A.subtype) i) = nilPart (B := B) (cohomologyMapOfChainMap (hu.map A.subtype) i) := by
  let r : ∀ m, GradedSquareMatrices A m0 rk →+* GradedSquareMatrices (A ⧸ I m) m0 rk := fun m =>
    RingHom.pi fun j => (Ideal.Quotient.mk (I m)).mapMatrix.comp
      (Pi.evalRingHom (fun j : Fin (m0 + 1) => Matrix (Fin (rk j)) (Fin (rk j)) A) j)
  have hrj : ∀ m (x : GradedSquareMatrices A m0 rk) j, r m x j = (x j).map (Ideal.Quotient.mk (I m)) := fun _ _ _ => rfl
  have hT : ∀ m, Finite (GradedSquareMatrices (A ⧸ I m) m0 rk) := fun m => by
    have := hfin m
    exact (inferInstance : Finite (∀ j : Fin (m0 + 1), Fin (rk j) → Fin (rk j) → A ⧸ I m))
  have hsepS : ∀ x : GradedSquareMatrices A m0 rk, (∀ m, r m x = 0) → x = 0 := fun x h => by
    funext j a b
    show x j a b = 0
    exact hsep _ fun m => Ideal.Quotient.eq_zero_iff_mem.mp (by
      have := congrFun (congrFun (congrFun (h m) j) a) b
      rw [hrj] at this
      exact this)
  have hlimS : ∀ s : ℕ → GradedSquareMatrices A m0 rk, (∀ m, r m (s (m + 1)) = r m (s m)) → ∃ x, ∀ m, r m x = r m (s m) := by
    intro s hs
    have : ∀ (j : Fin (m0 + 1)) (a b : Fin (rk j)), ∃ c : A, ∀ m, c - s m j a b ∈ I m := fun j a b =>
      hcomp (fun m => s m j a b) fun m => Ideal.Quotient.eq.mp (by
        have := congrFun (congrFun (congrFun (hs m) j) a) b
        rw [hrj, hrj] at this
        exact this)
    choose c hc using this
    refine ⟨show GradedSquareMatrices A m0 rk from c, fun m => ?_⟩
    funext j a b
    rw [hrj, hrj]
    exact Ideal.Quotient.eq.mpr (hc j a b m)
  obtain ⟨eS, vS, hee, hue, huv, hvu, hve, hlev⟩ :=
    exists_fitting_idempotent_limit (T := fun m => GradedSquareMatrices (A ⧸ I m) m0 rk) r hsepS hlimS (fun j => u j.1)
  let e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A := fun i => if h : i < m0 + 1 then eS ⟨i, h⟩ else 0
  let v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A := fun i => if h : i < m0 + 1 then vS ⟨i, h⟩ else 0
  have hei : ∀ i (h : i < m0 + 1), e i = eS ⟨i, h⟩ := fun i h => dif_pos h
  have hvi : ∀ i (h : i < m0 + 1), v i = vS ⟨i, h⟩ := fun i h => dif_pos h
  have hring : ∀ i, e i * e i = e i ∧ u i * e i = e i * u i ∧ v i * u i = e i := by
    intro i
    by_cases h : i < m0 + 1
    · rw [hei i h, hvi i h]
      exact ⟨congrFun hee ⟨i, h⟩, congrFun hue ⟨i, h⟩, congrFun hvu ⟨i, h⟩⟩
    · have h0 := hrk i (by omega)
      exact ⟨zero_rows h0 _ _, zero_rows h0 _ _, zero_rows h0 _ _⟩
  have hlevA : ∀ m, ∃ N, 0 < N ∧ ∀ i, (e i).map (Ideal.Quotient.mk (I m)) = (u i ^ N).map (Ideal.Quotient.mk (I m)) ∧
      (v i).map (Ideal.Quotient.mk (I m)) = (u i ^ (2 * N - 1)).map (Ideal.Quotient.mk (I m)) ∧
      (u i ^ N).map (Ideal.Quotient.mk (I m)) * (u i ^ N).map (Ideal.Quotient.mk (I m)) =
        (u i ^ N).map (Ideal.Quotient.mk (I m)) := by
    intro m
    obtain ⟨N, hN0, heN, hvN, hidN⟩ := hlev m
    refine ⟨N, hN0, fun i => ?_⟩
    by_cases h : i < m0 + 1
    · have h1 := congrFun heN ⟨i, h⟩
      have h2 := congrFun hvN ⟨i, h⟩
      have h3 := congrFun hidN ⟨i, h⟩
      rw [hrj, hrj, Pi.pow_apply] at h1 h2
      rw [Pi.mul_apply, hrj, Pi.pow_apply] at h3
      rw [hei i h, hvi i h]
      exact ⟨h1, h2, h3⟩
    · have h0 := hrk i (by omega)
      exact ⟨zero_rows h0 _ _, zero_rows h0 _ _, zero_rows h0 _ _⟩
  have hchain : ∀ (w : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (k : ℕ → ℕ),
      (∀ m i, (w i).map (Ideal.Quotient.mk (I m)) = (u i ^ k m).map (Ideal.Quotient.mk (I m))) → IsCM d d w := by
    intro w k hw i
    by_cases h : i + 1 < m0 + 1
    · refine eq_of_map I hsep fun m => ?_
      have hp := isChainMap_end_pow hu (k m) i
      rw [Matrix.map_mul, Matrix.map_mul, hw m i, hw m (i + 1), ← Matrix.map_mul, ← Matrix.map_mul]
      simp only at hp
      rw [hp]
    · exact zero_rows (hrk (i + 1) (by omega)) _ _
  choose Nf hNf0 hNf using hlevA
  have he : IsCM d d e := hchain e Nf fun m i => (hNf m i).1
  have hv : IsCM d d v := hchain v (fun m => 2 * Nf m - 1) fun m i => (hNf m i).2.1
  refine ⟨e, v, he, hv, hring, fun m => ⟨Nf m, hNf0 m, fun i => ⟨(hNf m i).1, (hNf m i).2.2⟩⟩, fun i => ?_⟩
  obtain ⟨hee', hue', hvu'⟩ := hring i
  have hsmall : ∀ a b, ‖(((u i).map A.subtype) ^ Nf 1 * (1 - (e i).map A.subtype)) a b‖ ≤
      ‖((B.p : ℕ) : Ql B.p)‖ := by
    intro a b
    have e1 : ((u i).map A.subtype) ^ Nf 1 * (1 - (e i).map A.subtype) = (u i ^ Nf 1 * (1 - e i)).map A.subtype := by
      simp only [← RingHom.mapMatrix_apply, map_mul, map_pow, map_sub, map_one]
    have hz1 : (u i ^ Nf 1 * (1 - e i)).map (Ideal.Quotient.mk (I 1)) = 0 := by
      rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        (hNf 1 i).1, Matrix.mul_sub, Matrix.mul_one, (hNf 1 i).2.2, sub_self]
    have hmem : (u i ^ Nf 1 * (1 - e i)) a b ∈ I 1 :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hz1 a) b)
    rw [e1, Matrix.map_apply]
    have := (hI 1 _).mp hmem
    rwa [pow_one] at this
  exact range_ker_hmapF_eq_iSup_maxGenEigenspace (hu.map A.subtype) (he.map A.subtype) (hv.map A.subtype) i
    (by rw [← Matrix.map_mul, hee']) (by rw [← Matrix.map_mul, ← Matrix.map_mul, hue'])
    (by rw [← Matrix.map_mul, hvu']) (fun a b => hn1 _) (fun a b => hn1 _) (Nf 1) (hNf0 1) _ (norm_nonneg _) hp1
    hsmall

end ArtinGaloisProofs.CompleteRingCompactness
