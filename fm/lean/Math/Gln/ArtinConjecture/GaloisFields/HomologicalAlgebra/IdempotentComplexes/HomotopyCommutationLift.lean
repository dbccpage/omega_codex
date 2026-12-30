import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.HomotopyCommutingIdempotents
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.ReductionToChainMap
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.ChainEndomorphism
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section misc
variable {R : Type} [CommRing R] {rankAtPoint rkZ : ℕ → ℕ}

theorem matrixFamiliesHomotopic_congr_differential {dY eY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {dZ eZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R}
    {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H : MatrixFamiliesHomotopic dY dZ F G) (h1 : ∀ i, dY i = eY i) (h2 : ∀ i, dZ i = eZ i) :
    MatrixFamiliesHomotopic eY eZ F G := by
  have e1 : dY = eY := funext h1
  have e2 : dZ = eZ := funext h2
  subst e1 e2; exact H

theorem cm_d {dY eY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {dZ eZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R}
    {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H : IsCM dY dZ F) (h1 : ∀ i, dY i = eY i) (h2 : ∀ i, dZ i = eZ i)
    (h3 : ∀ i, F i = G i) : IsCM eY eZ G := by
  have e1 : dY = eY := funext h1
  have e2 : dZ = eZ := funext h2
  have e3 : F = G := funext h3
  subst e1 e2 e3; exact H

theorem matrix_map_map_ringHom {S T : Type} [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) {a b : Type}
    (M : Matrix a b R) : (M.map φ).map ψ = M.map (ψ.comp φ) := by
  rw [Matrix.map_map]; rfl

variable {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem cohomologyMap_pow_eq_pow {u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hu : IsCM d d u) (i : ℕ) :
    ∀ N, cohomologyMapOfChainMap (isChainMap_pow_of_isChainMap hu N) i = (cohomologyMapOfChainMap hu i) ^ N
  | 0 => by
    rw [cohomologyMap_congr _ isChainMap_id (fun i => pow_zero _), cohomologyMap_id, pow_zero]; rfl
  | N + 1 => by
    rw [cohomologyMap_congr (isChainMap_pow_of_isChainMap hu (N + 1)) (isChainMap_comp (isChainMap_pow_of_isChainMap hu N) hu) (fun i => pow_succ _ _), cohomologyMap_comp₂ (isChainMap_pow_of_isChainMap hu N) hu, cohomologyMap_pow_eq_pow hu i N,
      pow_succ, Module.End.mul_eq_comp]

theorem pow_idem_pow {M : Type} [Monoid M] {y : M} {N : ℕ} (h : y ^ N * y ^ N = y ^ N) :
    ∀ j, (y ^ N) ^ (j + 1) = y ^ N
  | 0 => pow_one _
  | j + 1 => by rw [pow_succ, pow_idem_pow h j, h]

theorem fittingInvertiblePart_of {V : Type} [AddCommGroup V] [Module R V] (y : V →ₗ[R] V) {N : ℕ} (hN : 0 < N)
    (h : y ^ N * y ^ N = y ^ N) : fittingInvertiblePart y = LinearMap.range (y ^ N) := by
  apply le_antisymm
  · exact iInf_le (fun k => LinearMap.range (y ^ k)) N
  · refine le_iInf fun k => ?_
    rintro v ⟨w, rfl⟩
    have e1 : y ^ N = y ^ k * y ^ (N * (k + 1) - k) := by
      rw [← pow_add, show k + (N * (k + 1) - k) = N * (k + 1) by
        have : k ≤ N * (k + 1) := by nlinarith
        omega, pow_mul, pow_idem_pow h k]
    refine ⟨(y ^ (N * (k + 1) - k)) w, ?_⟩
    rw [e1, Module.End.mul_apply]

theorem fittingNilpotentPart_of {V : Type} [AddCommGroup V] [Module R V] (y : V →ₗ[R] V) {N : ℕ} (hN : 0 < N)
    (h : y ^ N * y ^ N = y ^ N) : fittingNilpotentPart y = LinearMap.ker (y ^ N) := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have e1 : y ^ N = y ^ (N * (k + 1) - k) * y ^ k := by
      rw [← pow_add, show N * (k + 1) - k + k = N * (k + 1) by
        have : k ≤ N * (k + 1) := by nlinarith
        omega, pow_mul, pow_idem_pow h k]
    rw [e1, Module.End.mul_apply, hv, map_zero]
  · exact le_iSup (fun k => LinearMap.ker (y ^ k)) N

theorem range_one_sub {V : Type} [AddCommGroup V] [Module R V] (T : V →ₗ[R] V) (h : T ∘ₗ T = T) :
    LinearMap.range (LinearMap.id - T) = LinearMap.ker T := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply, ← LinearMap.comp_apply, h, sub_self]
  · intro hv
    rw [LinearMap.mem_ker] at hv
    exact ⟨v, by rw [LinearMap.sub_apply, LinearMap.id_apply, hv, sub_zero]⟩

end misc

section lift
variable {A : Type} [CommRing A] (I : ℕ → Ideal A) {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}

theorem hc_lift (hmono : ∀ m, I (m + 1) ≤ I m) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0) (m0 : ℕ) (hrk : ∀ i, m0 < i → rk i = 0)
    {a u e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hu : IsCM d d u)
    (hmod : ∀ m, ∃ N, ∀ i, (e i).map (Ideal.Quotient.mk (I m)) = (u i ^ N).map (Ideal.Quotient.mk (I m)))
    (H : CommuteUpToHomotopy d a u) : CommuteUpToHomotopy d a e := by
  refine ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_of_forall_quotient₂ I hmono hfin hcomp hsep m0 (fun i hi => ⟨hrk i hi, hrk i hi⟩) d d
    (fun i => a i * e i) (fun i => e i * a i) (fun m => ?_)
  obtain ⟨N, hN⟩ := hmod m
  have H' := ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ (hc_pow hu H N) (Ideal.Quotient.mk (I m))
  exact matrixFamiliesHomotopic_congr H' (fun i => by simp only [Matrix.map_mul, hN i])
    (fun i => by simp only [Matrix.map_mul, hN i])

end lift
end ArtinGaloisProofs.IdempotentComplexCone
