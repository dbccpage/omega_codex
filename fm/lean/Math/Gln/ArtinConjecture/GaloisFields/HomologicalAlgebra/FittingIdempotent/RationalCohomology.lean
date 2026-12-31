import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.EigenvalueBound
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.FiniteDimensional
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam

section cm
variable {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem isChainMap_mul {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hF : IsCM d d F) (hG : IsCM d d G) :
    IsCM d d (fun i => F i * G i) := fun i => by
  simp only
  rw [← Matrix.mul_assoc, hF i, Matrix.mul_assoc, hG i, ← Matrix.mul_assoc]

theorem isChainMap_one : IsCM d d (fun i => (1 : Matrix (Fin (rk i)) (Fin (rk i)) R)) := fun i => by
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem isChainMap_end_sub {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hF : IsCM d d F) (hG : IsCM d d G) :
    IsCM d d (fun i => F i - G i) := fun i => by
  simp only
  rw [Matrix.mul_sub, Matrix.sub_mul, hF i, hG i]

theorem isChainMap_end_pow {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hF : IsCM d d F) (N : ℕ) :
    IsCM d d (fun i => F i ^ N) := by
  induction N with
  | zero => simpa only [pow_zero] using (isChainMap_one (d := d))
  | succ N ih =>
    have := isChainMap_mul ih hF
    simpa only [← pow_succ] using this
end cm

section cmK
variable {K : Type} [Field K] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}

theorem cohomologyMap_eq_of_apply_eq {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hF : IsCM d d F) (hG : IsCM d d G) (i : ℕ)
    (h : F i = G i) : cohomologyMapOfChainMap hF i = cohomologyMapOfChainMap hG i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk, cohomologyMap_mk]
  congr 1
  exact Subtype.ext (by simp only [h])

theorem cohomologyMap_mul {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hF : IsCM d d F) (hG : IsCM d d G) (i : ℕ) :
    cohomologyMapOfChainMap (isChainMap_mul hF hG) i = cohomologyMapOfChainMap hF i ∘ₗ cohomologyMapOfChainMap hG i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.comp_apply, cohomologyMap_mk, cohomologyMap_mk, cohomologyMap_mk]
  congr 1
  exact Subtype.ext (by simp only [Matrix.mulVec_mulVec])

theorem cohomologyMap_end_sub {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hF : IsCM d d F) (hG : IsCM d d G) (i : ℕ) :
    cohomologyMapOfChainMap (isChainMap_end_sub hF hG) i = cohomologyMapOfChainMap hF i - cohomologyMapOfChainMap hG i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.sub_apply, cohomologyMap_mk, cohomologyMap_mk, cohomologyMap_mk, ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp only [Matrix.sub_mulVec, Submodule.coe_sub])

theorem cohomologyMap_one (i : ℕ) : cohomologyMapOfChainMap (isChainMap_one (d := d)) i = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk, Module.End.one_apply]
  congr 1
  exact Subtype.ext (Matrix.one_mulVec x)

theorem cohomologyMap_end_pow {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hF : IsCM d d F) (i N : ℕ) :
    cohomologyMapOfChainMap (isChainMap_end_pow hF N) i = cohomologyMapOfChainMap hF i ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, cohomologyMap_eq_of_apply_eq (isChainMap_end_pow hF 0) isChainMap_one i (pow_zero _), cohomologyMap_one]
  | succ N ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ← ih, ← cohomologyMap_mul]
    exact cohomologyMap_eq_of_apply_eq _ _ i (pow_succ _ _)

end cmK

theorem pow_apply_ev {K V : Type} [Field K] [AddCommGroup V] [Module K V] (U : Module.End K V) (l : K) (z : V)
    (h : U z = l • z) (n : ℕ) : (U ^ n) z = l ^ n • z := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, ← pow_succ]

section rat
variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {rk : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}

theorem range_ker_hmapF_eq_iSup_maxGenEigenspace {u e v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K}
    (hu : IsCM d d u) (he : IsCM d d e) (hv : IsCM d d v) (i : ℕ) (hee : e i * e i = e i)
    (hue : u i * e i = e i * u i) (hvu : v i * u i = e i) (hu1 : ∀ a b, ‖u i a b‖ ≤ 1) (hv1 : ∀ a b, ‖v i a b‖ ≤ 1)
    (N : ℕ) (hN0 : 0 < N) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hsmall : ∀ a b, ‖(u i ^ N * (1 - e i)) a b‖ ≤ r) :
    LinearMap.range (cohomologyMapOfChainMap he i) = (⨆ a : {a : K // ‖a‖ = 1}, Module.End.maxGenEigenspace (cohomologyMapOfChainMap hu i) a.1) ∧
      LinearMap.ker (cohomologyMapOfChainMap he i) = ⨆ a : {a : K // ‖a‖ < 1}, Module.End.maxGenEigenspace (cohomologyMapOfChainMap hu i) a.1 := by
  have hE : cohomologyMapOfChainMap he i * cohomologyMapOfChainMap he i = cohomologyMapOfChainMap he i := by
    rw [Module.End.mul_eq_comp, ← cohomologyMap_mul]; exact cohomologyMap_eq_of_apply_eq _ _ i hee
  have hUE : cohomologyMapOfChainMap hu i * cohomologyMapOfChainMap he i = cohomologyMapOfChainMap he i * cohomologyMapOfChainMap hu i := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← cohomologyMap_mul, ← cohomologyMap_mul]
    exact cohomologyMap_eq_of_apply_eq _ _ i hue
  have hWU : cohomologyMapOfChainMap hv i * cohomologyMapOfChainMap hu i = cohomologyMapOfChainMap he i := by
    rw [Module.End.mul_eq_comp, ← cohomologyMap_mul]; exact cohomologyMap_eq_of_apply_eq _ _ i hvu
  refine range_ker_fitting_eq_iSup_maxGenEigenspace (cohomologyMapOfChainMap hu i) (cohomologyMapOfChainMap he i) (cohomologyMapOfChainMap hv i) hE hUE hWU
    (fun l z hz h => ev_bound hu i zero_le_one hu1 l z hz h)
    (fun l z hz h => ev_bound hv i zero_le_one hv1 l z hz h) (fun l z hz hEz hUz => ?_)
  have hNf : IsCM d d (fun j => u j ^ N * (1 - e j)) := isChainMap_mul (isChainMap_end_pow hu N) (isChainMap_end_sub isChainMap_one he)
  have hNmap : cohomologyMapOfChainMap hNf i = cohomologyMapOfChainMap hu i ^ N - cohomologyMapOfChainMap hu i ^ N * cohomologyMapOfChainMap he i := by
    have h2 : cohomologyMapOfChainMap hNf i = cohomologyMapOfChainMap (isChainMap_end_sub (isChainMap_end_pow hu N) (isChainMap_mul (isChainMap_end_pow hu N) he)) i :=
      cohomologyMap_eq_of_apply_eq _ _ i (by simp only [Matrix.mul_sub, Matrix.mul_one])
    rw [h2, cohomologyMap_end_sub (isChainMap_end_pow hu N) (isChainMap_mul (isChainMap_end_pow hu N) he), cohomologyMap_mul (isChainMap_end_pow hu N) he,
      cohomologyMap_end_pow hu i N, Module.End.mul_eq_comp]
  have hNz : cohomologyMapOfChainMap hNf i z = l ^ N • z := by
    rw [hNmap, LinearMap.sub_apply, Module.End.mul_apply, hEz, map_zero, sub_zero,
      pow_apply_ev _ l z hUz N]
  have hb := ev_bound hNf i hr0 hsmall (l ^ N) z hz hNz
  rw [norm_pow] at hb
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg l) (Nat.pos_iff_ne_zero.mp hN0)).mp (hb.trans_lt hr)
end rat

end ArtinGaloisProofs.CompleteRingCompactness
