import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.DegreeOnePlaces
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a

theorem wedge_cons {O T : Type} [CommRing O] [CommRing T] {m : ℕ} [Algebra (MvPowerSeries (Fin m) O) T]
    {𝔓 : Ideal T} [𝔓.IsPrime] (Φ : Frame O m 𝔓) [CharZero Φ.𝕂] {N : ℕ} (r : Fin N → Φ.𝕂)
    (ix : Fin (N + 1) → Fin m) (q f : ℕ) (hq : q ≠ 0) (hf : f = q) (u v : Φ.𝕂) (huv : (q : Φ.𝕂) * u = v ^ f - 1) :
    Φ.wedge (Fin.cons u r) ix = v ^ (f - 1) * Φ.wedge (Fin.cons v r) ix := by
  have hD : ∀ i, Φ.D i u = v ^ (f - 1) * Φ.D i v := by
    intro i
    have h1 := congrArg (Φ.D i) huv
    rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, map_sub, Derivation.map_one_eq_zero,
      sub_zero, Derivation.leibniz_pow, smul_eq_mul] at h1
    have hq' : (q : Φ.𝕂) ≠ 0 := Nat.cast_ne_zero.2 hq
    rw [hf] at h1
    apply mul_left_cancel₀ hq'
    rw [h1, nsmul_eq_mul, smul_eq_mul, hf]
  unfold Frame.wedge
  have e : (Matrix.of fun k l => Φ.D (ix l) ((Fin.cons u r : Fin (N + 1) → Φ.𝕂) k)) =
      (Matrix.of fun k l => Φ.D (ix l) ((Fin.cons v r : Fin (N + 1) → Φ.𝕂) k)).updateRow 0
        (v ^ (f - 1) • (Matrix.of fun k l => Φ.D (ix l) ((Fin.cons v r : Fin (N + 1) → Φ.𝕂) k)) 0) := by
    ext k l
    refine Fin.cases ?_ (fun b => ?_) k
    · simp [hD]
    · simp
  rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

theorem lagrange_sum_coeff_mul_sum_pow_eq_single_eval {K ι : Type} [Field K] (Fs : Finset ι) (c v W : ι → K) (Q : K[X]) (N : ℕ) (hN : Q.natDegree < N)
    (i0 : ι) (hi0 : i0 ∈ Fs) (hroot : ∀ i ∈ Fs, i ≠ i0 → c i = 0 ∨ Q.eval (v i) = 0) :
    ∑ k ∈ Finset.range N, Q.coeff k * ∑ i ∈ Fs, c i * v i ^ k * W i = c i0 * Q.eval (v i0) * W i0 := by
  have e : ∀ k ∈ Finset.range N, Q.coeff k * ∑ i ∈ Fs, c i * v i ^ k * W i =
      ∑ i ∈ Fs, c i * (Q.coeff k * v i ^ k) * W i := fun k _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e2 : ∀ i ∈ Fs, ∑ k ∈ Finset.range N, c i * (Q.coeff k * v i ^ k) * W i = c i * Q.eval (v i) * W i :=
    fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, ← eval_eq_sum_range' hN]
  rw [Finset.sum_congr rfl e2]
  refine Finset.sum_eq_single i0 (fun i hi hne => ?_) (fun h => absurd hi0 h)
  rcases hroot i hi hne with h | h <;> simp [h]

end ArtinGaloisProofs.r15_1a
