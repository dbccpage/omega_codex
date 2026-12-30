import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements

open Polynomial Matrix

namespace AbsoluteGrothendieck

section Alg

variable {F : Type} [Field F]

theorem irr_factor (ρ : F[X]) (hρ : ρ.Monic) (hd : 0 < ρ.natDegree) :
    ∃ σ : F[X], σ.Monic ∧ Irreducible σ ∧ σ ∣ ρ :=
  Polynomial.exists_monic_irreducible_factor ρ (Polynomial.not_isUnit_of_natDegree_pos ρ hd)

theorem exists_dvd_mulVec_of_irreducible_dvd_det {m : ℕ} (e : Matrix (Fin m) (Fin m) F[X]) (σ : F[X]) (hσ : σ.Monic)
    (hirr : Irreducible σ) (hdvd : σ ∣ e.det) :
    ∃ v : Fin m → F[X], v ≠ 0 ∧ (∀ i, (v i).degree < σ.degree) ∧ ∀ k, σ ∣ (e *ᵥ v) k := by
  have : Fact (Irreducible σ) := ⟨hirr⟩
  set φ : F[X] →+* AdjoinRoot σ := AdjoinRoot.mk σ with hφ
  have hdet : (e.map φ).det = 0 := by
    rw [show (e.map φ).det = φ e.det from (φ.map_det e).symm, hφ, AdjoinRoot.mk_eq_zero]
    exact hdvd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  choose p hp0 using fun i => AdjoinRoot.mk_surjective (w i)
  have hp : ∀ i, φ (p i) = w i := hp0
  have hmod : ∀ q : F[X], φ (q %ₘ σ) = φ q := by
    intro q
    conv_rhs => rw [← modByMonic_add_div q σ]
    simp [hφ, map_add, map_mul, AdjoinRoot.mk_self]
  refine ⟨fun i => p i %ₘ σ, ?_, fun i => degree_modByMonic_lt _ hσ, ?_⟩
  · intro h0
    apply hw0
    funext i
    have := congrArg (fun f => φ (f i)) h0
    simp only [Pi.zero_apply, map_zero] at this
    rw [hmod, hp] at this
    simpa using this
  · intro k
    have hv : (φ ∘ fun i => p i %ₘ σ) = w := by
      funext i; simp [hmod, hp]
    have := RingHom.map_mulVec φ e (fun i => p i %ₘ σ) k
    rw [hv, hw] at this
    have h2 : φ ((e *ᵥ fun i => p i %ₘ σ) k) = 0 := by simpa using this
    rw [hφ] at h2
    exact AdjoinRoot.mk_eq_zero.mp h2

theorem det_updateCol_one {m : ℕ} (j : Fin m) (w : Fin m → RatFunc F) :
    ((1 : Matrix (Fin m) (Fin m) (RatFunc F)).updateCol j w).det = w j := by
  have h := Matrix.det_updateCol_sum (1 : Matrix (Fin m) (Fin m) (RatFunc F)) j w
  have hw : (fun k => ∑ i, w i • (1 : Matrix (Fin m) (Fin m) (RatFunc F)) k i) = w := by
    funext k
    simp [Matrix.one_apply]
  rw [hw] at h
  simpa using h

theorem updateCol_mulVec_divByMonic {m : ℕ} (e : Matrix (Fin m) (Fin m) F[X]) (σ : F[X]) (hσ : σ.Monic)
    (v : Fin m → F[X]) (hv : ∀ k, σ ∣ (e *ᵥ v) k) (j : Fin m) :
    (e.updateCol j (fun k => (e *ᵥ v) k /ₘ σ)).map (algebraMap F[X] (RatFunc F)) =
        e.map (algebraMap F[X] (RatFunc F)) *
          (1 : Matrix (Fin m) (Fin m) (RatFunc F)).updateCol j
            (fun i => algebraMap F[X] (RatFunc F) (v i) / algebraMap F[X] (RatFunc F) σ) ∧
      (e.updateCol j (fun k => (e *ᵥ v) k /ₘ σ)).det * σ = e.det * v j := by
  set ψ := algebraMap F[X] (RatFunc F) with hψ
  have hσ0 : ψ σ ≠ 0 := by
    rw [hψ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hσ.ne_zero
  have hdiv : ∀ k, ψ ((e *ᵥ v) k /ₘ σ) = ψ ((e *ᵥ v) k) / ψ σ := by
    intro k
    have h1 : (e *ᵥ v) k = σ * ((e *ᵥ v) k /ₘ σ) := by
      conv_lhs => rw [← modByMonic_add_div ((e *ᵥ v) k) σ]
      rw [(modByMonic_eq_zero_iff_dvd hσ).mpr (hv k), zero_add]
    rw [eq_div_iff hσ0]
    conv_rhs => rw [h1]
    rw [map_mul, mul_comm]
  have hmat : (e.updateCol j (fun k => (e *ᵥ v) k /ₘ σ)).map ψ =
      e.map ψ * (1 : Matrix (Fin m) (Fin m) (RatFunc F)).updateCol j (fun i => ψ (v i) / ψ σ) := by
    ext i k
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.updateCol_apply]
    by_cases hk : k = j
    · subst hk
      simp only [if_true]
      rw [hdiv, Matrix.mulVec, dotProduct, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_div_assoc]
    · simp [hk, Matrix.one_apply]
  refine ⟨hmat, ?_⟩
  apply IsFractionRing.injective F[X] (RatFunc F)
  have hd := congrArg Matrix.det hmat
  rw [Matrix.det_mul, det_updateCol_one,
    show ∀ M : Matrix (Fin m) (Fin m) F[X], (M.map ψ).det = ψ M.det from
      fun M => (ψ.map_det M).symm] at hd
  rw [show ∀ M : Matrix (Fin m) (Fin m) F[X], (M.map ψ).det = ψ M.det from
      fun M => (ψ.map_det M).symm] at hd
  rw [map_mul, map_mul, hd, ← hψ]
  field_simp

end Alg

end AbsoluteGrothendieck
