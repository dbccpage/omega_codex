import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.FirstOrderLift

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped BigOperators

noncomputable section

namespace ArtinGaloisProofs.SemilinearTraceFreeCase

open Matrix

theorem fE_eq_fst {R : Type} [CommRing R] {j : ℕ} (x : TrivSqZeroExt R (Fin j → R)) : fE x = x.fst := rfl

theorem dE_apply_eq_snd {R : Type} [CommRing R] {j : ℕ} (l : Fin j) (x : TrivSqZeroExt R (Fin j → R)) :
    dE l x = x.snd l := rfl

theorem val_main : ArtinGalois.FA.TwistedTraceValue := by
  intro htr B' _ 𝕂 _ _ _ π σ hπσ j d hd 𝒜 _ _ n β γ hγ het a ha c e he Φ
  classical
  obtain ⟨Y, hYπ, hYsurj, Pinv, hPinv⟩ := split B' 𝕂 π 𝒜 n β het
  set P : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun r i => Y r (β i) with hP
  have hPinv' : Pinv * P = 1 := mul_eq_one_comm.mp hPinv
  have hYinj : Function.Injective Y := by
    intro r r' h
    by_contra hne
    have h1 : (P * Pinv) r r = (P * Pinv) r' r := by
      simp only [hP, Matrix.mul_apply, Matrix.of_apply, h]
    rw [hPinv, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at h1
    exact one_ne_zero h1
  have hτ0 : ∀ r, ∃ r', (Y r).comp γ.toRingHom = Y r' := fun r => hYsurj _ (fun x => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hγ, hYπ, hπσ])
  choose τ hτ using hτ0
  have hτx : ∀ r x, Y r (γ x) = Y (τ r) x := fun r x => by rw [← hτ r]; rfl
  let E := TrivSqZeroExt 𝕂 (Fin j → 𝕂)
  let φ : B' →+* E := firstOrderLift π d hd
  have hdY : ∀ r l, ArtinGalois.FA.IsDer (Y r) (e (Y r) l) := fun r l => (he (Y r) (hYπ r) l).1
  let Ye : Fin n → 𝒜 →+* E := fun r => firstOrderLift (Y r) (e (Y r)) (hdY r)
  have hYeφ : ∀ r b, Ye r (algebraMap B' 𝒜 b) = φ b := by
    intro r b
    ext
    · simp only [Ye, φ]; rw [firstOrderLift_fst, firstOrderLift_fst, hYπ]
    · rename_i l; simp only [Ye, φ]; rw [firstOrderLift_snd, firstOrderLift_snd, (he (Y r) (hYπ r) l).2]
  set Pe : Matrix (Fin n) (Fin n) E := Matrix.of fun r i => Ye r (β i) with hPe
  have hPeP : Pe.map fE = P := by
    ext r i; simp only [hPe, hP, Matrix.map_apply, Matrix.of_apply, fE_eq_fst, Ye]; rw [firstOrderLift_fst]
  have hdetP : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPinv
  have hdetPe : IsUnit Pe.det := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (Pe.det).fst = (Pe.map fE).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [this, hPeP]; exact hdetP
  have hgg : Pe⁻¹ * Pe = 1 := Matrix.nonsing_inv_mul Pe hdetPe
  have hPeinv : (Pe⁻¹).map fE = Pinv := by
    have h1 : (Pe⁻¹).map fE * P = 1 := by
      rw [← hPeP, ← Matrix.map_mul, hgg, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (Pe⁻¹).map fE = (Pe⁻¹).map fE * (P * Pinv) := by rw [hPinv, Matrix.mul_one]
      _ = Pinv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  let Am : 𝒜 → Matrix (Fin n) (Fin n) B' := fun x => LinearMap.toMatrix β β (LinearMap.mulLeft B' x)
  set u : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun i i' => π (β.repr (c * γ (β i')) i) with hu
  let U : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun r r' => if τ r = r' then Y r c else 0
  have hPu : P * u = U * P := by
    ext r i'
    have h2 : (∑ i, Y r (β i) * π (β.repr (c * γ (β i')) i)) = ∑ i, π (β.repr (c * γ (β i')) i) * Y r (β i) :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [hP, hu, U, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [h2, ← expand β π (Y r) (hYπ r) (c * γ (β i')), map_mul, hτx]
  have hcomm : ∀ k, Commute u ((Am (a k)).map π) := by
    intro k
    have hPa := conj β π Y hYπ (a k)
    let D := Matrix.diagonal (fun r => Y r (a k))
    have hUD : U * D = D * U := by
      ext r r'
      simp only [U, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      split_ifs with h
      · rw [← h, ← hτx, ha]; ring
      · simp
    show u * _ = _ * u
    calc u * (Am (a k)).map π = Pinv * (P * u) * (Am (a k)).map π := by
          rw [← Matrix.mul_assoc, hPinv', Matrix.one_mul]
      _ = Pinv * (U * (P * (Am (a k)).map π)) := by rw [hPu]; simp only [Matrix.mul_assoc]
      _ = Pinv * (U * D * P) := by rw [hPa]; simp only [Matrix.mul_assoc]; rfl
      _ = Pinv * (D * (U * P)) := by rw [hUD]; simp only [Matrix.mul_assoc]
      _ = Pinv * (P * (Am (a k)).map π) * u := by
          rw [← hPu, ← Matrix.mul_assoc D, ← hPa]; simp only [Matrix.mul_assoc]; rfl
      _ = (Am (a k)).map π * u := by rw [← Matrix.mul_assoc Pinv, hPinv', Matrix.one_mul]
  have hAm : ∀ x x', Am x * Am x' = Am (x * x') := by
    intro x x'
    simp only [Am]
    rw [← LinearMap.toMatrix_mul]
    congr 1
    ext z
    simp [mul_assoc]
  have key := (htr E 𝕂 fE j (fun l => dE l) (fun l => isDer_fE_dE l)).1 n u (fun k => (Am (a k)).map φ) Pe⁻¹ Pe
    (fun k l => by
      show (Am (a k)).map φ * (Am (a l)).map φ = (Am (a l)).map φ * (Am (a k)).map φ
      rw [← Matrix.map_mul, ← Matrix.map_mul, hAm, hAm, mul_comm])
    (fun k => by
      have : ((Am (a k)).map φ).map fE = (Am (a k)).map π := by
        ext r i; simp only [Matrix.map_apply, fE_eq_fst, φ]; rw [firstOrderLift_fst]
      rw [this]; exact hcomm k)
    hgg
  have hu' : P * u * Pinv = U := by rw [hPu, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  have hdiag : ∀ x, Pe * (Am x).map φ * Pe⁻¹ = Matrix.diagonal (fun r => Ye r x) := by
    intro x
    rw [conj β φ Ye hYeφ x, Matrix.mul_assoc, Matrix.mul_nonsing_inv Pe hdetPe, Matrix.mul_one]
  rw [hPeP, hPeinv, hu'] at key
  simp only [hdiag] at key
  rw [Ttr_diagonal_eq_sum_mul_det] at key
  rw [Ttr_eq_Ttr_map d (fun l => dE l) φ (fun l b => by simp [dE_apply_eq_snd, φ]) u]
  refine Eq.trans key.symm ?_
  have hΦ : Φ = Y '' {r | τ r = r} := by
    ext y
    simp only [Φ, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, rfl⟩ := hYsurj y h1
      refine ⟨r, hYinj ?_, rfl⟩
      ext x; rw [← hτx, h2]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hYπ r, fun x => by rw [hτx, hr]⟩
  rw [hΦ, finsum_mem_image hYinj.injOn, finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [U, Matrix.of_apply, Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs with h
  · congr 2
    ext k l
    simp only [Matrix.of_apply]
    exact firstOrderLift_snd (Y r) (e (Y r)) (hdY r) (a k) l
  · simp

end ArtinGaloisProofs.SemilinearTraceFreeCase
