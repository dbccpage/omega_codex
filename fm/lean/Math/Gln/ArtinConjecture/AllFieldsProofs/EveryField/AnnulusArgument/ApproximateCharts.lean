import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.ApproximateSolution
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy Polynomial

section Aux
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem map_aeval_mat (f : R →+* S) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Q : R[X]) :
    (aeval A Q).map f = aeval (A.map f) (Q.map f) := by
  rw [aeval_def, aeval_def, eval₂_map]
  change f.mapMatrix (eval₂ (algebraMap R _) A Q) = _
  rw [hom_eval₂]
  congr 1
  ext r i k
  simp [Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

theorem EntIn.pow_sub {I : Ideal R} {A A' : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : EntIn I (A - A')) (l : ℕ) :
    EntIn I (A ^ l - A' ^ l) := by
  induction l with
  | zero => intro i k; simp
  | succ l ih =>
    rw [show A ^ (l + 1) - A' ^ (l + 1) = A ^ l * (A - A') + (A ^ l - A' ^ l) * A' by noncomm_ring]
    exact (h.mul_left _).add (ih.mul_right _)

theorem EntIn.smul' {I J : Ideal R} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : EntIn I A) {c : R} (hc : c ∈ J) :
    EntIn (J * I) (c • A) := h.smul hc

theorem EntIn.sum {ι : Type} (s : Finset ι) {I : Ideal R} {A : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : ∀ i ∈ s, EntIn I (A i)) : EntIn I (∑ i ∈ s, A i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact Ideal.sum_mem _ fun i hi => h i hi a b

end Aux

section XCh
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B)

theorem EntIn.neg {R : Type} [CommRing R] {I : Ideal R} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : EntIn I A) : EntIn I (-A) := fun i k => by rw [Matrix.neg_apply]; exact I.neg_mem (h i k)

theorem diag_mul {R : Type} [CommRing R] (c : R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix.diagonal (fun _ => c) * M = c • M := (Matrix.smul_eq_diagonal_mul M c).symm

theorem matrixLift_polynomial_chart [CharP (B ⧸ Ideal.span {(p : B)}) p] {yτ yφ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))} (K : ℕ) (q : ℕ → PowerSeries (ZMod p))
    (hq0 : ∀ l, PowerSeries.constantCoeff (q l) = 0) (ey : yτ - 1 = ∑ l ∈ Finset.range K, q l • yφ ^ l)
    (hτ : yτ.map PowerSeries.constantCoeff = 1) (hφ : yφ.map PowerSeries.constantCoeff = 1) :
    EntIn (Ideal.span {(p : B) * β})
      (yB hβ yτ - 1 - ∑ l ∈ Finset.range K, evAt β hβ (liftPowerSeriesCoeffwise (q l)) • yB hβ yφ ^ l) := by
  set D : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries B) := yτ.map liftPowerSeriesCoeffwise - 1 -
    ∑ l ∈ Finset.range K, Matrix.diagonal (fun _ => liftPowerSeriesCoeffwise (q l)) * (yφ.map liftPowerSeriesCoeffwise) ^ l
  have hdiag : ∀ c, (evAt β hβ).toRingHom.mapMatrix (Matrix.diagonal fun _ : Fin (n + 1) => liftPowerSeriesCoeffwise (B := B) (q c)) =
      Matrix.diagonal (fun _ => evAt β hβ (liftPowerSeriesCoeffwise (q c))) := fun c => by
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]; rfl
  have hD : yB hβ yτ - 1 - ∑ l ∈ Finset.range K, evAt β hβ (liftPowerSeriesCoeffwise (q l)) • yB hβ yφ ^ l =
      (evAt β hβ).toRingHom.mapMatrix D := by
    simp only [D, map_sub, map_one, map_sum, map_mul, map_pow, hdiag]
    simp only [diag_mul]; rfl
  rw [hD]
  refine ent_evAt_mem_pβ hβ D ?_ ?_
  · change (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))).mapMatrix D = 0
    set φm := PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))
    set ψ := PowerSeries.map (ZMod.castHom (dvd_refl p) (B ⧸ Ideal.span {(p : B)}))
    have hd1 : ∀ c, φm.mapMatrix (Matrix.diagonal fun _ : Fin (n + 1) => liftPowerSeriesCoeffwise (B := B) (q c)) =
        Matrix.diagonal (fun _ => ψ (q c)) := fun c => by
      rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]; simp [φm, ψ, coeffLift_mod_prime]
    have hd2 : ∀ c, ψ.mapMatrix (Matrix.diagonal fun _ : Fin (n + 1) => q c) =
        Matrix.diagonal (fun _ => ψ (q c)) := fun c => by
      rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    simp only [D, map_sub, map_one, map_sum, map_mul, map_pow, hd1]
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_coeffLift_mod_prime, map_coeffLift_mod_prime]
    have e2 : ψ.mapMatrix (yτ - 1 - ∑ l ∈ Finset.range K, Matrix.diagonal (fun _ => q l) * yφ ^ l) = 0 := by
      simp only [diag_mul, ← ey, sub_self, map_zero]
    simp only [map_sub, map_one, map_sum, map_mul, map_pow, hd2] at e2
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at e2
    exact e2
  · change (PowerSeries.constantCoeff (R := B)).mapMatrix D = 0
    simp only [D, map_sub, map_one, map_sum, map_mul, map_pow]
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, constantCoeff_map_coeffLift hτ, constantCoeff_map_coeffLift hφ, sub_self, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : (PowerSeries.constantCoeff (R := B)).mapMatrix
        (Matrix.diagonal fun _ : Fin (n + 1) => liftPowerSeriesCoeffwise (B := B) (q l)) = 0 := by
      rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
      ext i k; simp [Matrix.diagonal_apply, constantCoeff_coeffLift, hq0]
    rw [this, zero_mul]

variable {ϖ : O}

theorem approxSolution_polynomial_chart [CharP (B ⧸ Ideal.span {(p : B)}) p] (hp : (p : B) ∈ Ideal.span {algebraMap O B ϖ})
    {rτ rφ : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {yτ yφ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))} {I : Ideal B} (hϖI : algebraMap O B ϖ ∈ I)
    (Qr : O[X]) (hQr : ∀ l, Qr.coeff l ∈ Ideal.span {ϖ}) (er : rτ - 1 = aeval rφ Qr)
    (hrφ : EntIn (Ideal.span {ϖ}) (rφ - 1))
    (Qy : (PowerSeries (ZMod p))[X]) (hQy0 : ∀ l, PowerSeries.constantCoeff (Qy.coeff l) = 0)
    (ey : yτ - 1 = aeval yφ Qy) (hQyI : ∀ l, evAt β hβ (liftPowerSeriesCoeffwise (Qy.coeff l)) ∈ I)
    (hτ : yτ.map PowerSeries.constantCoeff = 1) (hφ : yφ.map PowerSeries.constantCoeff = 1) :
    ∃ Q : B[X], (∀ l, Q.coeff l ∈ I) ∧
      EntIn (Ideal.span {algebraMap O B ϖ * β}) (xM hβ rτ yτ - (1 + aeval (xM hβ rφ yφ) Q)) := by
  set K := Qy.natDegree + 1
  set L : ℕ → B := fun l => evAt β hβ (liftPowerSeriesCoeffwise (Qy.coeff l))
  set Qr' := Qr.map (algebraMap O B)
  set Ql : B[X] := ∑ l ∈ Finset.range K, C (L l) * X ^ l
  have hm : Ideal.span {algebraMap O B ϖ} * Ideal.span {β} = Ideal.span {algebraMap O B ϖ * β} :=
    Ideal.span_singleton_mul_span_singleton _ _
  refine ⟨Qr' + Ql, fun l => ?_, ?_⟩
  · rw [coeff_add]; refine I.add_mem ?_ ?_
    · rw [coeff_map]; obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hQr l)
      rw [← hc, map_mul]; exact I.mul_mem_left _ hϖI
    · rw [finsetSum_coeff]; refine Ideal.sum_mem _ fun k _ => ?_
      rw [coeff_C_mul_X_pow]; split_ifs
      · exact hQyI k
      · exact I.zero_mem
  · set ρτ := rτ.map (algebraMap O B)
    set ρφ := rφ.map (algebraMap O B)
    set xφ := xM hβ rφ yφ
    have hQl : aeval xφ Ql = ∑ l ∈ Finset.range K, L l • xφ ^ l := by
      simp only [Ql, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]
    have e1 : ρτ - 1 = aeval ρφ Qr' := by
      have := congrArg (fun M => M.map (algebraMap O B)) er
      simp only [map_aeval_mat] at this
      rw [← this]
      ext i k
      simp only [ρτ, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hpow : ∀ A : (Matrix (Fin (n + 1)) (Fin (n + 1)) B), aeval A Qr' = ∑ l ∈ Finset.range (Qr.natDegree + 1),
        algebraMap O B (Qr.coeff l) • A ^ l := fun A => by
      rw [aeval_eq_sum_range' (n := Qr.natDegree + 1) (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
      simp [Qr', coeff_map]
    have eyK : yτ - 1 = ∑ l ∈ Finset.range K, Qy.coeff l • yφ ^ l := by rw [ey, aeval_eq_sum_range]
    have e2 : xM hβ rτ yτ - (1 + aeval xφ (Qr' + Ql)) =
        (ρτ - 1 - aeval ρφ Qr') + (aeval ρφ Qr' - aeval xφ Qr') +
          (yB hβ yτ - 1 - ∑ l ∈ Finset.range K, L l • yB hβ yφ ^ l) +
          ∑ l ∈ Finset.range K, L l • (yB hβ yφ ^ l - xφ ^ l) := by
      simp only [xM, map_add, hQl, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e2, e1, sub_self, zero_add]
    have hxρ : EntIn (Ideal.span {β}) (ρφ ^ 1 - xφ ^ 1) := by
      have := (matrixLift_sub_one_mem hβ hφ).neg
      intro i k; have h := this i k
      simp only [pow_one, xφ, xM]
      convert h using 1; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
    have hxy : EntIn (Ideal.span {algebraMap O B ϖ}) (yB hβ yφ ^ 1 - xφ ^ 1) := by
      have h0 := EntIn.map (B := B) hrφ
      rw [span_map] at h0
      intro i k; have h := h0.neg i k
      simp only [pow_one, xφ, xM]
      convert h using 1; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply]
      ring
    refine (EntIn.add ?_ ?_).add ?_
    · rw [hpow, hpow, ← Finset.sum_sub_distrib]
      refine EntIn.sum _ fun l _ => ?_
      rw [← smul_sub]
      have hmem : algebraMap O B (Qr.coeff l) ∈ Ideal.span {algebraMap O B ϖ} := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hQr l)
        rw [← hc, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      have := (EntIn.pow_sub (by simpa using hxρ) l).smul (r := algebraMap O B (Qr.coeff l)) hmem
      rwa [hm] at this
    · have hpβ : Ideal.span {(p : B) * β} ≤ Ideal.span {algebraMap O B ϖ * β} := by
        rw [Ideal.span_singleton_le_span_singleton]
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
        exact ⟨c, by rw [← hc]; ring⟩
      exact (matrixLift_polynomial_chart hβ K (fun l => Qy.coeff l) hQy0 eyK hτ hφ).mono hpβ
    · refine EntIn.sum _ fun l _ => ?_
      have hL : L l ∈ Ideal.span {β} := by
        have := evAt_sub_const_mem hβ (liftPowerSeriesCoeffwise (B := B) (Qy.coeff l))
        rwa [constantCoeff_coeffLift, hQy0, ZMod.val_zero, Nat.cast_zero, sub_zero] at this
      have := (EntIn.pow_sub (by simpa using hxy) l).smul hL
      rwa [mul_comm, hm] at this

end XCh
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
