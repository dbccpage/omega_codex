import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.Saturation

namespace AbsoluteGrothendieck.WittFrames.IntegralWittVectors
noncomputable section
open WittVector
variable {p : ℕ} [Fact p.Prime]

theorem MatrixEntriesInSubring.frob {K : Type} [CommRing K] [CharP K p] {h : ℕ} {S : Subring K}
    {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : MatrixEntriesInSubring (WittSubringOfCoeffs p S) M) : MatrixEntriesInSubring (WittSubringOfCoeffs p S) (M.map frobenius) :=
  fun a b => frobenius_mem_wittSubringOfCoeffs (hM a b)

theorem det_smul_inv {A : Type} [CommRing A] {h : ℕ} (G f fi : Matrix (Fin h) (Fin h) A) (hf : f * fi = 1) :
    (G * f).det • fi = (G * f).adjugate * G := by
  calc (G * f).det • fi = ((G * f).adjugate * (G * f)) * fi := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = (G * f).adjugate * G := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hf, Matrix.mul_one]

theorem fr_inv {K : Type} [NormedField K] [CharP K p] {h : ℕ}
    {gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)} {f : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hf : Fr p gi f) : ∃ fi : Matrix (Fin h) (Fin h) (WittVector p K), f * fi = 1 := by
  obtain ⟨l, hl⟩ := (hf.2.eventually (lt_mem_nhds zero_lt_one)).exists
  refine exists_inv f fun h0 => ?_
  rw [Matrix.det_mul, mul_coeff_zero, h0, mul_zero, norm_zero] at hl
  exact lt_irrefl _ hl

theorem fr_int {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p] {h : ℕ}
    {gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)} {f fi : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hf : Fr p gi f) (hfi : f * fi = 1) (X : Matrix (Fin h) (Fin h) (WittVector p K))
    (hX : ∀ᶠ l : ℕ in Filter.atTop, MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) (gi l * X)) : MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) (fi * X) := by
  refine integral_matrix_of_eventually_smul (fun l => (gi l * f).det) (fun l => (isIntegralWittMatrix_iff.1 (hf.1 l)).det) hf.2 _ (hX.mono fun l hl => ?_)
  rw [← Matrix.smul_mul, det_smul_inv _ _ _ hfi, Matrix.mul_assoc]
  exact (isIntegralWittMatrix_iff.1 (hf.1 l)).adjugate.mul hl

theorem vertexKernelSecondStep_holds₄ (p : ℕ) [Fact p.Prime] : VertexKernelSecondStep p := by
  intro K _ _ _ _ h μ ξ g gi f S hf
  obtain ⟨fi, hfi⟩ := fr_inv hf
  refine ⟨fi, hfi, fun j => ?_, ?_, ?_, fun f' hf' => ?_⟩
  · rw [isIntegralWittMatrix_iff, ← Matrix.mul_smul]
    refine fr_int hf hfi _ ((Filter.eventually_ge_atTop j).mono fun l hl => ?_)
    rw [Matrix.mul_smul]; exact isIntegralWittMatrix_iff.1 (S.le j l hl).2
  · rw [isIntegralWittMatrix_iff]
    refine fr_int hf hfi _ (Filter.Eventually.of_forall fun l => ?_)
    have : gi l * f.map frobenius = (gi l * (g (l + 1)).map frobenius) * (gi (l + 1) * f).map frobenius := by
      rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, S.inv, Matrix.one_mul]
    rw [this]
    exact (isIntegralWittMatrix_iff.1 (S.fr l).1).mul (isIntegralWittMatrix_iff.1 (hf.1 _)).frob
  · rw [isIntegralWittMatrix_iff]
    refine integral_matrix_of_eventually_smul (fun l => frobenius (gi (l + 1) * f).det)
      (fun l => frobenius_mem_wittSubringOfCoeffs (isIntegralWittMatrix_iff.1 (hf.1 _)).det) ?_ _ (Filter.Eventually.of_forall fun l => ?_)
    · have := ((Filter.tendsto_add_atTop_iff_nat 1).2 hf.2).pow p
      rw [one_pow] at this
      simpa only [coeff_frobenius_charP, norm_pow] using this
    · have h1 : frobenius (gi (l + 1) * f).det • fi.map frobenius
          = (gi (l + 1) * f).adjugate.map frobenius * (gi (l + 1)).map frobenius := by
        rw [← Matrix.map_mul, ← det_smul_inv _ _ _ hfi]
        ext1 a b
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      have h2 : frobenius (gi (l + 1) * f).det • ξ • (fi.map frobenius * f)
          = (gi (l + 1) * f).adjugate.map frobenius * (ξ • ((gi (l + 1)).map frobenius * g l)) * (gi l * f) := by
        rw [smul_comm, ← Matrix.smul_mul, h1, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g l), S.inv, Matrix.one_mul]
      rw [h2]
      exact ((isIntegralWittMatrix_iff.1 (hf.1 _)).adjugate.frob.mul (isIntegralWittMatrix_iff.1 (S.fr l).2)).mul (isIntegralWittMatrix_iff.1 (hf.1 _))
  · exact isIntegralWittMatrix_iff.2 (fr_int hf hfi _ (Filter.Eventually.of_forall fun l => isIntegralWittMatrix_iff.1 (hf' l)))

theorem fr_mul {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}
    {gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)} {f u : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hf : Fr p gi f) (hu : MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) u) (hd : ‖u.det.coeff 0‖ = 1) : Fr p gi (f * u) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact isIntegralWittMatrix_iff.2 ((isIntegralWittMatrix_iff.1 (hf.1 j)).mul hu)
  · refine hf.2.congr fun j => ?_
    rw [← Matrix.mul_assoc, Matrix.det_mul _ u, mul_coeff_zero, norm_mul, hd, mul_one]

end
end AbsoluteGrothendieck.WittFrames.IntegralWittVectors
