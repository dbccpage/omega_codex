import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.ComponentMinor
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open IsDedekindDomain HeightOneSpectrum

section loc
variable {k : Type} [Field k] [NumberField k]

theorem norm_le_one_iff_mem (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) :
    ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers k := by
  rw [mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff

theorem det_mem_sub {K : Type} [Field K] (S : Subring K) {N : ℕ} (M : Matrix (Fin N) (Fin N) K)
    (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  refine S.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

theorem norm_entry_le_one_of_mem_integralGL (w : RamanujanSelberg.Pl k) {N : ℕ} {m : GL (Fin N) (w.adicCompletion k)} (hm : m ∈ RamanujanSelberg.KO w N) (i j : Fin N) :
    ‖m.val i j‖ ≤ 1 := by
  obtain ⟨m', rfl⟩ := hm
  rw [norm_le_one_iff_mem]
  exact (m'.val i j).2

theorem mem_KO_of_norm_entries_le_one (w : RamanujanSelberg.Pl k) {N : ℕ} (m : GL (Fin N) (w.adicCompletion k))
    (h1 : ∀ i j, ‖m.val i j‖ ≤ 1) (h2 : ∀ i j, ‖(m⁻¹).val i j‖ ≤ 1) : m ∈ RamanujanSelberg.KO w N := by
  let A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨m.val i j, (norm_le_one_iff_mem w _).1 (h1 i j)⟩
  let B : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨(m⁻¹).val i j, (norm_le_one_iff_mem w _).1 (h2 i j)⟩
  have hA : A.map (w.adicCompletionIntegers k).subtype = m.val := by ext i j; rfl
  have hB : B.map (w.adicCompletionIntegers k).subtype = (m⁻¹).val := by ext i j; rfl
  have inj : ∀ X Y : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k),
      X.map (w.adicCompletionIntegers k).subtype = Y.map (w.adicCompletionIntegers k).subtype → X = Y := by
    intro X Y hXY; exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun hXY i) j)
  have hAB : A * B = 1 := inj _ _ (by
    rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _)]; simp)
  have hBA : B * A = 1 := inj _ _ (by
    rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _)]; simp)
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  ext i j
  rfl

theorem norm_lowMinor_le_one_of_mem_KO (w : RamanujanSelberg.Pl k) {N : ℕ} {m : GL (Fin N) (w.adicCompletion k)} (hm : m ∈ RamanujanSelberg.KO w N) (r : ℕ) (hr : r ≤ N) :
    ‖ArtinGalois.KA.lowMinor m.val r hr‖ ≤ 1 := by
  rw [norm_le_one_iff_mem]
  unfold ArtinGalois.KA.lowMinor
  exact det_mem_sub (w.adicCompletionIntegers k).toSubring _ (fun i j => (norm_le_one_iff_mem w _).1 (norm_entry_le_one_of_mem_integralGL w hm _ _))

theorem norm_det_eq_one_of_mem_integralGL₃ (w : RamanujanSelberg.Pl k) {N : ℕ} {m : GL (Fin N) (w.adicCompletion k)} (hm : m ∈ RamanujanSelberg.KO w N) :
    ‖m.val.det‖ = 1 := by
  have hm' : m⁻¹ ∈ RamanujanSelberg.KO w N := (RamanujanSelberg.KO w N).inv_mem hm
  have d1 : ‖m.val.det‖ ≤ 1 := by
    rw [norm_le_one_iff_mem]
    exact det_mem_sub (w.adicCompletionIntegers k).toSubring _ (fun i j => (norm_le_one_iff_mem w _).1 (norm_entry_le_one_of_mem_integralGL w hm _ _))
  have d2 : ‖(m⁻¹).val.det‖ ≤ 1 := by
    rw [norm_le_one_iff_mem]
    exact det_mem_sub (w.adicCompletionIntegers k).toSubring _ (fun i j => (norm_le_one_iff_mem w _).1 (norm_entry_le_one_of_mem_integralGL w hm' _ _))
  have d3 : m.val.det * (m⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have d4 : ‖m.val.det‖ * ‖(m⁻¹).val.det‖ = 1 := by rw [← norm_mul, d3, norm_one]
  have := norm_nonneg m.val.det
  have := norm_nonneg (m⁻¹).val.det
  nlinarith

theorem mem_KO_of_smul_mem_KO (w : RamanujanSelberg.Pl k) {N : ℕ} (m m' : GL (Fin N) (w.adicCompletion k)) (z : w.adicCompletion k) (hz : ‖z‖ = 1)
    (h : m'.val = z • m.val) (hm' : m' ∈ RamanujanSelberg.KO w N) : m ∈ RamanujanSelberg.KO w N := by
  have hz0 : z ≠ 0 := by intro e; rw [e, norm_zero] at hz; exact zero_ne_one hz
  have hm'' : m'⁻¹ ∈ RamanujanSelberg.KO w N := (RamanujanSelberg.KO w N).inv_mem hm'
  have e1 : m.val = z⁻¹ • m'.val := by rw [h, smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have e2 : (m⁻¹).val = z • (m'⁻¹).val := by
    have : (m⁻¹).val * m.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h3 : (m'⁻¹).val * m'.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (m⁻¹).val = (m⁻¹).val * (m.val * (m⁻¹).val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (m⁻¹).val * m.val * (m⁻¹).val := by rw [Matrix.mul_assoc]
      _ = (m⁻¹).val := by rw [this, Matrix.one_mul]
      _ = (z • (m'⁻¹).val) * (z⁻¹ • m'.val) * (m⁻¹).val := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul, h3, Matrix.one_mul]
      _ = z • (m'⁻¹).val := by rw [← e1, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  refine mem_KO_of_norm_entries_le_one w m (fun i j => ?_) (fun i j => ?_)
  · rw [e1, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hz, inv_one, one_mul]
    exact norm_entry_le_one_of_mem_integralGL w hm' i j
  · rw [e2, Matrix.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
    exact norm_entry_le_one_of_mem_integralGL w hm'' i j
end loc

theorem alpha_one {α β A Ab : ℝ} {N r : ℕ} (hα : 0 < α) (hA : 0 < A) (hAb : 0 < Ab) (hαβ : α * β = 1) (hAA : A * Ab = 1)
    (h1 : α ^ r * Ab ≤ 1) (h2 : β ^ r * A ≤ 1) (h3 : α ^ N * Ab = A) (hN : 2 * r < N) : α = 1 := by
  have hβ : β = α⁻¹ := by field_simp; linarith
  have hAb' : Ab = A⁻¹ := by field_simp; linarith
  subst hβ hAb'
  have e1 : α ^ r ≤ A := by
    have := h1; rw [← div_eq_mul_inv, div_le_one hA] at this; exact this
  have e2 : A ≤ α ^ r := by
    have := h2; rw [inv_pow, inv_mul_le_iff₀ (pow_pos hα r), mul_one] at this; exact this
  have e3 : A = α ^ r := le_antisymm e2 e1
  have e4 : α ^ N = α ^ r * α ^ r := by
    have := h3; rw [← div_eq_mul_inv, div_eq_iff hA.ne'] at this; rw [this, e3]
  have e5 : α ^ (N - 2 * r) = 1 := by
    have hp : α ^ N = α ^ (N - 2 * r) * (α ^ r * α ^ r) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpos : 0 < α ^ r * α ^ r := by positivity
    rw [hp] at e4
    have := e4
    field_simp at this
    nlinarith [this]
  exact (pow_eq_one_iff_of_nonneg hα.le (by omega)).1 e5

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
