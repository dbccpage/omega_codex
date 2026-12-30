import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.StabiliserLogarithm
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GramVolume

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section lmC32
open MeasureTheory
open scoped ENNReal NNReal

theorem matrixNorm_sum_le_sum {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → Mat ℝ N) :
    nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nm_add _ _).trans (by linarith)

theorem nm_sum_smul_le_mul_norm {N : ℕ} (b : Fin d → Mat ℝ N) (y : Fin d → ℝ) :
    nm (∑ i, y i • b i) ≤ (∑ i, nm (b i) + 1) * ‖y‖ := by
  have h0 : 0 ≤ ∑ i, nm (b i) := Finset.sum_nonneg fun i _ => matrixNorm_nonneg₅ (b i)
  calc nm (∑ i, y i • b i) ≤ ∑ i, nm (y i • b i) := matrixNorm_sum_le_sum _ _
    _ ≤ ∑ i, ‖y‖ * nm (b i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (nm_smul _ _).trans
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (matrixNorm_nonneg₅ _))
    _ = (∑ i, nm (b i)) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ i, nm (b i) + 1) * ‖y‖ := by nlinarith [norm_nonneg y]

theorem exists_norm_le_mul_nm_sum_smul {N : ℕ} {b : Fin d → Mat ℝ N} (hb : LinearIndependent ℝ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin d → ℝ, ‖y‖ ≤ c * nm (∑ i, y i • b i) := by
  classical
  let f : (Fin d → ℝ) →ₗ[ℝ] Mat ℝ N := Fintype.linearCombination ℝ b
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    funext i
    exact Fintype.linearIndependent_iff.mp hb y
      (by simpa [f, Fintype.linearCombination_apply] using hy) i
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  set M : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖G (Matrix.single i j (1 : ℝ))‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hMle : ∀ i j, ‖G (Matrix.single i j (1 : ℝ))‖ ≤ M := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖G (Matrix.single i j (1 : ℝ))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖G (Matrix.single i j (1 : ℝ))‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hGX : ∀ X : Mat ℝ N, ‖G X‖ ≤ M * nm X := by
    intro X
    have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp [Matrix.smul_single]
    calc ‖G X‖ = ‖∑ i, ∑ j, X i j • G (Matrix.single i j (1 : ℝ))‖ := by
          conv_lhs => rw [hX]
          simp only [map_sum, map_smul]
      _ ≤ ∑ i, ∑ j, ‖X i j • G (Matrix.single i j (1 : ℝ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, ‖X i j‖ * M := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hMle i j) (norm_nonneg _)
      _ = M * nm X := by
          unfold nm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨M + 1, by positivity, fun y => ?_⟩
  have h1 : G (∑ i, y i • b i) = y := by
    have := LinearMap.congr_fun hG y
    simpa [f, Fintype.linearCombination_apply] using this
  calc ‖y‖ = ‖G (∑ i, y i • b i)‖ := by rw [h1]
    _ ≤ M * nm (∑ i, y i • b i) := hGX _
    _ ≤ (M + 1) * nm (∑ i, y i • b i) := by nlinarith [matrixNorm_nonneg₅ (∑ i, y i • b i)]

theorem lipschitz_nm_sub_le_of_exp_eq_exp_mul_inv {N : ℕ} {X X' Y₀ Z Z' : Mat ℝ N}
    (hX : nm X ≤ 1 / 8) (hX' : nm X' ≤ 1 / 8) (hY₀ : nm Y₀ ≤ 1 / 8)
    (hZ : nm Z ≤ 1 / 4) (hZ' : nm Z' ≤ 1 / 4)
    (e : NormedSpace.exp Z = NormedSpace.exp X * (NormedSpace.exp Y₀)⁻¹)
    (e' : NormedSpace.exp Z' = NormedSpace.exp X' * (NormedSpace.exp Y₀)⁻¹) :
    nm (X - X') ≤ 2 * (nm (1 : Mat ℝ N) + 1) * nm (Z - Z') := by
  have hu : IsUnit (NormedSpace.exp Y₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have hinv : (NormedSpace.exp Y₀)⁻¹ * NormedSpace.exp Y₀ = 1 := Matrix.nonsing_inv_mul _ hu
  have eX : NormedSpace.exp X = NormedSpace.exp Z * NormedSpace.exp Y₀ := by
    rw [e, mul_assoc, hinv, mul_one]
  have eX' : NormedSpace.exp X' = NormedSpace.exp Z' * NormedSpace.exp Y₀ := by
    rw [e', mul_assoc, hinv, mul_one]
  have hdiff : NormedSpace.exp X - NormedSpace.exp X'
      = (NormedSpace.exp Z - NormedSpace.exp Z') * NormedSpace.exp Y₀ := by
    rw [eX, eX', sub_mul]
  have h1 := entryNorm_exp_sub_exp_sub_le hX hX' (by norm_num)
  have h2 := entryNorm_exp_sub_exp_sub_le hZ hZ' (by norm_num)
  have h3 := entryNorm_exp_sub_one_le (X := Y₀) (by linarith)
  have a1 : nm (X - X') ≤ nm (NormedSpace.exp X - NormedSpace.exp X')
      + nm (NormedSpace.exp X - NormedSpace.exp X' - (X - X')) := by
    have := matrixNorm_sub_le (NormedSpace.exp X - NormedSpace.exp X')
      (NormedSpace.exp X - NormedSpace.exp X' - (X - X'))
    simpa using this
  have a2 : nm (NormedSpace.exp Z - NormedSpace.exp Z') ≤ nm (Z - Z')
      + nm (NormedSpace.exp Z - NormedSpace.exp Z' - (Z - Z')) := by
    have := nm_add (Z - Z') (NormedSpace.exp Z - NormedSpace.exp Z' - (Z - Z'))
    simpa using this
  have a3 : nm (NormedSpace.exp Y₀) ≤ nm (NormedSpace.exp Y₀ - 1) + nm (1 : Mat ℝ N) := by
    have := nm_add (NormedSpace.exp Y₀ - 1) 1
    simpa using this
  have a4 : nm (NormedSpace.exp X - NormedSpace.exp X')
      ≤ nm (NormedSpace.exp Z - NormedSpace.exp Z') * nm (NormedSpace.exp Y₀) := by
    rw [hdiff]; exact matrixNorm_mul_le₄ _ _
  have n0 := matrixNorm_nonneg₅ (Z - Z')
  have n1 := matrixNorm_nonneg₅ (1 : Mat ℝ N)
  have n2 := matrixNorm_nonneg₅ (NormedSpace.exp Z - NormedSpace.exp Z')
  have a5 : nm (NormedSpace.exp X - NormedSpace.exp X')
      ≤ (3 / 2 * nm (Z - Z')) * (1 / 4 + nm (1 : Mat ℝ N)) :=
    a4.trans (mul_le_mul (by linarith) (by linarith) (matrixNorm_nonneg₅ _) (by linarith))
  nlinarith

theorem volume_piece {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hb : LinearIndependent ℝ b) (hW : (lin b : Set _) = stabL W) : ∃ δ₀ C : ℝ, 0 < δ₀ ∧
    ∀ k, IsSymplecticMatrix k → ∃ ζ₀ > (0 : ℝ), ∀ (ζ : ℝ) (y₀ : Fin d → ℝ), 0 < ζ → ζ ≤ ζ₀ → ‖y₀‖ ≤ δ₀ →
      MeasureTheory.volume {y : Fin d → ℝ | ‖y‖ ≤ δ₀ ∧ nm (k * (eb b y * (eb b y₀)⁻¹) * k⁻¹ - 1) ≤ ζ}
        ≤ ENNReal.ofReal (C * ζ ^ d * Real.exp (-uu b k)) := by
  classical
  obtain ⟨ε, hε, hlog⟩ := exists_log_stab ℝ g J
  obtain ⟨C₁, hC₁⟩ := volume_frame_ball (g + g) d
  obtain ⟨cA, hcA0, hcA⟩ := exists_norm_le_mul_nm_sum_smul hb
  set cB : ℝ := ∑ i, nm (b i) + 1 with hcB
  have hcB0 : 0 < cB := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => matrixNorm_nonneg₅ (b i))
    linarith
  set K : ℝ := cA * (2 * (nm (1 : Mat ℝ (g + g)) + 1) * cB) with hK
  have hK0 : 0 ≤ K := by
    have := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g))
    have : 0 ≤ 2 * (nm (1 : Mat ℝ (g + g)) + 1) * cB := by positivity
    exact mul_nonneg hcA0.le this
  have hδ : 0 < 1 / (8 * cB) := by apply div_pos one_pos; linarith
  refine ⟨1 / (8 * cB), K ^ d * C₁ * 2 ^ d, hδ, ?_⟩
  intro k hk
  have hku : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det _).mp hk.isUnit
  refine ⟨min ε (1 / (8 * (nm k ^ 2 + 1))), lt_min hε (by positivity), ?_⟩
  intro ζ y₀ hζ hζ₀ hy₀
  set S := {y : Fin d → ℝ | ‖y‖ ≤ 1 / (8 * cB) ∧
    nm (k * (eb b y * (eb b y₀)⁻¹) * k⁻¹ - 1) ≤ ζ} with hS
  have hsmall : ∀ y : Fin d → ℝ, ‖y‖ ≤ 1 / (8 * cB) → nm (∑ i, y i • b i) ≤ 1 / 8 := by
    intro y hy
    calc nm (∑ i, y i • b i) ≤ cB * ‖y‖ := nm_sum_smul_le_mul_norm b y
      _ ≤ cB * (1 / (8 * cB)) := mul_le_mul_of_nonneg_left hy hcB0.le
      _ = 1 / 8 := by field_simp
  have hmemL : ∀ y : Fin d → ℝ, (∑ i, y i • b i) ∈ stabL W := by
    intro y
    rw [← hW, SetLike.mem_coe]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let P : (Fin d → ℝ) → (Fin d → ℝ) → Prop := fun y z =>
    NormedSpace.exp (∑ i, z i • b i) = eb b y * (eb b y₀)⁻¹ ∧
      nm (k * (∑ i, z i • b i) * k⁻¹) ≤ 2 * ζ ∧ nm (∑ i, z i • b i) ≤ 1 / 4
  have hex : ∀ y ∈ S, ∃ z, P y z := by
    intro y hy
    have hT : eb b y * (eb b y₀)⁻¹ ∈ stabG W :=
      mul_mem_stabilizerGroup (exp_mem_stabiliser_of_mem_stabiliserLie (hmemL y)) (inv_mem_stabilizerGroup (exp_mem_stabiliser_of_mem_stabiliserLie (hmemL y₀)))
    obtain ⟨Z, hZL, hZe, hZn⟩ := hlog W k _ hk hT (hy.2.trans (hζ₀.trans (min_le_left _ _)))
    have hZlin : Z ∈ lin b := by rw [← SetLike.mem_coe, hW]; exact hZL
    unfold lin at hZlin
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZlin
    subst hz
    have hc2 : nm (k * (∑ i, z i • b i) * k⁻¹) ≤ 2 * ζ := by linarith [hy.2]
    refine ⟨z, hZe, hc2, ?_⟩
    have hconj : k⁻¹ * (k * (∑ i, z i • b i) * k⁻¹) * k = ∑ i, z i • b i := by
      rw [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hku, one_mul, mul_assoc,
        Matrix.nonsing_inv_mul _ hku, mul_one]
    have hnk := matrixNorm_nonneg₅ k
    have hζ' : ζ ≤ 1 / (8 * (nm k ^ 2 + 1)) := hζ₀.trans (min_le_right _ _)
    have hζ'' : ζ * (8 * (nm k ^ 2 + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hζ'
    calc nm (∑ i, z i • b i) = nm (k⁻¹ * (k * (∑ i, z i • b i) * k⁻¹) * k) := by rw [hconj]
      _ ≤ nm k⁻¹ * nm (k * (∑ i, z i • b i) * k⁻¹) * nm k :=
          (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) hnk)
      _ = nm k * nm (k * (∑ i, z i • b i) * k⁻¹) * nm k := by rw [hk.matrixNorm_inv_of_isSymplectic]
      _ ≤ nm k * (2 * ζ) * nm k := by
          apply mul_le_mul_of_nonneg_right _ hnk
          exact mul_le_mul_of_nonneg_left hc2 hnk
      _ ≤ 1 / 4 := by nlinarith [sq_nonneg (nm k)]
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun y => if h : ∃ z, P y z then h.choose else 0
  have hφ : ∀ y ∈ S, P y (φ y) := fun y hy => by
    have h := hex y hy
    simp only [φ, dif_pos h]
    exact h.choose_spec
  have hsub : ∀ u v : Fin d → ℝ, (∑ i, u i • b i) - (∑ i, v i • b i) = ∑ i, (u - v) i • b i := by
    intro u v; simp [sub_smul, Finset.sum_sub_distrib]
  have hlip : ∀ y ∈ S, ∀ y' ∈ S, ‖y - y'‖ ≤ K * ‖φ y - φ y'‖ := by
    intro y hy y' hy'
    obtain ⟨e, -, hz⟩ := hφ y hy
    obtain ⟨e', -, hz'⟩ := hφ y' hy'
    have key := lipschitz_nm_sub_le_of_exp_eq_exp_mul_inv (X := ∑ i, y i • b i) (X' := ∑ i, y' i • b i)
      (Y₀ := ∑ i, y₀ i • b i) (hsmall y hy.1) (hsmall y' hy'.1) (hsmall y₀ hy₀) hz hz' e e'
    rw [hsub, hsub] at key
    have n1 := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g))
    calc ‖y - y'‖ ≤ cA * nm (∑ i, (y - y') i • b i) := hcA _
      _ ≤ cA * (2 * (nm (1 : Mat ℝ (g + g)) + 1) * nm (∑ i, (φ y - φ y') i • b i)) :=
          mul_le_mul_of_nonneg_left key hcA0.le
      _ ≤ cA * (2 * (nm (1 : Mat ℝ (g + g)) + 1) * (cB * ‖φ y - φ y'‖)) := by
          apply mul_le_mul_of_nonneg_left _ hcA0.le
          exact mul_le_mul_of_nonneg_left (nm_sum_smul_le_mul_norm b _) (by positivity)
      _ = K * ‖φ y - φ y'‖ := by rw [hK]; ring
  have hSsub : S ⊆ Function.invFunOn φ S '' (φ '' S) := by
    intro y hy
    refine ⟨φ y, ⟨y, hy, rfl⟩, ?_⟩
    have hmem : ∃ x ∈ S, φ x = φ y := ⟨y, hy, rfl⟩
    have := hlip _ (Function.invFunOn_mem hmem) y hy
    rw [Function.invFunOn_eq hmem, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hLip : LipschitzOnWith (Real.toNNReal K) (Function.invFunOn φ S) (φ '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    obtain ⟨y, hy, rfl⟩ := hu
    obtain ⟨y', hy', rfl⟩ := hv
    have m1 : ∃ x ∈ S, φ x = φ y := ⟨y, hy, rfl⟩
    have m2 : ∃ x ∈ S, φ x = φ y' := ⟨y', hy', rfl⟩
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm, dist_eq_norm]
    have := hlip _ (Function.invFunOn_mem m1) _ (Function.invFunOn_mem m2)
    rwa [Function.invFunOn_eq m1, Function.invFunOn_eq m2] at this
  have hImg : φ '' S ⊆ {z : Fin d → ℝ | nm (k * (∑ i, z i • b i) * k⁻¹) ≤ 2 * ζ} := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hφ y hy).2.1
  have hvolT := hC₁ b k (2 * ζ) hb hk.isUnit (by linarith)
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hH : (μH[(d : ℝ)] : Measure (Fin d → ℝ)) = volume := by
    simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin d))
  calc volume S ≤ volume (Function.invFunOn φ S '' (φ '' S)) := measure_mono hSsub
    _ = μH[(d : ℝ)] (Function.invFunOn φ S '' (φ '' S)) := by rw [hH]
    _ ≤ (Real.toNNReal K : ℝ≥0∞) ^ (d : ℝ) * μH[(d : ℝ)] (φ '' S) :=
        hLip.hausdorffMeasure_image_le hd
    _ = (Real.toNNReal K : ℝ≥0∞) ^ (d : ℝ) * volume (φ '' S) := by rw [hH]
    _ ≤ (Real.toNNReal K : ℝ≥0∞) ^ (d : ℝ)
          * ENNReal.ofReal (C₁ * (2 * ζ) ^ d * Real.exp (-uu b k)) := by
        gcongr
        exact (measure_mono hImg).trans hvolT
    _ = ENNReal.ofReal (K ^ d * C₁ * 2 ^ d * ζ ^ d * Real.exp (-uu b k)) := by
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK0,
          ← ENNReal.ofReal_pow hK0, ← ENNReal.ofReal_mul (pow_nonneg hK0 _)]
        congr 1
        ring

end lmC32

end MumfordTateTateForms
