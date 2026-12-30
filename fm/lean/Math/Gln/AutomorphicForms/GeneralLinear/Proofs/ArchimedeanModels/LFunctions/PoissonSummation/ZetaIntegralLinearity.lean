import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ZetaIntegralApproximation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem side (ziB : WeightedSupNormZetaIntegralBound) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (σ : ℝ) (hσ : ((n : ℝ) + 1) / 2 ≤ σ) (F : ι → ℕ → Mx n 𝕜 → ℂ) (F' : ι → Mx n 𝕜 → ℂ)
    (cF : ∀ i m, Continuous (F i m)) (cI : ∀ i, Continuous (F' i)) (dI : ∀ i (P : ℕ), ∃ C, ∀ x, ‖F' i x‖ * (1 + ‖x‖) ^ P ≤ C)
    (cl : ∀ i (P : ℕ) (ε : ℝ), 0 < ε → ∃ m₀, ∀ m ≥ m₀, ∀ x, ‖F i m x - F' i x‖ * (1 + ‖x‖) ^ P ≤ ε)
    (mm : (ι → GL (Fin n) 𝕜) → ℂ) (cm : Continuous mm) (K : ℝ) (hK : ∀ x, ‖mm x‖ ≤ K) :
    (∀ s : ℂ, s.re = σ → Integrable (ZIi F' mm s) (Measure.pi fun _ : ι => muM μ n n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ s : ℂ, s.re = σ → ‖ArchimedeanZetaIntegral₃ μ (fun i => F i m) mm s - ArchimedeanZetaIntegral₃ μ F' mm s‖ ≤ ε := by
  obtain ⟨P, C, h⟩ := ziB 𝕜 μ ι n σ hμ hσ
  have hW := (h (InversePowerWeight P) (fun _ => 1) (fun _ => 1) 1 (wt_cont P) continuous_const (wt_bd P) (fun _ => by simp) (σ : ℂ) (by simp)).1
  set Cw := ∫ X, ‖ZIi (InversePowerWeight P) (fun _ => 1) (σ : ℂ) X‖ ∂Measure.pi fun _ : ι => muM μ n n with hCw
  have hCw0 : 0 ≤ Cw := integral_nonneg fun _ => norm_nonneg _
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 1)
  choose Cd hCd using fun i => dI i P
  set B := 1 + ∑ i, |Cd i| with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ i, |Cd i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hCB : ∀ i, Cd i + 1 ≤ B := fun i => by
    have : |Cd i| ≤ ∑ i, |Cd i| := Finset.single_le_sum (f := fun i => |Cd i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (Cd i)]
  have bI : ∀ i x, ‖F' i x‖ * (1 + ‖x‖) ^ P ≤ B := fun i x => (hCd i x).trans (by linarith [hCB i])
  have iI : ∀ s : ℂ, s.re = σ → Integrable (ZIi F' mm s) (Measure.pi fun _ : ι => muM μ n n) := fun s hs => (h F' mm (fun _ => B) K cI cm bI hK s hs).1
  refine ⟨iI, fun ε hε => ?_⟩
  set Gc := Fintype.card ι * B ^ Fintype.card ι * K * Cw with hG
  have hG0 : 0 ≤ Gc := by positivity
  set ε₁ := min 1 (ε / (Gc + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  choose m₀ hm₀ using fun i => cl i P ε₁ hε₁0
  refine ⟨Finset.univ.sup m₀, fun m hm s hs => ?_⟩
  have hd : ∀ i x, ‖F i m x - F' i x‖ * (1 + ‖x‖) ^ P ≤ ε₁ := fun i x => hm₀ i m ((Finset.le_sup (Finset.mem_univ i)).trans hm) x
  have bF : ∀ i x, ‖F i m x‖ * (1 + ‖x‖) ^ P ≤ B := fun i x => by
    have h1 : ‖F i m x‖ ≤ ‖F i m x - F' i x‖ + ‖F' i x‖ := by
      have := norm_add_le (F i m x - F' i x) (F' i x)
      rwa [sub_add_cancel] at this
    have h2 : ‖F i m x‖ * (1 + ‖x‖) ^ P ≤ ‖F i m x - F' i x‖ * (1 + ‖x‖) ^ P + ‖F' i x‖ * (1 + ‖x‖) ^ P := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [hd i x, hCd i x, hCB i, min_le_left 1 (ε / (Gc + 1))]
  have iF := (h (fun i => F i m) mm (fun _ => B) K (fun i => cF i m) cm bF hK s hs).1
  refine (norm_zetaIntegral_sub_le μ P (fun i => F i m) F' mm B ε₁ K hB1 hε₁0.le bF bI hd hK s σ hs hW iF (iI s hs)).trans ?_
  have e : (Fintype.card ι * B ^ Fintype.card ι * ε₁ * K) * Cw = Gc * ε₁ := by rw [hG]; ring
  rw [← hCw, e]
  have h3 : Gc * ε₁ ≤ Gc * (ε / (Gc + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hG0
  have h4 : Gc * (ε / (Gc + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem zetaIntegral_sum (μ : Measure 𝕜) (Ψ : ι → Mx n 𝕜 → ℂ) {J : Type} (S : Finset J) (c : J → ℂ) (m : J → (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ)
    (hi : ∀ j ∈ S, Integrable (ZIi Ψ (m j) s) (Measure.pi fun _ : ι => muM μ n n)) :
    ArchimedeanZetaIntegral₃ μ Ψ (fun x => ∑ j ∈ S, c j * m j x) s = ∑ j ∈ S, c j * ArchimedeanZetaIntegral₃ μ Ψ (m j) s := by
  unfold ArchimedeanZetaIntegral₃
  simp only [← integral_const_mul]
  rw [← integral_finset_sum S fun j hj => (hi j hj).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ZIi]
  by_cases h : ∀ i, IsUnit (of (X i))
  · simp only [h, implies_true, dite_true, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp [h]

end GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
