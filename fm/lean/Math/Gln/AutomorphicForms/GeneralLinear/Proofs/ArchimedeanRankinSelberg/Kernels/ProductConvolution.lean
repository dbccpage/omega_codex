import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.ProductFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionMerge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure (modulus_mul₇ md_pos modulus_nonneg₅ continuous_modulus_rclike)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {r : ℕ}

theorem kernelDecay_foldConv (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k')) (ks : List (𝕜ˣ → ℂ)) :
    ∀ k, IsRapidDecayAtZeroAndInfinity k → (∀ k' ∈ ks, IsRapidDecayAtZeroAndInfinity k') → IsRapidDecayAtZeroAndInfinity (cvF μ (k :: ks)) := by
  induction ks with
  | nil => intro k hk _; exact hk
  | cons k' ks ih =>
    intro k hk h
    exact (hcv _ _ hk (ih k' (h k' (by simp)) fun q hq => h q (by simp [hq]))).2

theorem foldConv_cons_cons (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
    (has : ∀ k k' k'' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k''))
    (k0 k1 : 𝕜ˣ → ℂ) (ks : List (𝕜ˣ → ℂ)) (h0 : IsRapidDecayAtZeroAndInfinity k0) (h1 : IsRapidDecayAtZeroAndInfinity k1) (h : ∀ k' ∈ ks, IsRapidDecayAtZeroAndInfinity k') : cvF μ (k0 :: k1 :: ks) = cvF μ (cvU μ k0 k1 :: ks) := by
  cases ks with
  | nil => rfl
  | cons k2 ks => exact (has _ _ _ h0 h1 (kernelDecay_foldConv μ hcv ks k2 (h k2 (by simp)) fun q hq => h q (by simp [hq]))).symm

theorem ofFn_m (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
    (has : ∀ k k' k'' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k''))
    (κ : Fin (r + 2) → 𝕜ˣ → ℂ) (hκ : ∀ i, IsRapidDecayAtZeroAndInfinity (κ i)) : cvF μ (List.ofFn κ) = cvF μ (List.ofFn (mk μ κ)) := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := mk μ κ)]
  simp only [mk, Fin.cons_zero, Fin.cons_succ]
  exact foldConv_cons_cons μ hcv has _ _ _ (hκ _) (hκ _) fun k' hk' => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hk'
    exact hκ _

theorem prod_m {X : Type} (l : Fin (r + 2) → X → 𝕜ˣ) (x : X) : ∏ i, l i x = ∏ i, ml l i x := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun i => ml l i x)]
  simp only [ml, Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem int_m {X : Type} (l : Fin (r + 2) → X → 𝕜ˣ) (σ : Fin (r + 1) → ℝ) (x : X) :
    ∏ i, md (ml l i x).val ^ σ i = ∏ i, md (l i x).val ^ (Fin.cons (α := fun _ => ℝ) (σ 0) σ : Fin (r + 2) → ℝ) i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun i => md (l i x).val ^ (Fin.cons (α := fun _ => ℝ) (σ 0) σ : Fin (r + 2) → ℝ) i)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ (f := fun i : Fin (r + 1) => md (l i.succ x).val ^ σ i)]
  simp only [ml, Fin.cons_zero, Fin.cons_succ]
  rw [Units.val_mul, modulus_mul₇, Real.mul_rpow (modulus_nonneg₅ _) (modulus_nonneg₅ _), mul_assoc]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → KernelProductIntegralMerge := by
  intro hch hhu hcv0 𝕜 _ _ _ μ hμ r X Y _ _ α β _ _ U V l l' κ κ' σ₁ σ₂ ε hε
  obtain ⟨hb, ν, hνH, hν⟩ := hhu 𝕜 μ hμ
  have hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k') := fun k k' h h' => ⟨(hcv0 𝕜 μ hμ k k' h h').1, (hcv0 𝕜 μ hμ k k' h h').2.1⟩
  have has : ∀ k k' k'' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k'') :=
    fun k k' k'' h h' h'' => (hcv0 𝕜 μ hμ k k' h h').2.2.2.2.2 k'' h''
  have hrf : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a / t) := fun k hk a => ((hch 𝕜).2.2.2.2.2.2.2 k hk).2.2.2.1 a
  induction r with
  | zero =>
    intro _ _ _ h a
    have := h fun _ => a
    simpa [cvF] using this
  | succ r ih =>
    intro hp h1 h2 h a
    have hc : ∀ (s : ℝ) (i : Fin (r + 2)), |(fun _ => s : Fin (r + 2) → ℝ) i - s| < ε := fun s i => by simpa using hε
    rw [ofFn_m μ hcv has κ fun i => (hp i).2.2.1, ofFn_m μ hcv has κ' fun i => (hp i).2.2.2]
    simp only [prod_m]
    refine ih (ml l) (ml l') (mk μ κ) (mk μ κ') (fun i => ?_) (fun σ hσ => ?_) (fun σ hσ => ?_) (fun b => ?_) a
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [ml, mk, Fin.cons_zero]
        exact ⟨(hp _).1.mul (hp _).1, (hp _).2.1.mul (hp _).2.1, (hcv _ _ (hp _).2.2.1 (hp _).2.2.1).2, (hcv _ _ (hp _).2.2.2 (hp _).2.2.2).2⟩
      · simp only [ml, mk, Fin.cons_succ]; exact hp _
    · simp only [int_m]
      exact h1 _ fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> exact hσ _
    · simp only [int_m]
      exact h2 _ fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> exact hσ _
    · rw [side μ ν hν hcv hrf α U l κ σ₁ (fun i => (hp i).1) (fun i => (hp i).2.2.1) (h1 _ (hc σ₁)) b,
        side μ ν hν hcv hrf β V l' κ' σ₂ (fun i => (hp i).2.1) (fun i => (hp i).2.2.2) (h2 _ (hc σ₂)) b]
      exact integral_congr_ae (Eventually.of_forall fun u => h (mA b u))

end GeneralLinearForms.Proofs₂.KernelConvolutionMerge
