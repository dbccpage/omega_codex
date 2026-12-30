import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Lemmas

open Filter Complex Matrix MeasureTheory
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseCase
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries

theorem exists_frequently_le_in_strip (Mf : ℂ → ℕ) (x0 : ℝ) : ∃ (q : ℕ) (z₀ : ℂ), x0 ≤ z₀.re ∧ z₀.re ≤ x0 + 1 ∧
    ∃ᶠ z in 𝓝[≠] z₀, x0 ≤ z.re ∧ z.re ≤ x0 + 1 ∧ Mf z ≤ q := by
  obtain ⟨K, hKd⟩ : ∃ K : Set ℂ, K = (fun x : ℝ => (x : ℂ)) '' Set.Icc x0 (x0 + 1) := ⟨_, rfl⟩
  have hK : IsCompact K := by rw [hKd]; exact isCompact_Icc.image Complex.continuous_ofReal
  have hKre : ∀ z ∈ K, x0 ≤ z.re ∧ z.re ≤ x0 + 1 := by
    rw [hKd]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hinf : ∃ q, {z | z ∈ K ∧ Mf z ≤ q}.Infinite := by
    by_contra h
    push Not at h
    have h1 : K ⊆ ⋃ q, {z | z ∈ K ∧ Mf z ≤ q} := fun z hz => Set.mem_iUnion.2 ⟨Mf z, hz, le_rfl⟩
    have h2 : K.Countable := (Set.countable_iUnion fun q => (h q).countable).mono h1
    rw [hKd] at h2
    have h3 : (Set.Icc x0 (x0 + 1)).Countable :=
      Set.countable_of_injective_of_countable_image (Complex.ofReal_injective.injOn) h2
    have h4 := Cardinal.Real.Ioo_countable_iff.1 (h3.mono Set.Ioo_subset_Icc_self)
    linarith
  obtain ⟨q, hq⟩ := hinf
  obtain ⟨z₀, hz₀, hacc⟩ := hq.exists_accPt_of_subset_isCompact hK fun z hz => hz.1
  exact ⟨q, z₀, (hKre z₀ hz₀).1, (hKre z₀ hz₀).2,
    (accPt_iff_frequently_nhdsNE.1 hacc).mono fun z hz => ⟨(hKre z hz.1).1, (hKre z hz.1).2, hz.2⟩⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem one_le_size₂ (x : GL (Fin n) 𝕜) : 1 ≤ bn x := by
  unfold bn
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem bound_one_one : HasEntriesBoundedBy 1 (1 : GL (Fin n) 𝕜) := by
  intro a b
  have h1 : (1 : GL (Fin n) 𝕜).inv = 1 := rfl
  rw [h1, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

theorem transpose_inv_one_eq_one : transposeInverse₃ (1 : GL (Fin n) 𝕜) = 1 := by
  apply Units.ext
  show (1 : GL (Fin n) 𝕜).invᵀ = 1
  have h1 : (1 : GL (Fin n) 𝕜).inv = 1 := rfl
  rw [h1, transpose_one]

theorem characterSignPow_ne_zero (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (X : List CharacterEntry) : ArchimedeanRankinSelberg.characterSignPow 𝕜 n X ≠ 0 := by
  unfold ArchimedeanRankinSelberg.characterSignPow
  refine pow_ne_zero _ (List.prod_ne_zero fun h => ?_)
  obtain ⟨x, _, hx⟩ := List.mem_map.1 h
  exact ((((hch 𝕜).2.2.2.1 x).2.2 (-1) 1).2.1) hx

theorem pow_mono' {B C : ℝ} {M q : ℕ} (hB : 1 ≤ B) (hMq : M ≤ q) : C * B ^ M ≤ |C| * B ^ q :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ hB hMq) (by positivity) (abs_nonneg C)

theorem IG_zero_eq [MeasurableSpace 𝕜] (μ : Measure 𝕜) : GeneralLinearIntegral (n := n) μ (fun _ => (0 : ℂ)) = 0 := by
  simp [GeneralLinearIntegral, ex0]

end GeneralLinearForms.Proofs₂.RankinSelbergBaseCase
