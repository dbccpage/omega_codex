import Gln.ArtinConjecture.GaloisFields.PadicGroups.TestFunctionsFixed.TwistInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalTestFunctions
open ArtinGalois.EllipticWhittakerLocal

theorem norm_upperLeftBlockEmbed_sub_one_le {x : LocalCorrespondence.LF} (N : ℕ) {r : ℕ} (u : Matrix (Fin r) (Fin r) x.K) (b : ℕ)
    (hu : ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent u b) (i j : Fin N) :
    ‖(ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed N u - 1) i j‖ ≤ (x.q : ℝ) ^ (-(b : ℤ)) := by
  have hpos : (0 : ℝ) ≤ (x.q : ℝ) ^ (-(b : ℤ)) := by positivity
  simp only [ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : i.val < r ∧ j.val < r
  · rw [dif_pos h1]
    have := hu.2.2 ⟨i, h1.1⟩ ⟨j, h1.2⟩
    rw [Matrix.sub_apply, Matrix.one_apply] at this
    by_cases hij : i = j
    · subst hij; simpa using this
    · have hne : (⟨i, h1.1⟩ : Fin r) ≠ ⟨j, h1.2⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [if_neg hne] at this; rw [if_neg hij]; exact this
  · rw [dif_neg h1]
    split_ifs <;> simp

section split
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem test_tw (Q : QS G) {m : ℕ} {ω₀ ω' χ : Q.x.Kˣ →* ℂˣ} (hχ : IsUnramifiedLocalCharacter χ)
    {Φ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hT : Q.Test ω₀ Φ₀) (hrel : ∀ z, ω' z = ω₀ z * χ⁻¹ z ^ (m + 1)) :
    Q.Test ω' (fun s => cm χ⁻¹ s * Φ₀ s) := by
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCu, hsupp⟩, hz⟩ := hT
  refine ⟨⟨V ∩ {M | ‖M.det‖ = 1}, Filter.inter_mem hV norm_det_eq_one_mem_nhds_one, ?_⟩, ⟨C, hC, hCu, ?_⟩, ?_⟩
  · intro s g₁ g₂ h1 h2 _ _
    exact inv_tw Q χ hχ hinv s g₁ g₂ h1.1 h2.1 h1.2 h2.2
  · intro s hs
    exact hsupp s (right_ne_zero_of_mul hs)
  · intro z s
    simp only
    rw [cm_smul, hz, hrel, Units.val_mul, Units.val_pow_eq_pow_val]; ring
end split

theorem ySf_main : ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalTestFunctionFinitePlaces := by
  intro hL m F k _ _ _ _ _ G Q hND hNDy σ₁ σ₂ hSC hg1 hg2 hD
  by_cases hex : ∃ (χ₀ : Q.x.Kˣ →* ℂˣ) (σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)) (ω₀' : Q.x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ₀ ∧
      σ₁.IsDetCharacterTwist χ₀ σ₁' ∧ σ₂.IsDetCharacterTwist χ₀⁻¹ σ₂' ∧ σ₂'.IsCentralCharacter ω₀' ∧ ∀ z, ‖(ω₀' z : ℂ)‖ = 1
  swap
  · exact ⟨0, fun χ σ₁' σ₂' ω hχ h1 h2 hc hu => absurd ⟨χ, σ₁', σ₂', ω, hχ, h1, h2, hc, hu⟩ hex⟩
  obtain ⟨χ₀, σ₁₀, σ₂₀, ω₀', hχ₀, h10, h20, hc0, hu0⟩ := hex
  have hcc : σ₂.IsCentralCharacter (χ₀ ^ (m + 1) * ω₀') := by
    have := cc_tw' (ArtinGaloisProofs.FamilyCount.isTw_symm h20) hc0
    convert this using 3
    ext z; simp
  obtain ⟨W₁, hW₁, W₂, hW₂, h11, h21, hT, hWP, -⟩ :=
    hL.fix F k G Q m hND hNDy σ₁ σ₂ (χ₀ ^ (m + 1) * ω₀') hSC hg1 hg2 hcc hD
  have hT' := hT
  obtain ⟨⟨V, hV, hinv⟩, ⟨C₀, hC₀, hCu, hsupp⟩, -⟩ := hT'
  obtain ⟨a₀, ha₀⟩ := ex_level (V ∩ {M | ‖M.det‖ = 1}) (Filter.inter_mem hV norm_det_eq_one_mem_nhds_one)
  obtain ⟨M₀, hM₀⟩ := cpt_bd C₀ hC₀ hCu
  obtain ⟨a₁, ha₁⟩ := pow_unbounded_of_one_lt M₀ (q1 (x := Q.x))
  have hy : ∀ r (h : r ≤ m + 1), ∃ y : ℝ, ∀ c ∈ C₀,
      ‖ArtinGalois.KA.lowMinor c r h‖ * ‖ArtinGalois.KA.lowMinor c⁻¹ r h‖ ≤ y := fun r h => cpt_minor C₀ hC₀ hCu r h
  choose y hy using hy
  let yy : ℕ → ℝ := fun r => if h : r ≤ m + 1 then y r h else 0
  have hrel0 : ∀ z, ω₀' z = (χ₀ ^ (m + 1) * ω₀') z * χ₀⁻¹ z ^ (m + 1) :=
    ArtinGaloisProofs.FamilyCount.isTw_cc h20 hcc hc0
  obtain ⟨B₀, hB₀⟩ := bdd_of_test Q (test_tw Q hχ₀ hT hrel0) hu0
  have hY : ∀ r, yy r ≤ ∑ r ∈ Finset.range (m + 2), |yy r| := by
    intro r
    by_cases hr : r ≤ m + 1
    · exact le_trans (le_abs_self _) (Finset.single_le_sum (f := fun r => |yy r|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega)))
    · have : yy r = 0 := by simp only [yy, dif_neg hr]
      rw [this]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hY0 : 0 ≤ ∑ r ∈ Finset.range (m + 2), |yy r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max B₀ 0 + ((a₀ + a₁ : ℕ) : ℝ) + ∑ r ∈ Finset.range (m + 2), |yy r|, ?_⟩
  intro χ σ₁' σ₂' ω hχ h1 h2 hc hu
  have hrel : ∀ z, ω z = (χ₀ ^ (m + 1) * ω₀') z * χ⁻¹ z ^ (m + 1) := ArtinGaloisProofs.FamilyCount.isTw_cc h2 hcc hc
  have hnorm : ∀ z, ‖(χ⁻¹ z : ℂ)‖ = ‖(χ₀⁻¹ z : ℂ)‖ := norm_chi_eq hrel hrel0 hu hu0
  have hPhi : Q.SplitTestFunctionOfWhittaker (twW χ W₁) (twW χ⁻¹ W₂) = fun s => cm χ⁻¹ s * Q.SplitTestFunctionOfWhittaker W₁ W₂ s :=
    funext (whittakerPairFunction_twist Q χ W₁ W₂)
  have hq1 : (1 : ℝ) ≤ Q.x.q := le_of_lt q1
  have hlev : ∀ g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K, ∀ b : ℕ, a₀ ≤ b →
      (∀ i j, ‖(g - 1) i j‖ ≤ (Q.x.q : ℝ) ^ (-(b : ℤ))) → g ∈ V ∧ ‖g.det‖ = 1 := by
    intro g b hb hg
    exact ha₀ g fun i j => le_trans (hg i j) (zpow_le_zpow_right₀ hq1 (by omega))
  refine ⟨twW χ W₁, twist_mem_whittakerModel h1 hW₁, twW χ⁻¹ W₂, twist_mem_whittakerModel h2 hW₂, ?_, ?_, ?_, ?_,
    whittakerModel_smooth (twist_mem_whittakerModel h1 hW₁), whittakerModel_smooth (twist_mem_whittakerModel h2 hW₂), ?_⟩
  · simp [twW, h11]
  · simp [twW, h21]
  · rw [hPhi]; exact test_tw Q hχ hT hrel
  · intro g₁ g₂; rw [hPhi, whittakerTransform_twist, hWP]; simp only [twW]; ring
  refine ⟨max B₀ 0, a₀ + a₁, yy, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun r => ?_, ?_⟩
  · intro s
    rw [hPhi]; simp only
    rw [norm_mul, norm_cm χ⁻¹ χ₀⁻¹ hnorm, ← norm_mul]
    exact le_trans (hB₀ s) (le_max_left _ _)
  · intro s g₁ g₂ hg₁ hg₂
    rw [hPhi]
    have e1 := hlev g₁ (a₀ + a₁) (by omega) hg₁.2.2
    have e2 := hlev g₂ (a₀ + a₁) (by omega) hg₂.2.2
    exact inv_tw Q χ hχ hinv s g₁ g₂ e1.1 e2.1 e1.2 e2.2
  · intro s hs
    rw [hPhi] at hs
    obtain ⟨hsu, z, hzC⟩ := hsupp s (right_ne_zero_of_mul hs)
    have hqa : M₀ ≤ (Q.x.q : ℝ) ^ (a₀ + a₁) :=
      le_trans (le_of_lt ha₁) (pow_le_pow_right₀ hq1 (by omega))
    refine ⟨hsu, z, fun i j => le_trans (hM₀ _ hzC i j).1 hqa, fun i j => ?_⟩
    rw [← inv_smul_u]
    exact le_trans (hM₀ _ hzC i j).2 hqa
  · intro s hs r hr h1r h2r
    rw [hPhi] at hs
    obtain ⟨hsu, z, hzC⟩ := hsupp s (right_ne_zero_of_mul hs)
    have hb := hy r hr _ hzC
    rw [inv_smul_u, lowMinor_smul, lowMinor_smul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv] at hb
    have hne : ‖(z : Q.x.K)‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact z.ne_zero
    have hz1 : ‖(z : Q.x.K)‖ ^ r * ‖(z : Q.x.K)‖⁻¹ ^ r = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    have : yy r = y r hr := by simp only [yy, dif_pos hr]
    rw [this]
    calc ‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖
        = (‖(z : Q.x.K)‖ ^ r * ‖(z : Q.x.K)‖⁻¹ ^ r) * (‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖) := by
          rw [hz1, one_mul]
      _ = ‖(z : Q.x.K)‖ ^ r * ‖ArtinGalois.KA.lowMinor s r hr‖ * (‖(z : Q.x.K)‖⁻¹ ^ r * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖) := by ring
      _ ≤ y r hr := hb
  · have : (0 : ℝ) ≤ ((a₀ + a₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have : (0 : ℝ) ≤ max B₀ 0 := le_max_right _ _
    push_cast; linarith
  · have := hY r
    have : (0 : ℝ) ≤ max B₀ 0 := le_max_right _ _
    have : (0 : ℝ) ≤ ((a₀ + a₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · intro r hr s u₁ u₂ hu₁ hu₂
    rw [hPhi]
    have hC : (a₀ : ℕ) ≤ ⌈max B₀ 0 + ((a₀ + a₁ : ℕ) : ℝ) + ∑ r ∈ Finset.range (m + 2), |yy r|⌉₊ := by
      have : (0 : ℝ) ≤ max B₀ 0 := le_max_right _ _
      have h3 : ((a₀ : ℕ) : ℝ) ≤ max B₀ 0 + ((a₀ + a₁ : ℕ) : ℝ) + ∑ r ∈ Finset.range (m + 2), |yy r| := by
        push_cast; have : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg _; linarith
      exact Nat.cast_le.mp (le_trans h3 (Nat.le_ceil _))
    have e1 := hlev _ _ hC (norm_upperLeftBlockEmbed_sub_one_le (m + 1) u₁ _ hu₁)
    have e2 := hlev _ _ hC (norm_upperLeftBlockEmbed_sub_one_le (m + 1) u₂ _ hu₂)
    exact inv_tw Q χ hχ hinv s _ _ e1.1 e2.1 e1.2 e2.2
end ArtinGaloisProofs.TwistedLocalTestFunctions
