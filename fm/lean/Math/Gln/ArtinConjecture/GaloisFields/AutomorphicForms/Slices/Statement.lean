import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def SlMin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → (y r)⁻¹ ≤ t.Q

def SlLoc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → ∃ (L' : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L' ∧
      (L' : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
      (g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧ Lev L' ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧
      (g.Z r).Sob j (C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M)) ((g.Z r).P (slice g _ r (Φa * Φf) M t))

def SlCnt : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ x ≥ (1 : ℝ), {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.Finite ∧
      ({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℝ) ≤ C * (Lv * x) ^ O'

def SlSum : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    HasSum (fun t : ValuationSlice k => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g _ r (Φa * Φf) M t)) 1) (GeometricRankTerm g _ r (Φa * Φf))

end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem sobolev_mono_bound {k : Fld} [NumberField k] [IsCMField k] {r j : ℕ} (Z : Fix k r) {B B' : ℝ} {w : RamanujanSelberg.G k r → ℂ}
    (h : Z.Sob j B w) (hB : B ≤ B') : Z.Sob j B' w := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := h l hl
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal hB), h3⟩

theorem Q_nonneg {k : Fld} [NumberField k] [IsCMField k] (t : ValuationSlice k) : 0 ≤ t.Q := by
  unfold ValuationSlice.Q Finsupp.prod
  exact Finset.prod_nonneg fun v _ => zpow_nonneg (by unfold RamanujanSelberg.q; positivity) _

theorem bound_mono {C C' O O' X : ℝ} (hX : 1 ≤ X) (hC : C ≤ C') (hC' : 0 ≤ C') (hO : O ≤ O') :
    C * X ^ O ≤ C' * X ^ O' :=
  (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hO) hC')

theorem assemble (hA : ArtinGalois.AutomorphicHeckeAnalysis.SlMin) (hB : ArtinGalois.AutomorphicHeckeAnalysis.SlLoc) (hC : ArtinGalois.AutomorphicHeckeAnalysis.SlCnt) (hD : ArtinGalois.AutomorphicHeckeAnalysis.SlSum) :
    ArtinGalois.SliceCentralCharacter.SliceN := by
  intro k _ _ g n j hk
  obtain ⟨MA, hA⟩ := hA k g n j hk
  obtain ⟨OB, MB, hB⟩ := hB k g n j hk
  obtain ⟨OC, MC, hC⟩ := hC k g n j hk
  obtain ⟨MD, hD⟩ := hD k g n j hk
  refine ⟨max OB OC, max (max MA MB) (max MC MD), fun M₀ hM₀ => ?_⟩
  obtain ⟨κA, hA⟩ := hA M₀ (by simp only [ge_iff_le, max_le_iff] at hM₀ ⊢; exact hM₀.1.1)
  obtain ⟨κB, hB⟩ := hB M₀ (by simp only [ge_iff_le, max_le_iff] at hM₀ ⊢; exact hM₀.1.2)
  obtain ⟨κC, hC⟩ := hC M₀ (by simp only [ge_iff_le, max_le_iff] at hM₀ ⊢; exact hM₀.2.1)
  obtain ⟨κD, hD⟩ := hD M₀ (by simp only [ge_iff_le, max_le_iff] at hM₀ ⊢; exact hM₀.2.2)
  refine ⟨max (max κA κB) (max κC κD), fun κ hκ l Φa ha M h1 h2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hκ
  have hA := hA κ hκ.1.1 l Φa ha M h1 h2
  obtain ⟨CB, hB⟩ := hB κ hκ.1.2 l Φa ha M h1 h2
  obtain ⟨CC, hC⟩ := hC κ hκ.2.1 l Φa ha M h1 h2
  have hD := hD κ hκ.2.2 l Φa ha M h1 h2
  refine ⟨max (max CB CC) 0, fun Φf B Lv y hB1 hdep hsz r hr => ?_⟩
  have hA := hA Φf B Lv y hB1 hdep hsz r hr
  have hB := hB Φf B Lv y hB1 hdep hsz r hr
  have hC := hC Φf B Lv y hB1 hdep hsz r hr
  have hD := hD Φf B Lv y hB1 hdep hsz r hr
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hsz.pos
  have hC0 : (0 : ℝ) ≤ max (max CB CC) 0 := le_max_right _ _
  have hCB : CB ≤ max (max CB CC) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hCC : CC ≤ max (max CB CC) 0 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨fun t ht => ⟨hA t ht, ?_⟩, fun x hx => ?_, hD⟩
  · obtain ⟨L', Sg, hL0, hL, hU, hH, hLev, hS⟩ := hB t ht
    have hX : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv (le_max_left _ _)
    refine ⟨L', Sg, hL0, hL.trans (bound_mono hX hCB hC0 (le_max_left _ _)), hU, hH, hLev, sobolev_mono_bound _ hS ?_⟩
    have hq : 0 ≤ t.Q ^ (-M) := Real.rpow_nonneg (Q_nonneg t) _
    have := bound_mono hX hCB hC0 (le_max_left OB OC)
    have hB0 : (0 : ℝ) ≤ B := by linarith
    calc CB * B * (↑Lv * max 1 t.Q) ^ OB * t.Q ^ (-M) = (CB * (↑Lv * max 1 t.Q) ^ OB) * B * t.Q ^ (-M) := by ring
      _ ≤ (max (max CB CC) 0 * (↑Lv * max 1 t.Q) ^ max OB OC) * B * t.Q ^ (-M) := by gcongr
      _ = _ := by ring
  · obtain ⟨hf, hn⟩ := hC x hx
    exact ⟨hf, hn.trans (bound_mono (one_le_mul_of_one_le_of_one_le hLv hx) hCC hC0 (le_max_right _ _))⟩

end ArtinGaloisProofs.SliceMinorEstimates
