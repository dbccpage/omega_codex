import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.ArchimedeanFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

theorem exists_uniform_bound_Ew (Φ v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {a | IsUnit a.det})
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (hΦ : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
      Φ (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ)
    (κ : ℕ) (hbd : ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map star = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map star)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (p : ℝ) (l : List (Matrix (Fin N) (Fin N) ℂ)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Matrix (Fin N) (Fin N) ℂ,
      S * S.map star = 1 → ContDiffOn ℝ ∞ (ArchimedeanDeterminantFactor p Φ S) (invertibleMatrices₂ N) ∧
      ‖iteratedRightLieDeriv l (ArchimedeanDeterminantFactor p Φ S) 1‖ ≤ K * ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ)) := by
  choose Cb hCb using hbd
  obtain ⟨K0, hK0, hK⟩ := derBound (N := N) l
  let V : Set (Matrix (Fin N) (Fin N) ℂ) := {Y | IsUnit (1 + Y).det}
  have hV : IsOpen V := isOpen_invertibleMatrices.preimage (continuous_const.add continuous_id)
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ V := by simp [V]
  have hmap : Set.MapsTo (fun Y : Matrix (Fin N) (Fin N) ℂ => 1 + Y) V (invertibleMatrices₂ N) := fun Y hY => hY
  have isAffineOpen_coverInter : ContDiff ℝ ∞ (fun Y : Matrix (Fin N) (Fin N) ℂ => 1 + Y) := contDiff_const.add contDiff_id
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y => hq p (1 + Y)
  have hf : ContDiffOn ℝ ∞ f V := (contDiffOn_hq p).comp isAffineOpen_coverInter.contDiffOn hmap
  let Hf : ℕ → ℝ := fun a => ‖iteratedFDeriv ℝ a f 0‖
  refine ⟨K0 * ∑ i ∈ Finset.range (l.length + 1), ∑ a ∈ Finset.range (i + 1),
      (i.choose a : ℝ) * Hf a * |Cb (i - a)|, ?_, fun S hS => ?_⟩
  · exact mul_nonneg hK0 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (abs_nonneg _))
  have hGS := contDiffOn_comp_inv_mul_mul_map_star Φ v hv μ hΦ S hS
  have hG : ContDiffOn ℝ ∞ (ArchimedeanDeterminantFactor p Φ S) (invertibleMatrices₂ N) := (contDiffOn_hq p).mul hGS
  refine ⟨hG, (hK _ hG).trans ?_⟩
  set m := ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ))
  have hm : 0 ≤ m := Real.rpow_nonneg (mnorm_nonneg S) _
  let g : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y => Φ ((1 + Y)⁻¹ * S * (1 + Y).map star)
  have hg : ContDiffOn ℝ ∞ g V := hGS.comp isAffineOpen_coverInter.contDiffOn hmap
  have hi : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun Y => ArchimedeanDeterminantFactor p Φ S (1 + Y)) 0‖ ≤
      (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Hf a * |Cb (i - a)|) * m := by
    intro i
    have e : (fun Y => ArchimedeanDeterminantFactor p Φ S (1 + Y)) = fun Y => f Y * g Y := rfl
    rw [e, ← iteratedFDerivWithin_of_isOpen i hV h0]
    refine (norm_iteratedFDerivWithin_mul_le hf hg hV.uniqueDiffOn h0 (n := i)
      (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [iteratedFDerivWithin_of_isOpen a hV h0, iteratedFDerivWithin_of_isOpen (i - a) hV h0]
    have h1 : ‖iteratedFDeriv ℝ (i - a) g 0‖ ≤ |Cb (i - a)| * m :=
      (hCb (i - a) S hS).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
    calc (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a f 0‖ * ‖iteratedFDeriv ℝ (i - a) g 0‖
        ≤ (i.choose a : ℝ) * Hf a * (|Cb (i - a)| * m) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = (i.choose a : ℝ) * Hf a * |Cb (i - a)| * m := by ring
  calc K0 * ∑ i ∈ Finset.range (l.length + 1), ‖iteratedFDeriv ℝ i (fun Y => ArchimedeanDeterminantFactor p Φ S (1 + Y)) 0‖
      ≤ K0 * ∑ i ∈ Finset.range (l.length + 1),
          (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Hf a * |Cb (i - a)|) * m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) hK0
    _ = _ := by rw [← Finset.sum_mul]; ring

end ArtinGaloisProofs.BlockRightDerivatives
