import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightFiniteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : JacquetFunctionals.St_flat → JacquetFunctionals.St_k1 → JacquetFunctionals.St_k2 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_lin → PrincipalSeriesLowerTriangularValues → St_eqv → PrincipalSeriesTriangularBound → WhittakerBlockPolynomialBound → St_tor → RightTriangularIntegrandBound := by
  intro hflat hk1 hk2 hch _ hflw heqv htb0 hvb htor 𝕜 _ _ _ μ hSD n r hr ν hν X W hl hX hW f hf
  have hμ := hSD.1
  have hprop := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨hWc, hWu, r₀, B₀, M₀, hG⟩ := hW
  have hWd : WTd 1 r₀ B₀ M₀ W := ⟨hWc, hWu, hG⟩
  obtain ⟨c, hc⟩ := hvb 𝕜 n r hr r₀ B₀ M₀
  obtain ⟨Nt, hNt⟩ := htor 𝕜 μ hμ r 1
  obtain ⟨ε, hε, hgap⟩ := gap r (fun i => (X.getD i.val 0).2.re) (getD_re_lt_of_pairwise r X hl hX)
  obtain ⟨S, hS⟩ := Finite.exists_le (fun i : Fin r => (X.getD i.val 0).2.re)
  set Kt : ℕ := c + 0 + (Module.finrank ℝ (Fin r → Fin (n - r - 1) → 𝕜) + 1) + Nt with hKt
  refine ⟨S + 2 * n + Kt, ε, hε, fun σ hσ hσε => ?_⟩
  set v : Fin r → ℂ := fun i => (σ (Fin.rev i) : ℂ) with hv
  set X' : List CharacterEntry := auxiliaryItem₄ X ((1 : ℂ) • v) with hX'
  obtain ⟨Fl, _, _, hFl, hFv⟩ := hflat 𝕜 r X v f hf
  have hF : Fl 1 ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X' := hFl 1
  have hfc : Continuous f := (hk1 𝕜 r f f hf.1 hf.1).1
  have hFK : ∀ o : GL (Fin r) 𝕜, IsUnitaryGL o → Fl 1 o = f o := fun o ho => by
    have u1 : Uni (1 : GL (Fin r) 𝕜) := fun a b _ => by simp [Matrix.one_apply]
    have d1 : dg (fun _ : Fin r => (1 : 𝕜ˣ)) = 1 := Units.ext (by simp [dg])
    have := hFv 1 1 (fun _ => 1) o u1 ho
    rw [d1, one_mul, one_mul] at this
    rw [this]
    simp [mp, md]
  have hFo : ∀ o : GL (Fin r) 𝕜, IsUnitaryGL o → Fl 1 (wl r * o) = f (wl r * o) := fun o ho => hFK _ ((hk2 𝕜 r).2.1 _ _ TransposeInverseDuality.unitary_longWeylElement ho).2.2
  obtain ⟨B, hB⟩ := (hk2 𝕜 r).1.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨C0, hC0⟩ := htb0 𝕜 μ hμ r ν hν X' (by simp [hX', auxiliaryItem₄]) (pairwise_re_lt_shl_of_small_shift r X hl hX ε hgap σ hσε)
  obtain ⟨he, hinv⟩ := heqv 𝕜 μ hμ n r hr W hWu
  have hAi : ∀ y h : GL (Fin r) 𝕜, Uni y → DualIntegrandWeight μ n W (y * h) = DualIntegrandWeight μ n W h := fun y h hy => by
    have := (hinv y h 1 hy).2
    simp only [mul_one] at this
    unfold DualIntegrandWeight
    rw [this, Units.val_mul, det_mul, LastRowIntegrationFormula.det_uni y hy, one_mul]
  have t1 := hC0 (Fl 1) hF B (fun o ho => by rw [hFK o ho]; exact hB o ho) (DualIntegrandWeight μ n W) (measurable_dualIntegrandWeight μ W hWc) hAi
  refine ⟨(G_meas hr.le W hWc X f hfc σ he).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (step1 hch hflw μ ν hν hr.le W hWc X X' f (Fl 1) hfc σ hF (xr_shift_real_rev r X σ) he hFo).trans_lt (t1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
  have hb : ∀ i : Fin r, (X'.getD (r - 1 - i.val) 0).2.re + i.val - ((r : ℝ) + 1) / 2 < -(n : ℝ) - Kt := fun i => by
    have e1 : X'.getD (r - 1 - i.val) 0 = xr r X' i := rfl
    have e2 : (xr r X i).2.re ≤ S := by
      have := hS (Fin.rev i)
      have e : (Fin.rev i).val = r - 1 - i.val := by rw [Fin.val_rev]; omega
      simp only [e] at this
      exact this
    rw [e1, xr_shift_real_rev r X σ i]
    have h3 := hσ i
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hrn : (r : ℝ) < n := by exact_mod_cast hr
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hrn : (r : ℝ) < n := by exact_mod_cast hr
  have hK0 : (0 : ℝ) ≤ Kt := Nat.cast_nonneg _
  refine tfin μ hμ ν hν W c Nt (fun N => ?_) (by simpa using hNt (fun _ => 1) (fun _ => ⟨one_pos, le_refl _⟩))
    (fun i => (X'.getD (r - 1 - i.val) 0).2.re + i.val - ((r : ℝ) + 1) / 2) (fun i => ?_) (fun i => ?_)
  · obtain ⟨C, M, h⟩ := hc N
    exact ⟨C, M, h W hWd⟩
  · have := hb i
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith [hb i]
  · have := hb i
    linarith

end GeneralLinearForms.Proofs₂.RightTriangularIntegral
