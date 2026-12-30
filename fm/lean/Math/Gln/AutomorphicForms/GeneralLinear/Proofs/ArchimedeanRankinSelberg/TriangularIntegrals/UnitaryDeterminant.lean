import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.PolynomialIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem expo (r : ℕ) (n : ℝ) (u x σ : Fin r → ℝ) (hu : ∀ i, 0 < u i) :
    (∏ a, (u a ^ x a * u a ^ (-(n - 1) / 2 - 1))) * ∏ a, u a ^ σ a =
    (∏ a : Fin r, (u a ^ (x a + σ a) * u a ^ ((a.val : ℝ) - ((r : ℝ) - 1) / 2))) * (∏ a, u a) ^ (-(n - r) / 2) * ∏ a : Fin r, u a ^ (-(a.val : ℝ) - 1) := by
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (hu i).le), ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [← Real.rpow_add (hu a), ← Real.rpow_add (hu a), ← Real.rpow_add (hu a), ← Real.rpow_add (hu a), ← Real.rpow_add (hu a)]
  congr 1; ring

theorem gap (r : ℕ) (x : Fin r → ℝ) (h : ∀ i j, i < j → x j < x i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i < j → ε ≤ x i - x j := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun p : Fin r × Fin r => (x p.1 - x p.2)⁻¹)
  refine ⟨(max M 1)⁻¹, by positivity, fun i j hij => ?_⟩
  have hg : 0 < x i - x j := by linarith [h i j hij]
  exact inv_le_of_inv_le₀ hg ((hM (i, j)).trans (le_max_left _ _))

theorem getD_re_lt_of_pairwise (r : ℕ) (X : List CharacterEntry) (hl : X.length = r) (hX : X.Pairwise (fun x y => y.2.re < x.2.re)) (i j : Fin r) (hij : i < j) :
    (X.getD j.val 0).2.re < (X.getD i.val 0).2.re := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.pairwise_iff_getElem.1 hX _ _ _ _ hij

theorem shift_getD (r : ℕ) (X : List CharacterEntry) (z : Fin r → ℂ) (i : Fin r) : (auxiliaryItem₄ X z).getD i.val 0 = ((X.getD i.val 0).1, (X.getD i.val 0).2 + z i) := by
  unfold auxiliaryItem₄
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem pairwise_re_lt_shl_of_small_shift (r : ℕ) (X : List CharacterEntry) (hl : X.length = r) (hX : X.Pairwise (fun x y => y.2.re < x.2.re)) (ε : ℝ)
    (hε : ∀ i j : Fin r, i < j → ε ≤ (X.getD i.val 0).2.re - (X.getD j.val 0).2.re) (σ : Fin r → ℝ) (hσ : ∀ a b, |σ a - σ b| < ε) :
    (auxiliaryItem₄ X ((1 : ℂ) • fun i : Fin r => (σ (Fin.rev i) : ℂ))).Pairwise (fun x y => y.2.re < x.2.re) := by
  unfold auxiliaryItem₄
  rw [List.pairwise_ofFn]
  intro i j hij
  have h1 := hε i j hij
  have h2 := (abs_lt.1 (hσ (Fin.rev j) (Fin.rev i))).2
  simp only [List.getD_eq_getElem?_getD] at h1
  simp
  linarith

theorem xr_shift_real_rev (r : ℕ) (X : List CharacterEntry) (σ : Fin r → ℝ) (a : Fin r) :
    xr r (auxiliaryItem₄ X ((1 : ℂ) • fun i : Fin r => (σ (Fin.rev i) : ℂ))) a = ((xr r X a).1, (xr r X a).2 + σ a) := by
  unfold xr
  have := shift_getD r X ((1 : ℂ) • fun i : Fin r => (σ (Fin.rev i) : ℂ)) (Fin.rev a)
  have e : (Fin.rev a).val = r - 1 - a.val := by rw [Fin.val_rev]; omega
  rw [e] at this
  rw [this]
  simp

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_finset_prod {ι : Type} (s : Finset ι) (g : ι → 𝕜) : md (∏ i ∈ s, g i) = ∏ i ∈ s, md (g i) := by
  unfold md; rw [norm_prod, prod_pow]

theorem md_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := pow_pos (norm_pos_iff.2 h) _

theorem modulus_zero_eq : md (0 : 𝕜) = 0 := by
  have : dd 𝕜 ≠ 0 := by
    have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
    exact (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne'
  simp [md, this]

theorem modulus_det_eq_one_of_unitary {r : ℕ} (o : GL (Fin r) 𝕜) (h : IsUnitaryGL o) : md o.val.det = 1 := by
  unfold md; rw [LeftMajorant.norm_det_eq_one_of_unitary o h, one_pow]

end GeneralLinearForms.Proofs₂.RightTriangularIntegral
