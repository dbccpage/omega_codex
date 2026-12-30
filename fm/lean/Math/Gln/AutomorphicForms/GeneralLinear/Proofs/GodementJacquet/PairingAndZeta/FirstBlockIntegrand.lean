import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.FirstBlockBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}
  {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K)

lemma l1 (j₁ : GL (Fin i) K →* G k (i + l)) (A : Mx i K → ℂ) (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) (y : ℝ) (s : ℂ)
    (d : G k l) (a : G k i) :
    dnI y e (LocalGodementJacquetZeta μ j₁ A Θ (s - l / 2)) d a = ∫ x, ex0 (fun u => dnI y e (fun g => Θ (g * j₁ u)) d a) x * A x *
      exp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ i i := by
  unfold dnI LocalGodementJacquetZeta
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  funext x
  unfold ex0
  split_ifs <;> ring

lemma r1 (ι : K →ₙ+* Ad k) (A : Mx i K → ℂ) (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) (y : ℝ) (s : ℂ)
    (d : G k l) (a : G k i) :
    dnI y (LocalGodementJacquetZeta μ (emb ι) (fun x => A fun a b => x b a) e (s + y)) Θ d a = ∫ x, ex0 (fun u => dnI y (fun g => e (g * emb ι u))
      Θ d a) x * (fun x => A fun a b => x b a) x * exp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ i i := by
  unfold dnI LocalGodementJacquetZeta
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold ex0
  split_ifs <;> ring

lemma l3 (w y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ)
    (hcl : ∀ (x : G k i) d, dn w y e (fun g => Θ (g * bl x 1)) d =
      exp ((y + l / 2) * lnd x) * dn w y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d) (x : G k i) (d : G k l) :
    ∫ a, dnI y e (fun g => Θ (g * bl x 1)) d a ∂mb k i w =
      exp ((y + l / 2) * lnd x) * ∫ a, dnI y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d a ∂mb k i w := by
  have h := hcl x d
  unfold dn at h
  rw [← mul_assoc] at h
  exact mul_right_cancel₀ (exp_ne_zero _) h
end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}
  {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K)

lemma l4 (w y : ℝ) (s₁ : ℂ) (ι : K →ₙ+* Ad k) (j₁ : GL (Fin i) K →* G k (i + l)) (hj : ∀ a, j₁ a = bl (emb ι a) 1)
    (A : Mx i K → ℂ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ)
    (hcl : ∀ (x : G k i) d, dn w y e (fun g => Θ (g * bl x 1)) d =
      exp ((y + l / 2) * lnd x) * dn w y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d) (d : G k l) (x : Mx i K) :
    ∫ a, ex0 (fun u => dnI y e (fun g => Θ (g * j₁ u)) d a) x * A x * exp (s₁ * Real.log ‖(of x).det‖) ∂mb k i w =
      ex0 (fun u => A x * exp (s₁ * Real.log ‖(of x).det‖) * (exp ((y + l / 2) * lnd (emb ι u)) *
        ∫ a, dnI y (fun a => e (a * transposeInverse₃ (emb ι u)⁻¹)) Θ d a ∂mb k i w)) x := by
  unfold ex0
  split_ifs with h
  · simp only [hj]
    rw [integral_mul_const, integral_mul_const, l3 w y e Θ hcl]
    ring
  · simp

lemma r4 (w y : ℝ) (s₂ : ℂ) (ι : K →ₙ+* Ad k) (A' : Mx i K → ℂ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (d : G k l)
    (x : Mx i K) :
    ∫ a, ex0 (fun u => dnI y (fun g => e (g * emb ι u)) Θ d a) x * A' x * exp (s₂ * Real.log ‖(of x).det‖) ∂mb k i w =
      ex0 (fun u => A' x * exp (s₂ * Real.log ‖(of x).det‖) * ∫ a, dnI y (fun g => e (g * emb ι u)) Θ d a ∂mb k i w) x := by
  unfold ex0
  split_ifs with h
  · rw [integral_mul_const, integral_mul_const]
    ring
  · simp

lemma t4 (hbl : AllBlockMatrixIdentities) (w y : ℝ) (s : ℂ) (ι : K →ₙ+* Ad k) (hlnd : ∀ u : GL (Fin i) K, lnd (emb ι u) = Real.log ‖u.val.det‖)
    (A A' : Mx i K → ℂ) (hA : ∀ x, A' (trE x) = A x) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (d : G k l) (x : Mx i K) :
    ex0 (fun u => A' (trE x) * exp ((s + y - (i + 1) / 2) * Real.log ‖(of (trE x)).det‖) *
        ∫ a, dnI y (fun g => e (g * emb ι u)) Θ d a ∂mb k i w) (trE x) =
      ex0 (fun u => A x * exp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖) * (exp ((y + l / 2) * lnd (emb ι u)) *
        ∫ a, dnI y (fun a => e (a * transposeInverse₃ (emb ι u)⁻¹)) Θ d a ∂mb k i w)) x := by
  have eT : of (trE x) = (of x)ᵀ := rfl
  have hdet : (of (trE x)).det = (of x).det := by rw [eT, Matrix.det_transpose]
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of (trE x)) := by rw [eT]; exact (Matrix.isUnit_transpose _).2 h
    rw [dif_pos h', dif_pos h]
    beta_reduce
    have hu : h'.unit = transposeInverse₃ h.unit⁻¹ := by
      ext a b
      simp [transposeInverse₃, eT]
    have he : emb ι h'.unit = transposeInverse₃ (emb ι h.unit)⁻¹ := by
      rw [hu, ((hbl K i l).map (Ad k) h.unit⁻¹ 1).2 ι |>.2.1, map_inv]
    rw [he, hlnd, IsUnit.unit_spec, hdet, hA]
    have ex : exp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖) =
        exp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖) * exp ((y + l / 2) * Real.log ‖(of x).det‖) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [ex]
    ring
  · have h' : ¬ IsUnit (of (trE x)) := by rw [eT]; exact fun h'' => h ((Matrix.isUnit_transpose _).1 h'')
    rw [dif_neg h', dif_neg h]
end

end GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
