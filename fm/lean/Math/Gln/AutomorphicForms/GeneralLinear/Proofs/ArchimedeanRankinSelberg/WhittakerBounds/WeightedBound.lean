import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WhittakerBounds.UnipotentEquivariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightedWhittakerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {n : ℕ} {μ : Measure ℝ}

def Q (μ : Measure ℝ) (n : ℕ) (L : List CharacterEntry) (e : ℕ → ℝ) (G : (Fin n → ℝˣ) → ℝ) : Prop :=
  ∃ (K : ℕ) (C : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, ∀ B, PBk K f B → ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ),
  Uni y → IsUnitaryGL o → ‖Wf μ 1 L f (y * dg t * o)‖ * G t ≤ C * B * ∏ i : Fin n, md (t i).val ^ (e i.val + ((n : ℝ) - 1) / 2 - i.val)

theorem step (hl : IsLam (n := n) μ (1 : ℝ) (lam μ 1)) (lst : JacquetFunctionals.ExponentListShiftRules) (k1b : JacquetFunctionals.LieDerivativeRules) (k1d : JacquetFunctionals.InducedSpaceStability) (k3 : JacquetFunctionals.SmoothNormPolynomialGrowth) (htyp : JacquetFunctionals.WhittakerTypeLieAction)
    (L : List CharacterEntry) (e : ℕ → ℝ) (G : (Fin n → ℝˣ) → ℝ) (hQ : Q μ n L e G) (i : Fin n) (h : i.val + 1 < n) :
    Q μ n L e (fun t => G t * (1 + ‖(rt t i).val‖)) := by
  obtain ⟨K, C, hQ⟩ := hQ
  obtain ⟨A, r, hA⟩ := k3 ℝ n L 0 (K + 1)
  refine ⟨K + 1, C + ‖kp‖⁻¹ * (C * A), fun f hf B hB y t o hy ho => ?_⟩
  set P := ∏ i : Fin n, md (t i).val ^ (e i.val + ((n : ℝ) - 1) / 2 - i.val) with hP
  have hB0 : PBk K f B := fun w hw => hB w (by omega)
  have b1 := hQ f hf B hB0 y t o hy ho
  let F : GL (Fin n) ℝ → ℂ := fun x => f (x * o)
  have hF : F ∈ NormalisedPrincipalSeries L := (k1d ℝ n L f f hf hf).2.2.2.2 _
  have hFB : PBk (K + 1) F (A * 1 ^ r * B) := (hA L (fun i _ => ⟨rfl, by simp⟩) f hf).2 B o 1 le_rfl (bn_one_of_uk ho) hB
  let F' : GL (Fin n) ℝ → ℂ := li (single i ⟨i.val + 1, h⟩ 1) F
  have hF' : F' ∈ NormalisedPrincipalSeries L := (k1d ℝ n L F F hF hF).2.1 _
  have hFB' : PBk K F' (A * B) := by
    intro w hw x hx
    have := hFB (w ++ [(i, ⟨i.val + 1, h⟩, false)]) (by simp; omega) x hx
    simpa [wordDerivative, fld, List.foldr_append] using this
  have b2 := hQ F' hF' _ hFB' y t 1 hy unitary_one_gl_real
  rw [mul_one, wf_y hl k1d L F' hF' y _ hy, key hl lst k1b k1d htyp L F hF t i h, norm_mul, norm_mul, Complex.norm_real, ← wf_y hl k1d L F hF y _ hy] at b2
  have e1 : Wf μ 1 L F (y * dg t) = Wf μ 1 L f (y * dg t * o) := by simp only [Wf, F, mul_assoc]
  rw [e1] at b2
  have kp0 := norm_kp_pos
  have b3 : ‖(rt t i).val‖ * ‖Wf μ 1 L f (y * dg t * o)‖ * G t ≤ ‖kp‖⁻¹ * (C * (A * B) * P) := by
    rw [le_inv_mul_iff₀ kp0]
    calc _ = ‖kp‖ * ‖(rt t i).val‖ * ‖Wf μ 1 L f (y * dg t * o)‖ * G t := by ring
      _ ≤ _ := b2
  calc _ = ‖Wf μ 1 L f (y * dg t * o)‖ * G t + ‖(rt t i).val‖ * ‖Wf μ 1 L f (y * dg t * o)‖ * G t := by ring
    _ ≤ C * B * P + ‖kp‖⁻¹ * (C * (A * B) * P) := add_le_add b1 b3
    _ = _ := by ring

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.SmoothNormPolynomialGrowth → JacquetFunctionals.WhittakerTypeLieAction → TorusBoundOfWithoutRootDecay := by
  intro hlam lst k1b k1d k3 htyp μ hμ n L e h0 N
  have hl := hlam ℝ μ n 1 hμ one_ne_zero
  have pw : ∀ (G : (Fin n → ℝˣ) → ℝ) (i : Fin n), i.val + 1 < n → Q μ n L e G → ∀ M : ℕ, Q μ n L e (fun t => G t * (1 + ‖(rt t i).val‖) ^ M) := by
    intro G i h hG M
    induction M with
    | zero => simpa using hG
    | succ M ih =>
      have := step hl lst k1b k1d k3 htyp L e _ ih i h
      have e' : (fun t => G t * (1 + ‖(rt t i).val‖) ^ (M + 1)) = fun t => G t * (1 + ‖(rt t i).val‖) ^ M * (1 + ‖(rt t i).val‖) := by
        funext t; ring
      rw [e']; exact this
  have all : ∀ S : Finset (Fin n), Q μ n L e (fun t => ∏ i ∈ S, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨K, C, h⟩ := h0
      exact ⟨K, C, fun f hf B hB y t o hy ho => by simpa using h f hf B hB y t o hy ho⟩
    | insert i S hi ih =>
      by_cases h : i.val + 1 < n
      · have := pw _ i h ih N
        have e' : (fun t : Fin n → ℝˣ => ∏ j ∈ insert i S, (if j.val + 1 < n then (1 + ‖(rt t j).val‖) ^ N else 1)) =
            fun t => (∏ j ∈ S, (if j.val + 1 < n then (1 + ‖(rt t j).val‖) ^ N else 1)) * (1 + ‖(rt t i).val‖) ^ N := by
          funext t; rw [Finset.prod_insert hi, if_pos h, mul_comm]
        rw [e']; exact this
      · have e' : (fun t : Fin n → ℝˣ => ∏ j ∈ insert i S, (if j.val + 1 < n then (1 + ‖(rt t j).val‖) ^ N else 1)) =
            fun t => (∏ j ∈ S, (if j.val + 1 < n then (1 + ‖(rt t j).val‖) ^ N else 1)) := by
          funext t; rw [Finset.prod_insert hi, if_neg h, one_mul]
        rw [e']; exact ih
  exact all Finset.univ

end GeneralLinearForms.Proofs₂.WeightedWhittakerBound
