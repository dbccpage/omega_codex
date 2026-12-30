import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LeftIntegrand

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftSquareIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → BlockMatrixCyclicConjugation → St_inv → St_tor → NearCentreMajorantLeft := by
  intro _ hiw hx hinv _ μ hSD r ν hν W W' e ε A _ _ hTB hε he hUn a b hb
  have hμ := hSD.1
  have := hν.1
  set F : GL (Fin r) ℝ → ℂ := fun x => ((‖W' x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ (wl r * transposeInverse₃ x)‖) ^ A : ℝ) : ℂ) * mp (wl r * transposeInverse₃ x).val.det (1 - ε) with hFd
  have hF : INi μ ν F := by
    refine ((hinv μ hSD r ν hν F).1).1 ?_
    have : (fun x => F (wl r * transposeInverse₃ x)) = fun x => ((‖W' (wl r * transposeInverse₃ x)‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) : ℂ) * mp x.val.det (1 - ε) := by
      funext x; simp only [hFd, longWeyl_transposeInverse_involutive]
    rw [this]; exact hUn
  set qb : ℝ := 2 * b - ε / 2 - 2 with hqbd
  have hqb : qb < -1 := by rw [hqbd]; linarith
  set M : ℕ := ⌈|2 * a - 2 * ε - 2|⌉₊ with hM
  have hMle : -(2 * a - 2 * ε - 2) ≤ M := (neg_le_abs _).trans (Nat.le_ceil _)
  obtain ⟨C, hC⟩ := hTB (A + r * M)
  set Kc : ℝ := C ^ 2 * 2 ^ A * (2 ^ (-qb)) ^ r with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨fun p => (‖inI F p.1 p.2‖ + Kc * ∏ i, (1 + ‖p.2 i‖) ^ qb) / 2, ?_, ?_⟩
  · exact ((Integrable.norm hF).add (((int1 μ r qb hqb).const_mul Kc).comp_snd ν)).div_const 2
  · intro s ha hb' p hp
    by_cases h : ∀ i, p.2 i ≠ 0
    swap
    · have : inI (archDualZetaIntegrand μ W W' s) p.1 p.2 = 0 := by unfold inI; rw [dif_neg h]
      rw [this, norm_zero]
      positivity
    set T : Fin r → ℝˣ := fun i => Units.mk0 _ (h i) with hT
    have hp2 : p.2 = fun i => (T i).val := rfl
    have hu : ∀ i, 0 < ‖(T i).val‖ := fun i => norm_pos_iff.2 (T i).ne_zero
    have hρ : ∀ i (h : i.val + 1 < r), ‖(rt T i).val‖ = ‖(T i).val‖ / ‖(T ⟨i.val + 1, h⟩).val‖ := fun i h => by
      simp [rt, h, div_eq_mul_inv]
    set ρ : ℝ := ∏ i : Fin r, (1 + if i.val = 0 then ‖(T i).val‖⁻¹ else 0) * (1 + if i.val + 1 < r then ‖(rt T i).val‖ else 0) with hρd
    have hρ1 : 1 ≤ ρ := LeftMajorant.one_le_prod_one_add_ite r _ (fun i => ‖(rt T i).val‖) (fun i => (hu i).le) (fun i => norm_nonneg _)
    have hρj : ∀ j, ‖(T j).val‖⁻¹ ≤ ρ := LeftMajorant.chain r _ (fun i => ‖(rt T i).val‖) hu hρ
    have hl := lastRow_le hiw T p.1 hp ρ (by linarith) hρj
    obtain ⟨κ, hκ, hg⟩ := gW hx 0 hiw T p.1 hp
    have u1 : Uni (1 : GL (Fin (r + 1)) ℝ) := fun a b _ => by simp [Matrix.one_apply]
    have w1 := hC 1 (Fin.cons 1 T) κ u1 hκ
    rw [← hg, prodL, prod_modulus_cons_rpow] at w1
    set l : ℝ := 1 + ‖ArchimedeanWhittaker.lastRow₃ (wl r * transposeInverse₃ (dg T * p.1))‖ with hld
    have hl0 : 0 < l := by rw [hld]; positivity
    have hYb := sq_mul_prod_rpow_le_prod_one_add_rpow r A M (fun i => ‖(T i).val‖) (fun i => e (i.val + 1) + (r : ℝ) / 2 - i.val - 1) (fun i => 2 * s.re - ε + 2 * i.val - r) ρ _ l C qb hu hρ1 hρj
      (norm_nonneg _) hl0.le (by rw [hld]; linarith) w1
      (fun i => by
        have := (abs_lt.1 (he (i.val + 1))).1
        linarith)
      (fun i => by
        have := (abs_lt.1 (he (i.val + 1))).2
        rw [hqbd]
        linarith) (by linarith)
    have hz := norm_left_integrand_eq μ W W' s p.1 hp T
    have hxf := xform W' ε A p.1 hp T
    rw [← hp2] at hz hxf
    have hsq := sq_mul_prod_rpow_eq_mul r (fun i => ‖(T i).val‖) (fun i => s.re - 1 / 2 + 2 * i.val - r) (fun i => -(1 - ε) + 2 * i.val - r) (fun i => 2 * s.re - ε + 2 * i.val - r) hu
      (fun i => by ring) ‖W (sg (r + 1) ^ r * hY (dg T * p.1) 0)‖ ‖W' (dg T * p.1)‖ (l ^ A) (by positivity)
    rw [← hz, ← hxf] at hsq
    have h3 := le_mean_of_sq_eq_mul _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity) hsq
    refine h3.trans ?_
    have : ∏ i, (1 + ‖p.2 i‖) ^ qb = ∏ i, (1 + ‖(T i).val‖) ^ qb := rfl
    show _ ≤ (‖inI F p.1 p.2‖ + Kc * ∏ i, (1 + ‖p.2 i‖) ^ qb) / 2
    rw [this, hFd, hKc]
    linarith

end GeneralLinearForms.Proofs₂.LeftSquareIntegral
