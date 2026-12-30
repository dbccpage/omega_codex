import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LastRowCell

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (cont_uni)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem inner (hm : St_mat) (hq : 2 ≤ q v) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k))
    (hl : ∀ (ι : Type) [Fintype ι] (g : Matrix ι ι (v.adicCompletion k)), g.det ≠ 0 →
      (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ)
    {c : k} {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    {ε : ℝ} (hε : 0 < ε) {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hV : Van 1 ε F) (hF : Continuous F)
    {r : ℤ} {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {J' : Subgroup (GL (Fin i) (v.adicCompletion k))} (hJ : IsNr v r J) (hJ' : IsNr v r J')
    (norms_le_uniformBound : ∀ p : Blk (i + 1) 1, 1 / ε ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)))
    (A : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) {y' : GL (Fin i) (v.adicCompletion k)} (hy : y' ∈ J') :
    ∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then
      F (bl A d * wb i 1 * (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1))) * conj (psN v c (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1))) else 0) ∂(Measure.pi fun _ => μ)
      = FirstRowCharacterIntegral c μ F d (A * y') * conj (psN v c y') := by
  have hU : Uni y' := ((hJ' y').1 hy).1
  have pt : ∀ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then
      F (bl A d * wb i 1 * (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1))) * conj (psN v c (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1))) else 0)
      = (fun z => F (bl (A * y') d * wb i 1 * uni z) * conj (psN v c (uni z))) (sh y' x) * conj (psN v c y') := by
    intro x
    have e1 : uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1) = io y' * uni (sh y' x) := unipotent_mul_lowerEmbedding x y'
    have e2 : bl A d * wb i 1 * (io y' * uni (sh y' x)) = bl (A * y') d * wb i 1 * uni (sh y' x) := by rw [← mul_assoc, bl_mul_wb_mul_io]
    beta_reduce
    rw [e1, e2, unipotentCharacter_mul₂ hm hχ (uni_io_of_uni hU) (uni_uni _), unipotentCharacter_lowerEmbedding, map_mul]
    split_ifs with hc
    · ring
    · have : F (bl (A * y') d * wb i 1 * uni (sh y' x)) = 0 := by
        by_contra hne
        apply hc
        rw [← uni_mem hq hJ]
        have h1 : uni (sh y' x) ∈ J := (uni_mem hq hJ _).2 fun p => (van_bd hε hV 0 (A * y') d _ (by rwa [unipotentBlock_zero, one_mul]) p).trans (norms_le_uniformBound p)
        have h2 : uni x = io y' * uni (sh y' x) * (io y')⁻¹ := by rw [← unipotent_mul_lowerEmbedding]; group
        rw [h2]
        exact J.mul_mem (J.mul_mem (lowerEmbedding_mem_boundedUnipotent hq hJ hJ' hy) h1) (J.inv_mem (lowerEmbedding_mem_boundedUnipotent hq hJ hJ' hy))
      rw [this]; ring
  simp only [pt]
  rw [integral_mul_const]
  congr 1
  exact shear hm μ hl hU (Ξ := fun z => F (bl (A * y') d * wb i 1 * uni z) * conj (psN v c (uni z)))
    ((hF.comp (continuous_const.mul cont_uni)).mul (Complex.continuous_conj.comp ((continuous_unipotentCharacter₂ hχ).comp cont_uni)))

theorem outer (hm : St_mat) (hq : 2 ≤ q v) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k))
    (hl : ∀ (ι : Type) [Fintype ι] (g : Matrix ι ι (v.adicCompletion k)), g.det ≠ 0 →
      (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ)
    {c : k} {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    {ε : ℝ} (hε : 0 < ε) {F : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} (hV : Van 1 ε F) (hF : Continuous F)
    {r : ℤ} {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {J' : Subgroup (GL (Fin i) (v.adicCompletion k))} (hJ : IsNr v r J) (hJ' : IsNr v r J')
    (norms_le_uniformBound : ∀ p : Blk (i + 1) 1, 1 / ε ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)))
    (A : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) {ν : Measure (GL (Fin (i + 1)) (v.adicCompletion k))} {ν' : Measure (GL (Fin i) (v.adicCompletion k))} (hν' : IsHaarProbabilityOn J' ν')
    (V : ℝ) (hPf : ∀ θ : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ, Continuous θ →
      ∫ y, θ y ∂ν = V⁻¹ * ∫ y', (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then θ (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1)) else 0) ∂Measure.pi fun _ => μ) ∂ν') :
    eN v c ν F (bl A d * wb i 1) = V⁻¹ * eN v c ν' (FirstRowCharacterIntegral c μ F d) A := by
  have c1 : Continuous fun y => F (bl A d * wb i 1 * y) := hF.comp (continuous_const_mul _)
  have c2 : Continuous fun y : GL (Fin (i + 1)) (v.adicCompletion k) => conj (psN v c y) := Complex.continuous_conj.comp (continuous_unipotentCharacter₂ hχ)
  have hθ := hPf (fun y => F (bl A d * wb i 1 * y) * conj (psN v c y)) (c1.mul c2)
  unfold eN
  rw [hθ]
  congr 1
  exact integral_congr_ae (hν'.ae.mono fun y' hy' => inner hm hq μ hl hχ hε hV hF hJ hJ' norms_le_uniformBound A d hy')

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
