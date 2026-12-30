import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.MaximalCompactInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ} {w y : ℝ} {ω : (Ad k)ˣ →* ℂ} {Θ : G k (i + l) → ℂ} {v : Pl k}

theorem val_out (hb : ConverseTheoremPreliminaries.St_base) (hbl : AllBlockMatrixIdentities) (hrd : RapidDecayStability) (hω : IsChar ω) (hi : 0 < i) (H : BlockPairingIntegrability w y ω Θ)
    (hΘ : ∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g) {e : G k i → ℂ} (he : Good ω e)
    (hK : ∀ κ ∈ KO v i, ∀ g, e (g * finitePlaceEmbedding v κ) = e g) (δ κ1 κ2 : GL (Fin i) (v.adicCompletion k)) (h1 : κ1 ∈ KO v i)
    (h2 : κ2 ∈ KO v i) (d : G k l) :
    dn w y (fun a => e (a * finitePlaceEmbedding v (κ1 * δ * κ2))) Θ d = dn w y (fun a => e (a * finitePlaceEmbedding v δ)) Θ d := by
  have : (fun a => e (a * finitePlaceEmbedding v (κ1 * δ * κ2))) = fun a => (fun a' => e (a' * finitePlaceEmbedding v δ)) (a * finitePlaceEmbedding v κ1) := by
    funext a
    simp only [map_mul]
    rw [← mul_assoc, ← mul_assoc, hK _ h2, mul_assoc]
  rw [this]
  exact left_inv hb hbl H hΘ (good_shift hrd hω hi he _) κ1 h1 d

theorem lnd_jFin_double_coset_dia (hb : ConverseTheoremPreliminaries.St_base) {p : ℕ} (hp : p ≤ i) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (κ1 κ2 : GL (Fin i) (v.adicCompletion k)) (h1 : κ1 ∈ KO v i) (h2 : κ2 ∈ KO v i) :
    lnd (finitePlaceEmbedding v (κ1 * blockScalarDiagonal p ϖ * κ2) : G k i) = -(p : ℝ) * Real.log (q v) := by
  rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed (hb.cmp k i) (hb.ln k), map_mul, map_mul, Units.val_mul, Units.val_mul, norm_mul, norm_mul,
    norm_det_of_mem_maximalCompact₂ (hb.bas k) _ h1, norm_det_of_mem_maximalCompact₂ (hb.bas k) _ h2, norm_det_dia_eq_inv_pow (hb.bas k) hp ϖ hϖ, one_mul, mul_one,
    Real.log_pow, Real.log_inv]
  ring

theorem term (hb : ConverseTheoremPreliminaries.St_base) (hbl : AllBlockMatrixIdentities) (hrd : RapidDecayStability) (hω : IsChar ω) (hi : 0 < i) (H : BlockPairingIntegrability w y ω Θ)
    (hΘ : ∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g) {e : G k i → ℂ} (he : Good ω e)
    (hK : ∀ κ ∈ KO v i, ∀ g, e (g * finitePlaceEmbedding v κ) = e g) {p : ℕ} (hp : p ≤ i) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (h : GL (Fin i) (v.adicCompletion k) ⧸ KO v i) (hh : h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p ϖ : GL (Fin i) _) : _ ⧸ KO v i))
    (d : G k l) :
    dn w y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) d =
      exp ((y + l / 2) * (-(p : ℝ) * Real.log (q v))) * dn w y (fun a => e (a * finitePlaceEmbedding v (blockScalarDiagonal p ϖ))) Θ d ∧
    dn w y (fun a => e (a * finitePlaceEmbedding v h.out)) Θ d = dn w y (fun a => e (a * finitePlaceEmbedding v (blockScalarDiagonal p ϖ))) Θ d := by
  obtain ⟨κ1, h1, κ2, h2, hout⟩ := out_dec _ h hh
  have hc := hb.cmp
  refine ⟨?_, by rw [hout]; exact val_out hb hbl hrd hω hi H hΘ he hK _ κ1 κ2 h1 h2 d⟩
  have ht : transposeInverse₃ (finitePlaceEmbedding v (κ1 * blockScalarDiagonal p ϖ * κ2) : G k i)⁻¹ = finitePlaceEmbedding v (transposeInverse₃ κ2⁻¹ * blockScalarDiagonal p ϖ * transposeInverse₃ κ1⁻¹) := by
    rw [← map_inv, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.tinv_jFin_eq_jFin_tinv, _root_.mul_inv_rev, _root_.mul_inv_rev, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mul₇,
      GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mul₇, tinv_inv_dia_eq_dia, mul_assoc]
  rw [(H e he).2, hout, lnd_jFin_double_coset_dia hb hp ϖ hϖ κ1 κ2 h1 h2, ht]
  congr 1
  · push_cast; ring_nf
  exact val_out hb hbl hrd hω hi H hΘ he hK _ _ _ (GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mem_integralGL₃ hc v _ (inv_mem h2))
    (GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mem_integralGL₃ hc v _ (inv_mem h1)) d

end GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
