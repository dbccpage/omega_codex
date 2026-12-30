import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.DeterminantNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

def Good (ω : (Ad k)ˣ →* ℂ) (e : G k i → ℂ) : Prop := Continuous e ∧ IsInvariantRationalUnipotentFromRow i e ∧ IsRapidlyDecreasingOnBands e ∧ ∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g

theorem good_shift (hrd : RapidDecayStability) {ω : (Ad k)ˣ →* ℂ} (hω : IsChar ω) (hi : 0 < i) {e : G k i → ℂ} (he : Good ω e) (X : G k i) :
    Good ω fun a => e (a * X) := by
  obtain ⟨hc, hq, hr, hz⟩ := he
  refine ⟨hc.comp (continuous_id.mul continuous_const), fun γ g hγ => ?_, fun r a b => ?_, fun t g => ?_⟩
  · simp only; rw [mul_assoc, hq γ _ hγ]
  · have h4 := ((hrd k i e hr).2.2.2 hi fun z g => by rw [hz, norm_mul, hω.abs, one_mul]).2 r
    obtain ⟨c, hc⟩ := h4
    obtain ⟨C, hC⟩ := hc a b
    refine ⟨C * hh X ^ c, fun g hg => ?_⟩
    obtain ⟨γ, hγ⟩ := hC g hg
    exact ⟨γ, hγ X⟩
  · simp only; rw [mul_assoc, hz]

variable {z : (Ad k)ˣ} {c : ℂ} {w y : ℝ} {ω : (Ad k)ˣ →* ℂ} {Θ : G k (i + l) → ℂ} {r : ℕ}

def BlockPairingIntegrability (w y : ℝ) (ω : (Ad k)ˣ →* ℂ) (Θ : G k (i + l) → ℂ) : Prop := ∀ e : G k i → ℂ, Good ω e → (∀ d, Integrable (dnI y e Θ d) (mb k i w)) ∧
  ∀ (x : G k i) d, dn w y e (fun g => Θ (g * bl x 1)) d = exp ((y + l / 2) * lnd x) * dn w y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d

theorem blockPairingIntegrability_of_moderateGrowth (hdn : ConstantTermPairingProperties) (hC : CentralExponentRelation i l z c w y ω) (hM : HasModerateGrowthOfOrder r Θ) (hP : PP z c Θ) : BlockPairingIntegrability w y ω Θ := by
  obtain ⟨r', H⟩ := hdn k i l r z c w y ω hC
  intro e ⟨h1, h2, h3, h4⟩
  have := H Θ e hM hP h1 h2 h3 h4
  exact ⟨this.1, this.2.2.2⟩

variable {v : Pl k}

theorem left_inv (hb : ConverseTheoremPreliminaries.St_base) (hbl : AllBlockMatrixIdentities) (H : BlockPairingIntegrability w y ω Θ) (hΘ : ∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g)
    {e : G k i → ℂ} (he : Good ω e) (κ : GL (Fin i) (v.adicCompletion k)) (hκ : κ ∈ KO v i) (d : G k l) :
    dn w y (fun a => e (a * finitePlaceEmbedding v κ)) Θ d = dn w y e Θ d := by
  have hc := hb.cmp
  have hk1 : transposeInverse₃ κ⁻¹ ∈ KO v i := GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mem_integralGL₃ hc v _ (inv_mem hκ)
  set x : G k i := finitePlaceEmbedding v (transposeInverse₃ κ⁻¹) with hx
  have h1 : transposeInverse₃ x⁻¹ = finitePlaceEmbedding v κ := by
    rw [hx, ← map_inv, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.tinv_jFin_eq_jFin_tinv, tinv_inv_eq_inv_tinv, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_inverseTranspose₆, inv_inv]
  have h2 : (fun g => Θ (g * bl x 1)) = Θ := by
    funext g
    rw [hx, ← finitePlaceEmbedding_blockDiag_one hbl, hΘ _ (blockDiag_mem_maximalCompact_of_mem hbl hk1 (one_mem _))]
  have h3 : lnd x = 0 := by
    rw [hx]
    refine GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed_eq_zero (hc k i) (hb.ln k) v _ ?_
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact norm_det_of_mem_maximalCompact₂ (hb.bas k) _ hk1
  have := (H e he).2 x d
  rw [h2, h3, h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
  exact this.symm

end GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
