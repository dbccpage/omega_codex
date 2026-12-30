import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.GrowthAndInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n i l : ℕ}

theorem shift (hl : IdeleLogNormProperties k) (hw : ∀ g h : G k i, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h) (hb : BlockMatrixIdentities (Ad k) i l) (y : ℝ) (e : G k i → ℂ)
    (Θ : G k (i + l) → ℂ) (x : G k i) (d : G k l) (a : G k i) : dnI y e (fun g => Θ (g * bl x 1)) d a =
      exp (((y : ℂ) + l / 2) * (lnd x : ℂ)) * dnI y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d (a * x) := by
  unfold dnI
  have e1 : bl a d * bl x 1 = bl (a * x) d := by rw [← hb.mul.2, mul_one]
  have e2 : transposeInverse₃ (a * x) * transposeInverse₃ x⁻¹ = transposeInverse₃ a := by rw [← hw, mul_inv_cancel_right]
  have e3 : exp (-((y : ℂ) + l / 2) * (lnd a : ℂ)) =
      exp (((y : ℂ) + l / 2) * (lnd x : ℂ)) * exp (-((y : ℂ) + l / 2) * ((lnd (a * x) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, logNormDet_mul₅ hl]; congr 1; push_cast; ring
  simp only [e1, e2, e3]; ring

theorem pairing_integrand_scalar_mul (hl : IdeleLogNormProperties k) (hw : ∀ g h : G k i, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h) (hb : BlockMatrixIdentities (Ad k) i l) {z : (Ad k)ˣ} {c : ℂ} {w y : ℝ}
    {ω : (Ad k)ˣ →* ℂ} (hC : CentralExponentRelation i l z c w y ω) {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (hP : PP z c Θ)
    (hω : ∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g) (u : G k i) (d : G k l) (a : G k i) :
    dnI y (fun a => e (a * u)) Θ d (blockScalarDiagonal i z * a) = dnI y (fun a => e (a * u)) Θ d a := by
  unfold dnI
  have e1 : Θ (bl (blockScalarDiagonal i z * a) d) = c * Θ (bl a d) := by
    have : bl (blockScalarDiagonal i z * a) d = blockScalarDiagonal i z * bl a d := by
      rw [hb.diagonalEqBlock z, ← hb.mul.2, one_mul]
    rw [this, hP.2.2]
  have e2 : e (transposeInverse₃ (blockScalarDiagonal i z * a) * u) = ω z⁻¹ * e (transposeInverse₃ a * u) := by
    rw [hw, transposeInv_partialScalar₃, mul_assoc, hω]
  have e3 : exp (-((y : ℂ) + l / 2) * ((lnd (blockScalarDiagonal i z * a) : ℝ) : ℂ)) =
      exp (((y : ℂ) + l / 2) * (w : ℂ)) * exp (-((y : ℂ) + l / 2) * (lnd a : ℂ)) := by
    rw [← Complex.exp_add, logNormDet_mul₅ hl, hC.2.2.1]; congr 1; push_cast; ring
  have e4 : ω z * ω z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e5 := hC.2.2.2.2
  simp only [e1, e2, e3]
  calc c * Θ (bl a d) * (exp (((y : ℂ) + l / 2) * (w : ℂ)) * exp (-((y : ℂ) + l / 2) * (lnd a : ℂ))) * (ω z⁻¹ * e (transposeInverse₃ a * u))
      = (c * exp (((y : ℂ) + l / 2) * (w : ℂ))) * ω z⁻¹ * (Θ (bl a d) * exp (-((y : ℂ) + l / 2) * (lnd a : ℂ)) * e (transposeInverse₃ a * u)) := by ring
    _ = _ := by rw [e5, e4, one_mul]

theorem invq (hl : IdeleLogNormProperties k) (hw : ∀ g h : G k i, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h) (hb : BlockMatrixIdentities (Ad k) i l) {z : (Ad k)ˣ} {c : ℂ} (y : ℝ)
    {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (hP : PP z c Θ) (hq : IsInvariantRationalUnipotentFromRow i e) (u : G k i) (d : G k l) :
    IsInvariantRationalUnipotentFromRow i (dnI y (fun a => e (a * u)) Θ d) := by
  intro γ a _
  unfold dnI
  have e1 := th_rat hb hP γ 1 a d
  rw [map_one, one_mul] at e1
  have e2 : e (transposeInverse₃ (rat γ * a) * u) = e (transposeInverse₃ a * u) := by rw [hw, transposeInv_rational, mul_assoc, hq _ _ (fullRank_subgroup_condition _)]
  simp only [e1, e2, logNormDet_mul₅ hl, logNormDet_rational₃ hl, zero_add]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → AllBlockMatrixIdentities → BandVolumeFinite → RapidDecayStability → ConstantTermPairingProperties := by
  intro hbase hwl hht hht2 hbl hband hrd k _ _ _ i l r z c w y ω hC
  obtain ⟨c0, hc0, -⟩ := hht2 k l
  refine ⟨r + i * c0, fun Θ e hΘ hP he hq hr hω => ?_⟩
  have hl : IdeleLogNormProperties k := hbase.ln k
  have hb : BlockMatrixIdentities (Ad k) i l := hbl _ i l
  have hw : ∀ g h : G k i, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := fun g h => ((hwl (Ad k) i).1 g h).1
  obtain ⟨hB, hT⟩ := hband k i hC.1
  obtain ⟨C, h0, hCb⟩ := bound (hht k i) (hht k l) (hht k (i + l)) hb r w y hΘ hP (hrd k i e hr).1
  refine ⟨integ hl hB w y he hΘ.1 hCb, ⟨cont_dn hl (hht k l) hB w y he hΘ.1 h0 hCb, grow hl (hht k l) hB w y h0 hCb c0 hc0⟩,
    inv_dn hl hb w y hP, fun x d => ?_⟩
  have he' : Continuous fun a => e (a * transposeInverse₃ x⁻¹) := he.comp (continuous_id.mul continuous_const)
  have hm : Measurable (dnI y (fun a => e (a * transposeInverse₃ x⁻¹)) Θ d) :=
    ((continuous_blockPairingIntegrand hl y he' hΘ.1).comp (continuous_const.prodMk continuous_id)).measurable
  have key := (hT z w _ hC.2.1 hC.2.2.1 hm (invq hl hw hb y hP hq _ d) (pairing_integrand_scalar_mul hl hw hb hC hP hω _ d)).1 x
  unfold dn
  simp only [shift hl hw hb y e Θ x d]
  rw [integral_const_mul, key, mul_assoc]

end GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
