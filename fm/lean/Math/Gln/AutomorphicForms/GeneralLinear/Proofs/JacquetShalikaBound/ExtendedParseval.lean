import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicParsevalIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence (AdelicCharacterRules ps_of psi_zero towerCondition_mono mirabolic_zs qs_upperLeft_inclusion cont_col rat_col lastRow_rational_eq)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem continuous_lastRow₆ : Continuous (lastRow₄ : G k n → Fin n → Ad k) := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact (continuous_apply a).comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad k)))
  · exact continuous_const

theorem lowerRowsStabilizer_rational (hm : MatApi k n) {p : ℕ} {γ : GL (Fin n) k} (h : IsUnipotentFromRow p γ) : IsUnipotentFromRow p (rat γ : G k n) :=
  ((hm.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 p h

theorem lastRow_mul_of_mirabolic {R : Type} [CommRing R] (hm : MatApi R n) (hn : 0 < n) (γ g : GL (Fin n) R) (h : IsUnipotentFromRow (n - 1) γ) :
    lastRow₄ (γ * g) = lastRow₄ g := by
  rw [hm.lrow, ((hm.z0 γ).2.2.2.2.2.1 hn).1 h, ← hm.lrow, one_mul]

theorem logNormDet_eq_zero_of_unipotent (ho : OmApi k n) (hm : MatApi (Ad k) n) (y : G k n) (hy : Uni y) : lnd y = 0 := by
  have h1 : lnd (1 : G k n) = 0 := by
    have := ho.lnd.2.1 1 1
    rw [mul_one] at this; linarith
  have : lnd y = lnd (1 : G k n) := by unfold lnd; rw [(hm.z0 y).2.2.2.2.2.2 hy, map_one]
  rw [this, h1]

def ff (a : G k n → ℂ) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞) (g : G k n) : ℝ≥0∞ := ‖a g‖ₑ ^ 2 * (w (lastRow₄ g) * ρ (lnd g))

theorem ff_mul_eq_enorm_sq_mul (ho : OmApi k n) (hm : MatApi (Ad k) n) (hn : 0 < n) (a : G k n → ℂ) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞)
    (y g : G k n) (hy : IsUnipotentFromRow (n - 1) y) (hl : lnd y = 0) : ff a w ρ (y * g) = ‖a (y * g)‖ₑ ^ 2 * (w (lastRow₄ g) * ρ (lnd g)) := by
  unfold ff
  rw [lastRow_mul_of_mirabolic hm hn y g hy, ho.lnd.2.1, hl, zero_add]

theorem measurable_parsevalIntegrand [AdeleTopologyProperties k] (ho : OmApi k n) (a : G k n → ℂ) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞) (ha : Continuous a)
    (hw : Measurable w) (hρ : Measurable ρ) : Measurable (ff a w ρ) :=
  (ha.enorm.measurable.pow_const 2).mul ((hw.comp continuous_lastRow₆.measurable).mul (hρ.comp ho.lnd.1.measurable))

theorem InvQ_ff_of_InvQ (ho : OmApi k n) (hm : MatApi (Ad k) n) (hk : MatApi k n) (a : G k n → ℂ) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞)
    {p : ℕ} (hp : p < n) (ha : IsInvariantRationalUnipotentFromRow p a) : IsInvariantRationalUnipotentFromRow p (ff a w ρ) := by
  intro γ g hγ
  rw [ff_mul_eq_enorm_sq_mul ho hm (by omega) a w ρ _ g (lowerRowsStabilizer_rational hk (towerCondition_mono (by omega) hγ)) (ho.lnd.2.2 γ), ha γ g hγ]
  rfl

theorem InvZ_ff_of_enorm_invariant (ho : OmApi k n) (hm : MatApi (Ad k) n) (hn : 0 < n) (a : G k n → ℂ) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞)
    {l : ℕ} (ha : ∀ y g, IsUnipotentTrivialColumns₂ l y → ‖a (y * g)‖ₑ = ‖a g‖ₑ) : IsInvariantUnipotentTrivialColumns l (ff a w ρ) := by
  intro y g hy
  rw [ff_mul_eq_enorm_sq_mul ho hm hn a w ρ _ g (mirabolic_zs hm hy) (logNormDet_eq_zero_of_unipotent ho hm y hy.1), ha y g hy]
  rfl

theorem extended_parseval [AdeleTopologyProperties k] (hP : AdelicParsevalIdentity) (hav : St_avg) {p : ℕ} (F : (Fin p → Ad k) → ℂ) (hF : Continuous F) (hp : Per F) (h0 : cf F 0 = 0) :
    ∑' ξ : NonzeroVector k p, ‖cf F ξ.1‖ₑ ^ 2 = ∫⁻ x in Set.univ.pi fun _ => D0 k, ‖F x‖ₑ ^ 2 ∂muP k (Fin p) := by
  have hs := hP k (Fin p) F hF hp
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hi : Integrable (fun x => ‖F x‖ ^ 2) ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) := by
    have := ((hav k (Fin p)).int (fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ)) (continuous_ofReal.comp (hF.norm.pow 2))).re
    simpa only [RCLike.re_to_complex, Complex.ofReal_re, IntegrableOn] using this
  have h1 : ∑' ξ : NonzeroVector k p, ‖cf F ξ.1‖ₑ ^ 2 = ∑' ξ : Fin p → k, ‖cf F ξ‖ₑ ^ 2 := by
    refine (tsum_subtype {ξ : Fin p → k | ξ ≠ 0} fun ξ => ‖cf F ξ‖ₑ ^ 2).trans (tsum_congr fun ξ => ?_)
    by_cases hξ : ξ = 0
    · subst hξ; simp [h0]
    · simp [hξ]
  rw [h1]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]

end GeneralLinearForms.Proofs₂.MirabolicParsevalIdentity
