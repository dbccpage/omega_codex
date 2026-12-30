import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Coboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.DenseSolutions

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_mem_principal_disc {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖x‖ = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ‖x - 1‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one]; exact hx.trans_lt (inv_lt_one_of_one_lt₀ hp1)
  have e : x = 1 + (x - 1) := by ring
  rw [e, padicComplex_norm_add_eq_of_lt h, norm_one]

theorem ne_zero_of_mem_principal_disc {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : x ≠ 0 := by
  intro h; have := norm_eq_one_of_mem_principal_disc hx; rw [h, norm_zero] at this; exact zero_ne_one this

theorem norm_mul_sub_one_le_inv_prime {x y : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖x * y - 1‖ ≤ (p : ℝ)⁻¹ := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
  rw [norm_mul, norm_eq_one_of_mem_principal_disc hy, mul_one]; exact hx

theorem norm_inv_sub_one_le_inv_prime {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖x⁻¹ - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hx0 := ne_zero_of_mem_principal_disc hx
  have e : x⁻¹ - 1 = -(x⁻¹ * (x - 1)) := by field_simp; ring
  rw [e, norm_neg, norm_mul, norm_inv, norm_eq_one_of_mem_principal_disc hx, inv_one, one_mul]; exact hx

theorem norm_div_sub_one_eq_norm_sub {x y : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖x / y - 1‖ = ‖x - y‖ := by
  have hy0 := ne_zero_of_mem_principal_disc hy
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, norm_div, norm_eq_one_of_mem_principal_disc hy, div_one]

theorem padicLogLimit_dist (hp : p ≠ 2) {x y : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogLimit p x - padicLogLimit p y‖ = ‖x - y‖ := by
  have hy0 := ne_zero_of_mem_principal_disc hy
  have hxy : ‖x / y - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_div_sub_one_eq_norm_sub hx hy]
    have e : x - y = (x - 1) + -(y - 1) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  have e : x = y * (x / y) := by field_simp
  have h := padicLogLimit_mul hp y (x / y) hy hxy
  rw [← e] at h
  rw [h, add_sub_cancel_left, norm_padicLogLimit_eq hp _ hxy, norm_div_sub_one_eq_norm_sub hx hy]

theorem padicLogLimit_contOn (hp : p ≠ 2) :
    ContinuousOn (padicLogLimit p) {x : ℂ_[p] | ‖x - 1‖ ≤ (p : ℝ)⁻¹} := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {y} hy hyx => ?_⟩
  rw [dist_eq_norm] at hyx ⊢
  rw [padicLogLimit_dist hp hy hx]; exact hyx

theorem padicLogLimit_one (hp : p ≠ 2) : padicLogLimit p 1 = 0 := by
  have h := norm_padicLogLimit_eq hp (1 : ℂ_[p]) (by rw [sub_self, norm_zero]; positivity)
  rw [sub_self, norm_zero] at h
  exact norm_eq_zero.1 h

theorem padicLogLimit_eq_zero (hp : p ≠ 2) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (h : padicLogLimit p x = 0) : x = 1 := by
  have h1 := norm_padicLogLimit_eq hp x hx
  rw [h, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)

theorem padicLogLimit_map (hp : p ≠ 2) (T : ℂ_[p] → ℂ_[p]) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hTx : ‖T x - 1‖ ≤ (p : ℝ)⁻¹) (hT : ContinuousAt T (padicLogLimit p x))
    (hseq : ∀ k, T (padicLogSeq x k) = padicLogSeq (T x) k) :
    T (padicLogLimit p x) = padicLogLimit p (T x) := by
  have h1 := (hT.tendsto).comp (tendsto_padicLogSeq hp x hx)
  have h2 := tendsto_padicLogSeq hp (T x) hTx
  refine tendsto_nhds_unique ?_ h2
  refine h1.congr fun k => ?_
  exact hseq k

theorem padicLogLimit_smul (hp : p ≠ 2) (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    σ • padicLogLimit p x = padicLogLimit p (σ • x) := by
  refine padicLogLimit_map hp (fun z => σ • z) hx ?_ ((galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)).continuousAt)
    fun k => ?_
  · rw [← inertia_smul_one_padicComplex σ, ← inertia_smul_sub_padicComplex, norm_inertia_smul_padicComplex]; exact hx
  · simp only [padicLogSeq]
    rw [inertia_smul_mul_padicComplex, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv, inertia_smul_pow_padicComplex, inertia_smul_natCast_padicComplex,
      inertia_smul_sub_padicComplex, inertia_smul_pow_padicComplex, inertia_smul_one_padicComplex]

theorem exists_open_stabilizer_norm_div_sub_one_le (b : ℂ_[p]) (hb : b ≠ 0) :
    ∃ (b0 : ℂ_[p]) (St : Subgroup (padicInertiaSubgroup p)), b0 ≠ 0 ∧ IsOpen (St : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ St, σ • b0 = b0) ∧ ‖b / b0 - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt b
    (mul_pos hb0 (inv_pos.2 (by linarith : (0 : ℝ) < p)))
  rw [dist_eq_norm] at ha
  set b0 : ℂ_[p] := (a : ℂ_[p]) with hb0d
  have hlt : ‖b - b0‖ < ‖b‖ := ha.trans_le (mul_le_of_le_one_right hb0.le
    (inv_le_one_of_one_le₀ hp1.le))
  have hnorm : ‖b0‖ = ‖b‖ := by
    have e : b0 = b + -(b - b0) := by ring
    rw [e, padicComplex_norm_add_eq_of_lt (by rwa [norm_neg])]
  have hb00 : b0 ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; exact hb0.ne' hnorm.symm
  refine ⟨b0, (MulAction.stabilizer (padicAbsGaloisGroup p) a).comap (padicInertiaSubgroup p).subtype, hb00,
    (stabilizer_isOpen_of_isIntegral a).preimage continuous_subtype_val, fun σ hσ => ?_, ?_⟩
  · have h1 : (σ : padicAbsGaloisGroup p) a = a := hσ
    show (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a
    rw [padicAbsGalois_smul_coe, h1]
  · have e : b / b0 - 1 = (b - b0) / b0 := by field_simp
    rw [e, norm_div, hnorm, div_le_iff₀ hb0]
    rw [mul_comm]; exact ha.le

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
