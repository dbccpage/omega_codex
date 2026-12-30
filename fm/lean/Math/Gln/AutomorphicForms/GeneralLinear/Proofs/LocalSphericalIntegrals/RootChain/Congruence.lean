import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRootChain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {n : ℕ} {d : Bool}

theorem cN_congr_of_wall_lt_iff {τ τ' : ℤ} (h : ∀ β : RadicalRoot d n, wall β < τ ↔ wall β < τ') : (cN d τ : Fin n → ℕ) = cN d τ' := by
  funext i; unfold cN; congr 1; ext β; simp [h β]

theorem rootChainConstant_succ {τ : ℤ} (α : RadicalRoot d n) (hα : τ ≤ wall α) (h : ∀ β : RadicalRoot d n, τ ≤ wall β → wall β ≤ wall α → β = α)
    (i : Fin n) : cN d (wall α + 1) i = cN d τ i + if i = α.1.1 ∨ i = α.1.2 then 1 else 0 := by
  unfold cN
  rw [Finset.card_filter, Finset.card_filter]
  have key : ∀ β : RadicalRoot d n, (if wall β < wall α + 1 ∧ (i = β.1.1 ∨ i = β.1.2) then 1 else 0 : ℕ) =
      (if wall β < τ ∧ (i = β.1.1 ∨ i = β.1.2) then 1 else 0) + if β = α ∧ (i = β.1.1 ∨ i = β.1.2) then 1 else 0 := by
    intro β
    rcases eq_or_ne β α with rfl | hβ
    · have h1 : ¬ wall β < τ := not_lt.2 hα
      have h2 : wall β < wall β + 1 := by omega
      by_cases hi : i = β.1.1 ∨ i = β.1.2 <;> simp [hi, h1, h2]
    · by_cases hw : wall β < τ
      · have : wall β < wall α + 1 := by omega
        simp [hw, this, hβ]
      · have : ¬ wall β < wall α + 1 := fun e => hβ (h β (by omega) (by omega))
        simp [hw, this, hβ]
  rw [Finset.sum_congr rfl fun β _ => key β, Finset.sum_add_distrib]
  congr 1
  simp [ite_and, Finset.sum_ite_eq']

theorem sq_ne {q : ℝ} (hq : 0 < q) : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'

theorem sq_two {q : ℝ} (hq : 0 < q) : ((√q : ℝ) : ℂ) ^ (2 : ℤ) = q := by
  rw [zpow_two, ← ofReal_mul, Real.mul_self_sqrt hq.le]

theorem chainCharacter_succ {q : ℝ} (hq : 0 < q) (ε : ℂ) (b : Fin n → ℂ) {τ τ' : ℤ} (i : Fin n) (P : Prop) [Decidable P]
    (hc : cN d τ' i = cN d τ i + if P then 1 else 0) :
    cχ d q ε b τ' i = cχ d q ε b τ i * if P then (q : ℂ) else 1 := by
  unfold cχ
  by_cases hP : P
  · simp only [hP, if_true] at hc ⊢
    rw [hc, show 2 * ((cN d τ i + 1 : ℕ) : ℤ) + 2 * (i.val : ℤ) + 2 - 2 * n - d.toNat =
        (2 * (cN d τ i : ℤ) + 2 * i.val + 2 - 2 * n - d.toNat) + 2 by push_cast; ring, zpow_add₀ (sq_ne hq), sq_two hq]
    ring
  · simp only [hP, if_false, add_zero] at hc ⊢
    rw [hc, mul_one]

theorem chainCharacter_mul_pair {q : ℝ} (hq : 0 < q) (ε : ℂ) (b : Fin n → ℂ) (τ : ℤ) (α : RadicalRoot d n)
    (hw : (cN d τ α.1.1 : ℤ) + cN d τ α.1.2 + 1 + α.1.1.val + α.1.2.val = 2 * n - 2 + d.toNat) :
    (q : ℂ) * cχ d q ε b τ α.1.1 * cχ d q ε b τ α.1.2 = ε ^ 2 * (b α.1.1 * b α.1.2) := by
  unfold cχ
  have e : (2 * (cN d τ α.1.1 : ℤ) + 2 * α.1.1.val + 2 - 2 * n - d.toNat) +
      (2 * (cN d τ α.1.2 : ℤ) + 2 * α.1.2.val + 2 - 2 * n - d.toNat) = -2 := by omega
  have h2 : ((√q : ℝ) : ℂ) ^ (-2 : ℤ) = (q : ℂ)⁻¹ := by rw [_root_.zpow_neg, sq_two hq]
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  calc (q : ℂ) * (b α.1.1 * ε * ((√q : ℝ) : ℂ) ^ (2 * (cN d τ α.1.1 : ℤ) + 2 * α.1.1.val + 2 - 2 * n - d.toNat)) *
        (b α.1.2 * ε * ((√q : ℝ) : ℂ) ^ (2 * (cN d τ α.1.2 : ℤ) + 2 * α.1.2.val + 2 - 2 * n - d.toNat))
      = q * (((√q : ℝ) : ℂ) ^ (2 * (cN d τ α.1.1 : ℤ) + 2 * α.1.1.val + 2 - 2 * n - d.toNat) *
        ((√q : ℝ) : ℂ) ^ (2 * (cN d τ α.1.2 : ℤ) + 2 * α.1.2.val + 2 - 2 * n - d.toNat)) * ε ^ 2 * (b α.1.1 * b α.1.2) := by ring
    _ = _ := by rw [← zpow_add₀ (sq_ne hq), e, h2, mul_inv_cancel₀ hq']; ring

theorem chainCharacter_short_root {q : ℝ} (hq : 0 < q) (ε : ℂ) (b : Fin n → ℂ) (τ : ℤ) (i : Fin n)
    (hw : (cN d τ i : ℤ) + cN d τ i + 1 + i.val + i.val = 2 * n - 2 + d.toNat) :
    ((√q : ℝ) : ℂ) * cχ d q ε b τ i = ε * b i := by
  unfold cχ
  have e : (2 * (cN d τ i : ℤ) + 2 * i.val + 2 - 2 * n - d.toNat) = -1 := by omega
  rw [e, _root_.zpow_neg_one]
  have := sq_ne hq
  field_simp

theorem norm_chainCharacter {q : ℝ} (hq : 0 < q) (ε : ℂ) (b : Fin n → ℂ) (τ : ℤ) (i : Fin n) :
    ((‖cχ d q ε b τ i‖ : ℝ) : ℂ) = cχ d q (‖ε‖ : ℂ) (fun j => (‖b j‖ : ℂ)) τ i := by
  unfold cχ
  rw [norm_mul, norm_mul, norm_zpow, Complex.norm_of_nonneg (Real.sqrt_nonneg q)]
  push_cast; ring

theorem chainCharacter_ne_zero {q : ℝ} (hq : 0 < q) {ε : ℂ} (hε : ε ≠ 0) {b : Fin n → ℂ} (hb : ∀ i, b i ≠ 0) (τ : ℤ) (i : Fin n) :
    cχ d q ε b τ i ≠ 0 := by
  unfold cχ
  exact mul_ne_zero (mul_ne_zero (hb i) hε) (zpow_ne_zero _ (sq_ne hq))

theorem ps_shift (hw : GeneralLinearForms.SpinorGroup.St_wall) {τ τ' : ℤ} (hle : τ ≤ τ') (hno : ∀ α : RadicalRoot d n, τ ≤ wall α → τ' ≤ wall α) :
    ∀ (a : Fin n × Bool) b, IsPositiveRoot d τ' a b → IsPositiveRoot d τ a b := by
  intro a b hp
  rcases (hw n d).2.1 τ τ' a b hle hp with h | ⟨α, h1, h2, -⟩
  · exact h
  · exact absurd (hno α h1) (not_le.2 h2)

section ch
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {τ : ℤ}

theorem chainCondition_mono {τ' : ℤ} {F : SpinorGL (kv v) n → ℂ} (h : ChamberTransformationLaws d θ ε χ τ F)
    (hp : ∀ (a : Fin n × Bool) b, IsPositiveRoot d τ' a b → IsPositiveRoot d τ a b) : ChamberTransformationLaws d θ ε χ τ' F :=
  ⟨h.rt, h.tor, fun g hg a b y hab => h.inv g hg a b y (hp a b hab)⟩

theorem chainCondition_norm {F : SpinorGL (kv v) n → ℂ} (h : ChamberTransformationLaws d θ ε χ τ F) :
    ChamberTransformationLaws d θ (‖ε‖ : ℂ) (fun i => (‖χ i‖ : ℂ)) τ (fun g => (‖F g‖ : ℂ)) := by
  refine ⟨fun g hg κ hκ r hr => ?_, fun g hg z t => ?_, fun g hg a b y hab => ?_⟩
  · simp only [h.rt g hg κ hκ r hr, norm_mul, norm_zpow]; push_cast; ring
  · simp only [h.tor g hg z t, norm_mul, norm_zpow, norm_prod]; push_cast; ring
  · simp only [h.inv g hg a b y hab]

theorem chainCondition_congr (hmt : GeneralLinearForms.SpinorGroup.AllLeviEmbeddingProperties) (hrot : GeneralLinearForms.SpinorGroup.St_rot) {G G1 : SpinorGL (kv v) n → ℂ} (h : ChamberTransformationLaws d θ ε χ τ G1)
    (e : ∀ g ∈ SpinorNormaliser (kv v) n d, G g = G1 g) : ChamberTransformationLaws d θ ε χ τ G := by
  refine ⟨fun g hg κ hκ r hr => ?_, fun g hg z t => ?_, fun g hg a b y hab => ?_⟩
  · rw [e _ (Subgroup.mul_mem _ hg hκ), e g hg, h.rt g hg κ hκ r hr]
  · have hm := (hmt (kv v) n).mem d (dg t) z
    rw [e _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm.2.1 hm.1) hg), e g hg, h.tor g hg z t]
  · rw [e _ (Subgroup.mul_mem _ ((hrot (kv v) n d).val a b y hab.1).2 hg), e g hg, h.inv g hg a b y hab]
end ch

end GeneralLinearForms.Proofs₂.SphericalRootChain
