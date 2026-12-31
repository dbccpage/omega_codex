import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace RegularInnerProduct
open GeneralLinearForms.Pairs GeneralLinearForms.Pairs.Injective GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄)
open GeneralLinearForms.GammaMultiplicativity (SmN)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n : ℕ} {A B : Space L n} {w w' : GLv v n → ℂ} {Φ : (Fin n → kv v) → ℂ}

theorem norm_centre (hw : w ∈ A.W) (z g) : ‖w (g * blockScalarDiagonal n z)‖ = ‖w g‖ := by rw [← scalarUnit_commute, Space.norm_centre hw]
theorem mem_pair (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) : (⟨w, star w', Φ⟩ : Datum v n n) ∈ A.pairData B := Space.mk_mem hw hw' T.1 T.2
theorem left_eq' : (⟨w, star w', Φ⟩ : Datum v n n).left le_rfl = prod w w' Φ := left_eq
theorem right_eq : (⟨w, star w', Φ⟩ : Datum v n n).right L.μ L.ψ = prod (star (sharp n w')) (star (sharp n w)) (hat L.μ L.ψ Φ) := funext fun h => by
  simp [Datum.right, prod, rowIntegral_of_le L.μ le_rfl n.le_succ, up_self, sharp_eq le_rfl, mul_comm]
theorem smN (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) : SmN v (prod w w' Φ) := smoothUnipotentInvariant_prod (A.whittaker w hw).1 (B.whittaker w' hw').1 T
theorem lim_left {β c a} (H : A.Equation B le_rfl β c a) (hw : w ∈ A.W) (hw' : w' ∈ B.W) (Φ) (T : Test Φ) : ∃ b, Lim L β (prod w w' Φ) b :=
  have ⟨_, _, r, _⟩ := H.2.2.equation _ (mem_pair hw hw' T)
  ⟨_, of_ratio (smN hw hw' T) (by rwa [left_eq'] at r)⟩
theorem lim_right {β c a} (H : A.Equation A le_rfl β c a) (hw : w ∈ A.W) (Φ) (T : Test Φ) : ∃ b, Lim L (β.map conj) (prod w w Φ) b := by
  have T' := test_hat L.inv T.1 T.2
  obtain ⟨_, _, -, r, -⟩ := H.2.2.equation _ (mem_pair (A.flip w hw) (A.flip w hw) ⟨T'.1, T'.2.1⟩)
  rw [right_eq, flip_flip, show hat L.μ L.ψ (hat L.inv.μ L.inv.ψ Φ) = Φ from (test_hat L T.1 T.2).2.2] at r
  exact ⟨_, of_ratio (smN hw hw T) r⟩

variable (L) in
def Z (w w' : GLv v n → ℂ) (Φ : (Fin n → kv v) → ℂ) : ℂ := zeta L.μ L.ϖ n (prod w w' Φ) 1
theorem form_eq : form L w w' = Z L w w' (ballTruncatedRowCharacter L.ψ 1 0 0) := by
  rw [form, left_eq', Z]; congr 2; funext x; simp [ballTruncatedRowCharacter]
theorem form_conj : conj (form L w w') = form L w' w := by
  simp only [form_eq, Z, zeta, conj_tsum, ← cell_conj]
  congr 1; funext l; congr 1; funext g
  simp [power, prod, ballTruncatedRowCharacter, apply_ite conj, ← exp_conj, mul_comm]
theorem hat_move (T : Test Φ) (hn : 0 < n) (y : GLv v n) : ‖y.val.det‖ * hat L.μ L.ψ (fun x => Φ (x ᵥ* y.val)) 0 = hat L.μ L.ψ Φ 0 := by
  have d : y.val.det ≠ 0 := (GeneralLinearGroup.det y).ne_zero
  have := ((WeightedShifting.s_basic _ _ _ _ n L.self hn).lin (of.symm y.valᵀ) (by simpa using d)).1
  simp only [Equiv.apply_symm_apply, det_transpose, mulVec_transpose] at this
  simp only [hat, dotProduct_zero, AddChar.map_zero_eq_one, mul_one]
  rw [← integral_map (f := Φ) (φ := (· ᵥ* y.val)) (continuous_id.matrix_vecMul continuous_const).measurable.aemeasurable T.1.continuous.aestronglyMeasurable, this, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 d), ofReal_one, one_mul]
theorem hat_ne (a : (kv v)ˣ) (b : Fin n → kv v) : hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ a b 0) 0 ≠ 0 := by
  have : 0 < √‖L.δ.val‖ := Real.sqrt_pos.2 (norm_pos_iff.2 L.δ.ne_zero)
  simp [fourier_wave₂, ballTruncatedRowCharacter, this.ne', div_nonneg]

theorem conv (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) : Converges L.μ L.ϖ n (prod w w' Φ) := by
  rw [← left_eq']; exact (Space.converges_left le_rfl (mem_pair hw hw' T)).2
theorem Z_add {x x' y y' Ψ Θ} (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) (hx : x ∈ A.W) (hx' : x' ∈ B.W) (T' : Test Ψ) (z : ℂ) (e : ∀ g, prod y y' Θ g = z * prod w w' Φ g + prod x x' Ψ g) :
    Z L y y' Θ = z * Z L w w' Φ + Z L x x' Ψ := by
  have c {w w' Φ} (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) : Continuous (power n (prod w w' Φ) 1) ∧ Summable (cell L.μ L.ϖ (power n (prod w w' Φ) 1)) :=
    ⟨let ⟨_, t0, ht⟩ := (smoothUnipotentInvariant_power n (smN hw hw' T) 1).2; (isLocallyConstant_of_smoothOfLevel t0 ht).continuous,
      ((conv hw hw' T 1 one_pos).norm.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cell_le L _)).of_norm⟩
  have : power n (prod y y' Θ) 1 = (fun g => z * power n (prod w w' Φ) 1 g) + power n (prod x x' Ψ) 1 := funext fun g => by simp only [power, e, Pi.add_apply]; ring
  simp only [Z, zeta, this, cell_add L (A := fun g => z * power n (prod w w' Φ) 1 g) (continuous_const.mul (c hw hw' T).1) (c hx hx' T').1, cell_smul]
  rw [((c hw hw' T).2.mul_left z).tsum_add (c hx hx' T').2, tsum_mul_left]
theorem Z_move (hw : w ∈ A.W) (hw' : w' ∈ B.W) (T : Test Φ) (y : GLv v n) : ‖y.val.det‖ * Z L (fun g => w (g * y)) (fun g => w' (g * y)) (fun x => Φ (x ᵥ* y.val)) = Z L w w' Φ := by
  have d : ∀ h : GLv v n, ‖h.val.det‖ ≠ 0 := fun h => norm_ne_zero_iff.2 (GeneralLinearGroup.det h).ne_zero
  rw [Z, Z, zeta, zeta, ← (s_invariant K v L n _ y (smoothUnipotentInvariant_power n (smN hw hw' T) 1) (conv hw hw' T 1 one_pos)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => (cell_smul L _ _ l).symm.trans (congrArg (cell L.μ L.ϖ · l) (funext fun h => ?_))
  simp only [power, prod, lastRow_mul₂, Units.val_mul, det_mul, norm_mul, Real.log_mul (d h) (d y), sub_self, zero_div, sub_zero, one_mul, ← ofReal_exp, Real.exp_add,
    Real.exp_log ((norm_nonneg _).lt_of_ne' (d y)), ofReal_mul]
  ring
theorem form_add {x} (hw : w ∈ A.W) (hx : x ∈ A.W) (hw' : w' ∈ B.W) (z : ℂ) : form L (z • w + x) w' = z * form L w w' + form L x w' := by
  simp only [form_eq]
  exact Z_add hw hw' (isLocallyConstant_hasCompactSupport_wave L ..) hx hw' (isLocallyConstant_hasCompactSupport_wave L ..) z fun g => by simp only [prod, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem eq_zero (hw : w ∈ A.W) (h : size L w ≤ 0) : w = 0 := by_contra fun h0 => (Space.size_pos hw h0).not_ge h
theorem core {V : Type} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] GLv v n → ℂ) (inj : Function.Injective f) (m : ∀ x, f x ∈ A.W) :
    ∃ b : InnerProductSpace.Core ℂ V, ∀ x y, b.inner y x = form L (f x) (f y) := by
  have lin (z : ℂ) x x' y : form L (f y) (f (z • x + x')) = conj z * form L (f y) (f x) + form L (f y) (f x') := by
    rw [← form_conj, map_add, map_smul, form_add (m x) (m x') (m y), map_add, map_mul, form_conj, form_conj]
  have z y : form L (f y) 0 = 0 := by simpa using lin 1 0 0 y
  exact ⟨{
    inner := fun y x => form L (f x) (f y), conj_inner_symm := fun _ _ => form_conj, re_inner_nonneg := fun _ => size_nonneg _
    add_left := fun x x' y => by simpa using lin 1 x x' y, smul_left := fun x y a => by simpa [z] using lin a x 0 y
    definite := fun x h => inj ((eq_zero (m x) (congrArg re h).le).trans f.map_zero.symm) }, fun _ _ => rfl⟩

theorem Z_zero (R : A.Regular) (hw : w ∈ A.W) (hw' : w' ∈ A.W) (T : Test Φ) (h : hat L.μ L.ψ Φ 0 = 0) : Z L w w' Φ = 0 := by
  obtain ⟨β, c, a, H⟩ := R
  obtain ⟨F, F', r, r', e⟩ := H.2.2.equation _ (mem_pair hw hw' T)
  have T' : Test (hat L.μ L.ψ Φ) := (test_hat L T.1 T.2).imp_right And.left
  have j := A.flip w hw
  have j' := A.flip w' hw'
  have q1 := one_lt_q (v := v)
  have := e 1
  rw [right_eq] at r'
  rw [sub_self, vanish (s_invariant K) (norm_centre j') (norm_centre j) (lim_right H j') (lim_right H j) T' h (of_ratio (smN j' j T') r'), r.2.2 1 one_pos, left_eq'] at this
  refine (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (norm_ne_zero_iff.1 (H.1 ▸ one_ne_zero)) fun z => ?_))).resolve_left (Multiset.prod_ne_zero fun z => ?_)
  · exact (pow_pos (one_pos.trans q1) a).ne' (ofReal_eq_zero.1 ((cpow_eq_zero_iff _ _).1 z).1)
  · obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 z
    obtain ⟨r, -, hr⟩ := H.2.1.2 z hz
    have := congrArg norm (sub_eq_zero.1 e)
    rw [norm_mul, hr, Equation.norm_residueCardCpow, ← Real.rpow_add (one_pos.trans q1), norm_one] at this
    exact (Real.rpow_lt_one_of_one_lt_of_neg q1 (by simp; linarith [r.cast_nonneg (α := ℝ)])).ne' this
theorem Z_eq (R : A.Regular) (hw : w ∈ A.W) (hw' : w' ∈ A.W) (T : Test Φ) : hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) 0 * Z L w w' Φ = hat L.μ L.ψ Φ 0 * form L w w' := by
  have T0 : Test (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) := isLocallyConstant_hasCompactSupport_wave L ..
  have h0 := hat_ne (L := L) 1 (0 : Fin n → kv v)
  set c := -(hat L.μ L.ψ Φ 0 / hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) 0) with hc
  have m := (Cell.rowTestFunctions v n).smul_mem c T0
  have := Z_add (y := w) (y' := w') (Θ := fun x => c * ballTruncatedRowCharacter L.ψ 1 0 0 x + Φ x) hw hw' T0 hw hw' T c fun g => by simp only [prod]; ring
  rw [Z_zero R hw hw' (T0.add T c) ((congrFun (hat_add L m.1 m.2 T.1 T.2) 0).trans (by rw [hat_smul]; simp [hc, h0])), ← form_eq, hc] at this
  field_simp at this
  linear_combination -this
end RegularInnerProduct
open RegularInnerProduct Pairs Pairs.Injective

theorem s_form {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_form L := by
  refine ⟨fun n A B β c a c' a' F H H' ⟨w, w', Φ⟩ ⟨hw, hw', T⟩ h r => ?_, fun n A => RegularInnerProduct.core A.W.subtype A.W.injective_subtype Subtype.prop, fun n A y R w hw w' hw' => ?_, fun n A R w hw h => ?_⟩
  · rw [← star_star w', left_eq'] at r
    exact vanish (s_invariant K) (RegularInnerProduct.norm_centre hw) (RegularInnerProduct.norm_centre hw') (lim_left H hw hw) (lim_left H' hw' hw') T h (of_ratio (smN hw hw' T) r)
  · have T0 : Test (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) := isLocallyConstant_hasCompactSupport_wave L ..
    refine mul_left_cancel₀ (hat_ne (L := L) 1 (0 : Fin n → kv v)) ?_
    rw [form_eq (w := w), ← Z_move hw hw' T0 y, mul_left_comm, Z_eq R (Space.right_mem hw y) (Space.right_mem hw' y) (T0.move y), ← mul_assoc, hat_move T0 A.pos]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero A.pos.ne'
    obtain ⟨⟨e, e0, e1⟩, he⟩ := Space.level hw
    have := Z_eq R hw hw (isLocallyConstant_hasCompactSupport_wave L (Units.mk0 e e0) (RankinSelbergDefinitions.lastRow₄ 1) 0)
    rw [Z, show prod w w _ = fun _ => 0 from funext fun g => ?_] at this
    · refine RegularInnerProduct.eq_zero hw (congrArg re ((mul_eq_zero.1 (this.symm.trans (mul_eq_zero_of_right _ ?_))).resolve_left (hat_ne _ _))).le
      simp [zeta, cell_const L (A := power (n + 1) (fun _ => 0) 1) (a := 0) fun _ _ => zero_mul _]
    rw [prod, ballTruncatedRowCharacter]
    split_ifs with c
    · obtain ⟨k, hk, g, hg, rfl⟩ := Localised.exists_row e1 g c
      rw [smoothOfLevel_iff.1 he k hk, h g ((((Main.Top.reductionTheory_matrix_holds _ _).z0 g).2.2.2.2.2.1 A.pos).2 hg), zero_mul, zero_mul]
    · exact mul_zero _

end GeneralLinearForms.LocalBijection
