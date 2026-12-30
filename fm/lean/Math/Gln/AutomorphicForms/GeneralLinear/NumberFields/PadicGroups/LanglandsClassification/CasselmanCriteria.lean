import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CoefficientDecay

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace CasselmanCriteria
open JacquetExponents
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {L : Place v} {c : ℂ}
theorem antitone_weight (i : ℤ) (j : ℕ) : Antitone ((fun _ => i) + step n k j) := antitone_const.add (antitone_step (Int.natCast_nonneg _))
theorem residueCard_rpow_twoRho_eq_norm_half_pow (hk : k ≤ n) (i : ℤ) (j : ℕ) : q v ^ ((twoRhoPairing ((fun _ => i) + step n k j) : ℝ) / 2) = ‖half v n k‖ ^ j := by
  rw [twoRho_add₃, twoRho_const, twoRho_step hk, norm_half hk, ← Real.rpow_mul_natCast q_pos.le]
  congr 1; push_cast; ring
theorem pure_of_tempered {π : Irr v n} (h : π.Tempered) : π.Pure L 0 := fun k c a => by
  obtain ⟨f, hf, b⟩ := exists_coeff a
  have hc := a.2.choose_spec.choose_spec.1
  have key σ (hσ : σ > (0 : ℝ)) : ∃ C, ∀ (i : ℤ) (j : ℕ), ‖π.central L.ϖ‖ ^ i * ‖c‖ ^ j ≤ C * q v ^ (σ * ∑ a, |((((fun _ => i) + step n k j :) a : ℤ) : ℝ)|) :=
    (h _ L.unif f hf σ hσ).imp fun C d i j => by
      have := d _ (antitone_weight (k := k) i j)
      rwa [b, Real.rpow_sub q_pos, residueCard_rpow_twoRho_eq_norm_half_pow a.1, central_zpow, norm_mul, norm_zpow, norm_pow, norm_div, div_pow, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (pow_pos (norm_pos_iff.2 half_ne_zero) _)] at this
  have le : ‖c‖ ≤ 1 := le_one q_pos n fun σ hσ => (key σ hσ).elim fun C d => ⟨max C 0, fun j => by
    refine (le_of_eq (by simp)).trans ((d 0 j).trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le Pairs.one_lt_q.le ?_) (Real.rpow_pos_of_pos q_pos _).le (le_max_right _ _)))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ (j : ℝ) fun a _ => ?_).trans (by simp)) hσ.le
    simp only [step, Pi.add_apply]; split_ifs <;> simp⟩
  refine ⟨by simpa [le_order hc] using le, fun z => ?_⟩
  subst z
  obtain rfl := (exponent_top π).1 a
  have : ‖π.central L.ϖ‖⁻¹ ≤ 1 := le_one q_pos k fun σ hσ => (key σ hσ).imp fun C d j => by simpa [step, mul_assoc] using d (-j) 0
  simp [order, le.antisymm ((inv_le_one₀ (norm_pos_iff.2 hc)).1 this)]
theorem order_pos {π : Irr v n} (h : π.Discrete) (h0 : 0 < k) (hk : k < n) (a : π.Exponent L k c) : 0 < order v c := by
  obtain ⟨f, hf, b⟩ := exists_coeff a
  let w (j : ℕ) : {l : Fin n → ℤ // Antitone l ∧ l ⟨0, π.pos⟩ = 0} := ⟨(fun _ => -(j : ℤ)) + step n k j, antitone_weight _ j, by simp [step, h0]⟩
  have hw : Function.Injective w := fun i j z => by simpa [w, step] using congr($z.1 ⟨k, hk⟩)
  have := ((h.2 _ L.unif f hf).comp_injective hw).congr (g := fun j => (‖c‖ ^ 2) ^ j) fun j => by
    have := norm_pos_iff.2 (half_ne_zero (v := v) (n := n) (k := k))
    have e (x : ℤ) : q v ^ x = (q v ^ ((x : ℝ) / 2)) ^ 2 := by rw [← Real.rpow_mul_natCast q_pos.le, ← Real.rpow_intCast]; simp
    simp only [Function.comp, w, b, e, residueCard_rpow_twoRho_eq_norm_half_pow a.1, norm_mul, norm_central (pure_of_tempered h.1), norm_pow, norm_div, div_pow]
    field_simp
    ring
  simpa [lt_order a.2.choose_spec.choose_spec.1, sq_lt_one_iff₀] using this
theorem not_exponent {π : Irr v n} (h : π.Supercuspidal) (h0 : 0 < k) (hk : k < n) : ¬ π.Exponent L k c := fun a => by
  obtain ⟨f, hf, b⟩ := exists_coeff a
  obtain ⟨Ω, d, d'⟩ := h f hf
  obtain ⟨C, e⟩ := d.bddAbove_image (f := fun g => ‖g.val ⟨k, hk⟩ ⟨k, hk⟩ * g⁻¹.val ⟨0, π.pos⟩ ⟨0, π.pos⟩‖) ((continuous_entry _ _).mul ((continuous_entry _ _).comp continuous_inv)).norm.continuousOn
  obtain ⟨j, i⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (Pairs.one_lt_q (v := v))).eventually_gt_atTop C).exists
  obtain ⟨z, y⟩ := d' _ (b 0 j ▸ mul_ne_zero (π.central_ne_zero _) (pow_ne_zero _ (div_ne_zero a.2.choose_spec.choose_spec.1 half_ne_zero)))
  refine i.not_ge (le_of_eq_of_le ?_ (e ⟨_, y, rfl⟩))
  have := norm_unif_zpow L.unif (-j)
  simp only [Pairs.scalarUnit_eq_diagonal_const, diagPow, Pairs.diag_mul_diag₂, Pairs.diagonal_units_inv₂]
  simp_all [dg, step, mul_comm]
variable [AdeleTopologyProperties K] {π : Irr v (n + 1)}
theorem tempered_of_pure (h : π.Pure L 0) : π.Tempered := fun ϖ hϖ f hf σ hσ => by
  obtain ⟨C, a, b⟩ := coeff_bound h (r := -(σ / 2)) (fun k c _ _ a => by linarith [(h k c a).1]) hϖ hf
  refine ⟨C, fun l hl => (b l hl).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le Pairs.one_lt_q.le ?_) a)⟩
  have (i : Fin (n + 1)) : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| := Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  nlinarith [(abs_le.1 (this 0)).2, (abs_le.1 (this (Fin.last n))).1]
theorem discrete_of_pos (h : π.Pure L 0) (h' : ∀ k c, 0 < k → k < n + 1 → π.Exponent L k c → 0 < order v c) : π.Discrete := ⟨tempered_of_pure h, fun ϖ hϖ f hf => by
  have : ∀ᶠ r in nhds (0 : ℝ), ∀ k ∈ Set.Ioo 0 (n + 1), ∀ c ∈ {c | π.Exponent L k c}, r < order v c :=
    (eventually_all_finite (Set.finite_Ioo _ _)).2 fun k a => (eventually_all_finite (finite π k)).2 fun c b => eventually_lt_nhds (h' k c a.1 a.2 b)
  obtain ⟨r, hr, a⟩ := this.exists_gt
  obtain ⟨C, -, b⟩ := coeff_bound h (fun k c i j => a k ⟨i, Nat.lt_succ_of_le j⟩ c) hϖ hf
  have hq := q_pos (v := v)
  refine .of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
    ((summable_gap (n := n) (Real.rpow_pos_of_pos hq (-2 * r)).le (Real.rpow_lt_one_of_one_lt_of_neg Pairs.one_lt_q (by linarith))).mul_left (C ^ 2))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b _ l.2.1) 2) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_left_comm, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_intCast hq.le, ← Real.rpow_intCast, ← Real.rpow_add hq]
  congr 2; push_cast; ring⟩
open scoped Pointwise in
theorem supercuspidal (h : ∀ k c, 0 < k → k < n + 1 → ¬ π.Exponent L k c) : π.Supercuspidal := fun f hf => by
  obtain ⟨e, x, Λ, a, b, rfl⟩ := π.mem_coeffs.1 hf
  obtain ⟨F, d, d'⟩ := (mult_op L π.toAdm e).support fun i c z => by_contra fun hc =>
    h _ _ i.val.succ_pos (by omega) (exponent_of_op (e := e) (by omega) one_ne_zero hc (by rwa [one_smul]))
  refine ⟨_, (Pairs.isCompact_integralGL₇.mul (d.image (diagPow L.ϖ)).isCompact).mul Pairs.isCompact_integralGL₇, fun g hg => ?_⟩
  obtain ⟨l, hl, κ, hκ, κ', hκ', rfl⟩ := cartan L.unif g
  obtain ⟨j, l', i, rfl⟩ := d' l hl fun z => hg (by
    rw [Adm.coef, rep_mul, rep_mul, ← π.apply_avg e Λ fun κ z => b κ z _, ← π.move_avg e hκ, ← coe_op L π.toAdm e l ⟨_, Adm.move_mem_fixed hκ' a⟩, z]; simp)
  refine ⟨(L.ϖ ^ j)⁻¹, _, ⟨κ, hκ, _, ⟨l', i, rfl⟩, rfl⟩, κ', hκ', ?_⟩
  rw [diagPow_add, diagPow_const, partialScalar_inv, ← mul_assoc κ, ← Pairs.scalarUnit_commute]
  simp [mul_assoc]
end CasselmanCriteria
open CasselmanCriteria

theorem s_decay {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_decay L :=
  { bound := fun _ _ _ _ _ x h hr => bound h hr x
    tempered := fun
      | 0, π => π.pos.false.elim
      | _ + 1, _ => ⟨pure_of_tempered, tempered_of_pure⟩
    discrete := fun
      | 0, π => π.pos.false.elim
      | _ + 1, _ => ⟨fun h => ⟨pure_of_tempered h.1, fun _ _ => order_pos h⟩, fun h => discrete_of_pos h.1 h.2⟩
    supercuspidal := fun
      | 0, π => π.pos.false.elim
      | _ + 1, _ => ⟨fun h _ _ => not_exponent h, supercuspidal⟩ }

end GeneralLinearForms.LocalBijection
