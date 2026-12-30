import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.LastColumn

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
open GeneralLinearForms.Arcs (Bump)
namespace Major
variable {n r : ℕ} {S T : Finset (Pl ℚ)} {M : ℝ}

structure Size (S T : Finset (Pl ℚ)) (M : ℝ) (V : Fin (r + 1) → Ad ℚ) : Prop where
  inf : ∀ i, ‖pinf (V i)‖ ≤ M
  inf' : 1 ≤ M * ‖pinf (V (Fin.last r))‖
  fin : ∀ v i, ‖pv v (V i)‖ ≤ M
  one : ∀ v ∉ T, ∀ i, ‖pv v (V i)‖ ≤ 1
  fin' : ∀ v ∈ S, 1 ≤ M * ‖pv v (V (Fin.last r))‖

theorem Size.ne {V : Fin (r + 1) → Ad ℚ} (h : Size S T M V) : V (Fin.last r) ≠ 0 := fun e => by
  have := h.inf'
  rw [e, map_zero, norm_zero, mul_zero] at this
  exact not_lt.2 this one_pos

theorem Size.arc {V : Fin (r + 1) → Ad ℚ} (h : Size S T M V) (M1 : 1 ≤ M) {y : Fin r → Ad ℚ} {a : (Ad ℚ)ˣ} (l : V (Fin.last r) = a.val) (c : ∀ i, V i.castSucc = -y i * a.val) :
    Within S (M * M) y ∧ ln a + Real.log (den S y) ≤ (T.card + 1) * Real.log M := by
  have key (x t : ℝ) (x0 : 0 ≤ x) (a : x * t ≤ M) (b : 1 ≤ M * t) : x ≤ M * M := by
    have := mul_le_mul_of_nonneg_left b x0
    have := mul_le_mul_of_nonneg_left a (zero_le_one.trans M1)
    linarith
  have ci (i : Fin r) : ‖pinf (V i.castSucc)‖ = ‖pinf (y i)‖ * ‖pinf a.val‖ := by rw [c, map_mul, norm_mul_infinitePart, map_neg, norm_neg]
  have cf (v) (i : Fin r) : ‖pv v (V i.castSucc)‖ = ‖pv v (y i)‖ * ‖pv v a.val‖ := by rw [c, map_mul, norm_mul, map_neg, norm_neg]
  refine ⟨fun i => ⟨key _ _ (norm_nonneg _) (ci i ▸ h.inf _) (l ▸ h.inf'), fun v hv => key _ _ (norm_nonneg _) (cf v i ▸ h.fin v _) (l ▸ h.fin' v hv)⟩, ?_⟩
  have B := adelic_analysis_basis_statement ℚ
  have u (v) : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, a.mul_inv, map_one, norm_one]
  have pa (v) : 0 < ‖pv v a.val‖ := (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one (u v))
  have pd (v : Pl ℚ) : 0 < if v ∈ S then (1 : ℝ) else max 1 ‖fun i => pv v (y i)‖ := by
    split_ifs
    exacts [one_pos, one_pos.trans_le (le_max_left _ _)]
  have fa : ∀ᶠ v in cofinite, ‖pv v a.val‖ = 1 := by
    filter_upwards [B.ae a.val, B.ae (a⁻¹).val] with v p q
    exact p.antisymm ((u v).ge.trans (mul_le_of_le_one_right (norm_nonneg _) q))
  have fd : ∀ᶠ v in cofinite, (if v ∈ S then (1 : ℝ) else max 1 ‖fun i => pv v (y i)‖) = 1 := by
    filter_upwards [eventually_all.2 fun i => B.ae (y i)] with v p
    rw [max_eq_left ((pi_norm_le_iff_of_nonneg zero_le_one).2 p), ite_self]
  have bd (v) (b : ℝ) (hb : ∀ i, ‖pv v (V i)‖ ≤ b) : ‖pv v a.val‖ * (if v ∈ S then (1 : ℝ) else max 1 ‖fun i => pv v (y i)‖) ≤ b := by
    have o : ‖pv v a.val‖ * 1 ≤ b := by rw [mul_one, ← l]; exact hb _
    split_ifs
    · exact o
    · rw [mul_max_of_nonneg _ _ (pa v).le]
      refine max_le o ((le_div_iff₀' (pa v)).1 ((pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg _).trans (hb 0)) (pa v).le)).2 fun i => ?_))
      exact (le_div_iff₀ (pa v)).2 (cf v i ▸ hb _)
  have P := prod_le (eventually_cofinite.1 fa) (eventually_cofinite.1 fd) T (fun v => (mul_pos (pa v) (pd v)).le) (fun v => bd v M (h.fin v)) fun v hv => bd v 1 (h.one v hv)
  have p1 : 0 < ∏ᶠ v, ‖pv v a.val‖ := finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) pa
  have p2 : 0 < den S y := finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) pd
  have p0 : 0 < ‖pinf a.val‖ := norm_pos_iff.2 (a.isUnit.map pinf).ne_zero
  rw [ln, norm_eq, ← Real.log_mul (mul_pos p0 p1).ne' p2.ne', ← Nat.cast_succ, ← Real.log_pow, pow_succ', mul_assoc]
  exact Real.log_le_log (mul_pos p0 (mul_pos p1 p2)) (mul_le_mul (l ▸ h.inf _) P (mul_pos p1 p2).le (zero_le_one.trans M1))

theorem base {P : Probe r} {f : Fn (r + 1)} (hf : Seed S P f) : ∃ M ≥ (1 : ℝ), ∀ g, f g ≠ 0 → Size S S M (lc g) ∧ lnd g ≤ M := by
  have B := adelic_analysis_basis_statement ℚ
  have K : IsCompact (tsupport f) := hf.cc.2
  have ci (i) : Continuous fun g : G ℚ (r + 1) => ‖pinf (lc g i)‖ := (B.cont.1.comp (cont_lc i)).norm
  have cf (v i) : Continuous fun g : G ℚ (r + 1) => ‖pv v (lc g i)‖ := ((B.cont.2.2 v).1.comp (cont_lc i)).norm
  obtain ⟨M, M1, h1, h2, h3, h4, h5⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all.2 fun i => ev_le K (ci i).continuousOn).and
    ((ev_ge K (ci (Fin.last r)) fun g hg => norm_pos_iff.2 (hf.cell g hg).1).and
    (((eventually_all_finset S).2 fun v _ => eventually_all.2 fun i => ev_le K (cf v i).continuousOn).and
    (((eventually_all_finset S).2 fun v hv => ev_ge K (cf v (Fin.last r)) fun g hg => norm_pos_iff.2 ((hf.cell g hg).2 v hv)).and (ev_le K continuous_logNormDet_adelic.continuousOn)))))).exists
  refine ⟨M, M1, fun g z => ?_⟩
  have hg := subset_tsupport f z
  have o (v) (hv : v ∉ S) (i) : ‖pv v (lc g i)‖ ≤ 1 := (((adelicAnalysis_aux_three_holds ℚ _).ko v _).1 (hf.off g z v hv) i _).2
  exact ⟨⟨fun i => h1 i g hg, h2 g hg, fun v i => if hv : v ∈ S then h3 v hv i g hg else (o v hv i).trans M1, o, fun v hv => h4 v hv g hg⟩, h5 g hg⟩

abbrev InverseSupportSet (β : BumpFunctionData n) : Set (G ℚ n) := {g | IsTrivialOff ∅ g ∧ rm g ∈ tsupport β}
theorem det_inf {β : BumpFunctionData n} (h : Bump β) : ∃ C, ∀ x ∈ InverseSupportSet β, -lnd x ≤ C := by
  have c : Continuous fun x : Fin n × Fin n → EE ℚ => ‖(of x.curry).det‖ := (continuous_matrix fun i l => continuous_apply (i, l)).matrix_det.norm
  obtain ⟨C, hC⟩ := (ev_le (φ := fun x => -Real.log ‖(of x.curry).det‖) h.2.1 (c.continuousOn.log fun x hx => norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 (h.2.2 x hx)).ne_zero).neg).exists
  exact ⟨C, fun x hx => by rw [lnd_eq_log_norm_det_ginf hx.1, show (glInfiniteComponent x).val = of (rm x).curry from Matrix.ext fun _ _ => rfl]; exact hC _ hx.2⟩
theorem near_inf {β : BumpFunctionData n} {ε : ℝ} (h : Narrow ε β) {x : G ℚ n} (hx : x ∈ InverseSupportSet β) (i l : Fin n) : ‖((glInfiniteComponent x).val - 1) i l‖ ≤ ε := by
  rw [← Units.val_one, ← map_one glInfiniteComponent]
  exact (norm_le_pi_norm (rm x - rm (1 : G ℚ n)) (i, l)).trans (h.2 _ hx.2)

theorem size (Hl : St_local) {P : Probe r} {f : Fn (r + 1)} (hf : Seed S P f) : ∃ ε > (0 : ℝ), ∀ β₀ β, Narrow ε β₀ → Narrow ε β → ∀ w ∉ S, ∀ F : Finset (G ℚ (r + 1)),
    (∀ y ∈ F, glInfiniteComponent y = 1 ∧ ∀ v ∈ insert w S, gv v y = 1) → ∃ (T : Finset (Pl ℚ)) (M C : ℝ), 1 ≤ M ∧ ∀ (j : ℕ) (t : AdicGeneralLinear w r),
      IsIntegralAt₂ t⁻¹ ∧ (j : ℤ) ≤ ordDet t⁻¹ ∧ ordDet t⁻¹ ≤ 2 * (j : ℤ) → ∀ x₁ ∈ InverseSupportSet β, ∀ x₂ ∈ F, ∀ x₄ ∈ InverseSupportSet β₀, ∀ g,
      truncateAt w (2 * j) f (g * (x₁ * (x₂ * (finitePlaceEmbedding w (up r.le_succ t) * x₄)))) ≠ 0 → Size S T M (lc g) ∧ lnd g ≤ C - j * Real.log (q w) := by
  obtain ⟨M₀, M1, h₀⟩ := base hf
  have B := adelic_analysis_basis_statement ℚ
  refine ⟨1 / (6 * (r + 1 : ℕ) * M₀ * M₀), by positivity, fun β₀ β n₀ n₁ w hw F hF => ?_⟩
  obtain ⟨C₀, c₀⟩ := det_inf n₀.1
  obtain ⟨C₁, c₁⟩ := det_inf n₁.1
  have fT : {v : Pl ℚ | ¬∀ y ∈ F, ∀ i l, ‖pv v (y.val i l)‖ ≤ 1}.Finite :=
    eventually_cofinite.1 ((eventually_all_finset F).2 fun y _ => eventually_all.2 fun i => eventually_all.2 fun l => B.ae _)
  obtain ⟨M, M2, h1, h2⟩ := ((eventually_ge_atTop (2 * M₀)).and (((eventually_all_finset F).2 fun y _ => eventually_ge_atTop (-lnd y)).and
    ((eventually_all_finset fT.toFinset).2 fun v _ => (eventually_all_finset F).2 fun y _ => eventually_all.2 fun i => eventually_all.2 fun l =>
      eventually_ge_atTop ‖pv v (y.val i l)‖))).exists
  have M3 : M₀ ≤ M := by linarith
  refine ⟨S ∪ fT.toFinset, M, M₀ + C₁ + M + C₀, M1.trans M3, fun j t ht x₁ m₁ x₂ m₂ x₄ m₄ g z => ?_⟩
  have J := (adelicAnalysis_aux_three_holds ℚ (r + 1)).jF w (up r.le_succ t)
  have eL : lnd (g * (x₁ * (x₂ * (finitePlaceEmbedding w (up r.le_succ t) * x₄)))) = lnd g + (lnd x₁ + (lnd x₂ + (ordDet t⁻¹ * Real.log (q w) + lnd x₄))) := by
    simp only [logNormDet_mul₈]
    rw [logNormDet_finiteInclusion, ← GeneralLinearGroup.val_det_apply, det_up, GeneralLinearGroup.val_det_apply, norm_det, Real.log_zpow]
  have eI : glInfiniteComponent (x₁ * (x₂ * (finitePlaceEmbedding w (up r.le_succ t) * x₄))) = glInfiniteComponent x₁ * glInfiniteComponent x₄ := by simp only [map_mul, (hF _ m₂).1, J.1, one_mul]
  have eF (v) : gv v (x₁ * (x₂ * (finitePlaceEmbedding w (up r.le_succ t) * x₄))) = gv v x₂ * gv v (finitePlaceEmbedding w (up r.le_succ t)) := by
    simp only [map_mul, m₁.1 v id, m₄.1 v id, one_mul, mul_one]
  generalize x₁ * (x₂ * (finitePlaceEmbedding w (up r.le_succ t) * x₄)) = x at z eL eI eF
  obtain ⟨k, z⟩ := ite_ne_right_iff.1 z
  obtain ⟨s, l⟩ := h₀ _ z
  have vI (i) : pinf (lc g i) = ((glInfiniteComponent x₁).val *ᵥ ((glInfiniteComponent x₄).val *ᵥ (pinf ∘ lc (g * x)))) i := by
    rw [mulVec_mulVec, ← Units.val_mul, ← eI, lc_eq g x]
    exact RingHom.map_mulVec _ _ _ _
  have vF (v i) : pv v (lc g i) = ((gv v x₂ * gv v (finitePlaceEmbedding w (up r.le_succ t))).val *ᵥ (pv v ∘ lc (g * x))) i := by
    rw [← eF, lc_eq g x]
    exact RingHom.map_mulVec _ _ _ _
  have I := norm_mulVec_mulVec_bounds (W := pinf ∘ lc (g * x)) (near_inf n₁ m₁) (near_inf n₀ m₄) s.inf M1 (by field_simp)
  have vS (v) (hv : v ∈ S) (i) : pv v (lc g i) = pv v (lc (g * x) i) := by
    rw [vF, (hF _ m₂).2 v (Finset.mem_insert_of_mem hv), J.2.2 v fun e => hw (e ▸ hv), one_mul, Units.val_one, one_mulVec]
    rfl
  have vw (i) : ‖pv w (lc g i)‖ ≤ 1 := by
    have := ultra w
    rw [vF, (hF _ m₂).2 w (Finset.mem_insert_self ..), J.2.1, one_mul]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [up_l]; exact s.one w hw _
    · obtain ⟨-, -, ⟨K, hK⟩, -⟩ := Hl.grp w (r + 1) (2 * j) (lastColumnCongruence w (r + 1) (2 * j)) (by simp)
      have k' : (gv w (g * x))⁻¹ ∈ lastColumnCongruence w (r + 1) (2 * j) := by rw [← hK] at k ⊢; exact K.inv_mem k
      rw [up_c]
      refine mulVec_ultra zero_le_one i fun a => ?_
      have b := k'.2 a.castSucc (Fin.last r) rfl
      rw [Matrix.sub_apply, one_apply_ne (Fin.castSucc_ne_last _), sub_zero, mul_comm] at b
      refine (mul_le_mul_of_nonneg_right ((entry_le t ht.1 i a).trans ?_) (norm_nonneg _)).trans b
      rw [norm_det, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (one_le_q w) (by exact_mod_cast ht.2.2)
  have vo (v) (hv : v ∉ S) (b : ℝ) (b1 : 1 ≤ b) (hb : ∀ i l, ‖pv v (x₂.val i l)‖ ≤ b) (i) : ‖pv v (lc g i)‖ ≤ b := by
    by_cases e : v = w
    · exact e ▸ (vw i).trans b1
    · have := ultra v
      rw [vF, J.2.2 v e, mul_one]
      exact mulVec_ultra (zero_le_one.trans b1) i fun a => (mul_le_of_le_one_right (norm_nonneg _) (s.one v hv a)).trans (hb i a)
  have o (v) (hv : v ∉ S) (hT : v ∉ fT.toFinset) := vo v hv 1 le_rfl (not_not.1 (mt fT.mem_toFinset.2 hT) x₂ m₂)
  refine ⟨⟨fun i => vI i ▸ (I i).1.trans M2, vI _ ▸ ((I _).2 s.inf').trans (mul_le_mul_of_nonneg_right M2 (norm_nonneg _)), fun v i => ?_,
    fun v hv => o v (fun e => hv (Finset.mem_union_left _ e)) fun e => hv (Finset.mem_union_right _ e),
    fun v hv => vS v hv _ ▸ (s.fin' v hv).trans (mul_le_mul_of_nonneg_right M3 (norm_nonneg _))⟩, ?_⟩
  · by_cases hv : v ∈ S
    · exact vS v hv i ▸ (s.fin v i).trans M3
    · by_cases hT : v ∈ fT.toFinset
      exacts [vo v hv M (M1.trans M3) (h2 v hT x₂ m₂) i, (o v hv hT i).trans (M1.trans M3)]
  · have := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ ordDet t⁻¹ by exact_mod_cast ht.2.1) (Real.log_nonneg (one_le_q w))
    linarith [c₀ _ m₄, c₁ _ m₁, h1 _ m₂]

end Major
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
