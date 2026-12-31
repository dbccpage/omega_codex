import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CuspMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg.Cusp
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v w : Pl k}
theorem localComponent_mul_localEmbedding (g : G k n) (x : AdicGeneralLinear v n) : gv v (g * finitePlaceEmbedding v x) = gv v g * x := by rw [map_mul, ((adelicAnalysis_aux_three_holds k n).jF v x).2.1]
theorem gv_mul_jFin_of_ne (h : w ≠ v) (g : G k n) (x : AdicGeneralLinear v n) : gv w (g * finitePlaceEmbedding v x) = gv w g := by
  rw [map_mul, ((adelicAnalysis_aux_three_holds k n).jF v x).2.2 w h, mul_one]
theorem infiniteComponent_mul_localEmbedding (g : G k n) (x : AdicGeneralLinear v n) : glInfiniteComponent (g * finitePlaceEmbedding v x) = glInfiniteComponent g := by rw [map_mul, ((adelicAnalysis_aux_three_holds k n).jF v x).1, mul_one]
theorem j_conj (P : G k n) (x : AdicGeneralLinear v n) : finitePlaceEmbedding v x * P = P * finitePlaceEmbedding v ((gv v P)⁻¹ * x * gv v P) := by
  have C := (adelicAnalysis_aux_three_holds k n).jF v x
  refine (adelicAnalysis_aux_three_holds k n).ext _ _ (by rw [infiniteComponent_mul_localEmbedding, map_mul, C.1, one_mul]) fun w => ?_
  by_cases h : w = v
  · subst h; rw [localComponent_mul_localEmbedding, map_mul, C.2.1]; group
  · rw [gv_mul_jFin_of_ne h, map_mul, C.2.2 w h, one_mul]
theorem pv_vecMul₂ (ξ : Fin n → Ad k) (g : G k n) (j) : pv v ((ξ ᵥ* g.val) j) = ((pv v ∘ ξ) ᵥ* (gv v g).val) j := RingHom.map_vecMul ..
theorem rationalVector_vecMul₂ (c : Fin n → k) (γ : GL (Fin n) k) : ra (c ᵥ* γ.val) = ra c ᵥ* (rat γ : G k n).val :=
  funext fun _ => RingHom.map_vecMul ..
theorem localComponent_blockEmbedding_succ (a : G k n) : gv v (up n.le_succ a) = up n.le_succ (gv v a) := ((reductionTheory_matrix_holds _ (n + 1)).map _ (pv v)).2.1 n _ a
theorem logNormDet_mul_eq_add (g h : G k n) : lnd (g * h) = lnd g + lnd h := (reduction_theory_aux_two k n).lnd.2.1 g h
theorem logDet_mul_jFin (g : G k n) (x : AdicGeneralLinear v n) : lnd (g * finitePlaceEmbedding v x) = lnd g + Real.log ‖x.val.det‖ := by
  rw [logNormDet_mul_eq_add, GeneralLinearForms.Proofs₂.BandIdentityComparison.logDet_localEmbed_eq_log_norm_det adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement]
theorem norm_det_of_mem_maximalCompact₇ {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : ‖x.val.det‖ = 1 := GeneralLinearForms.Proofs₂.CayleyDeterminantNorm.norm_det_eq_one_of_mem_maximalCompact₅ h
theorem logNormDet_mul_maximalCompact (g : G k n) {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : lnd (g * finitePlaceEmbedding v x) = lnd g := by rw [logDet_mul_jFin, norm_det_of_mem_maximalCompact₇ h, Real.log_one, add_zero]
theorem lq (v : Pl k) : Real.log 2 ≤ Real.log (q v) := Real.log_le_log two_pos (q2 v)
theorem lq0 (v : Pl k) : 0 < Real.log (q v) := (Real.log_pos one_lt_two).trans_le (lq v)
theorem nrm_pow {ϖ} (h : Unif v ϖ) (i : ℕ) : ‖(ϖ ^ i).val‖ = Real.exp (-(i * Real.log (q v))) := by
  rw [Units.val_pow_eq_pow_val, norm_pow, nrm_unif h, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (two_pos.trans_le (q2 v)), inv_pow]
theorem logNormDet_mul_diagonal {ϖ} (h : Unif v ϖ) (g : G k (n + 1)) (i : ℕ) : lnd (g * finitePlaceEmbedding v (D n (ϖ ^ i))) = lnd g - n * (i * Real.log (q v)) := by
  rw [logDet_mul_jFin, D_det, norm_pow, nrm_pow h, Real.log_pow, Real.log_exp]; ring
theorem bd_D {ϖ} (h : Unif v ϖ) (i : ℕ) : Bd 1 (D n (ϖ ^ i)) ∧ Bd (Real.exp (i * Real.log (q v))) (D n (ϖ ^ i))⁻¹ := by
  have : 0 ≤ i * Real.log (q v) := mul_nonneg i.cast_nonneg (lq0 v).le
  refine ⟨.D le_rfl (by rw [nrm_pow h, Real.exp_le_one_iff]; linarith), ?_⟩
  rw [D_inv]
  exact .D (Real.one_le_exp this) (by rw [Units.val_inv_eq_inv_val, norm_inv, nrm_pow h, Real.exp_neg, inv_inv])
theorem sq_pow (v : Pl k) (i : ℕ) : √(q v) ^ i = Real.exp (i * Real.log (q v) / 2) := by
  rw [mul_div_assoc, Real.exp_nat_mul, ← Real.log_sqrt (two_pos.trans_le (q2 v)).le,
    Real.exp_log (Real.sqrt_pos.2 (two_pos.trans_le (q2 v)))]

theorem ht_le (H : St_ht k) (hn : 1 ≤ n) (g : G k (n + 1)) {x : AdicGeneralLinear v (n + 1)} {c : ℝ} (hx : Bd c x⁻¹) {ξ : Fin (n + 1) → k} (h0 : ξ ≠ 0) :
    ht (ra ξ ᵥ* g.val) ≤ c * ht (ra ξ ᵥ* (g * finitePlaceEmbedding v x).val) := by
  obtain ⟨C, -, h⟩ := H.main n hn
  have := ((h (g * finitePlaceEmbedding v x) ξ h0).2.2.2.1 v x⁻¹ c hx).1
  rwa [map_inv, mul_inv_cancel_right] at this
theorem thick_j (H : St_ht k) (hn : 1 ≤ n) {g : G k (n + 1)} {x : AdicGeneralLinear v (n + 1)} {c a b : ℝ} (hx : Bd (Real.exp c) x⁻¹)
    (h : Thick g (Real.exp a)) (e : b + c ≤ a) : Thick (g * finitePlaceEmbedding v x) (Real.exp b) := fun ξ => by
  have := (Real.exp_le_exp.2 e).trans ((h ξ).trans (ht_le H hn g hx ξ.2))
  rw [Real.exp_add, mul_comm] at this
  exact le_of_mul_le_mul_left this (Real.exp_pos c)
theorem lastColumn_rat (γ : GL (Fin (n + 1)) k) (g : G k (n + 1)) : lastColumn (rat γ⁻¹ * g) = g.inv *ᵥ ra fun i => γ.val i (Fin.last n) := by
  ext1 i
  show ((rat γ⁻¹ * g)⁻¹).val i _ = _
  rw [map_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_apply]
  rfl
theorem col_ne (γ : GL (Fin (n + 1)) k) : (fun i => γ.val i (Fin.last n)) ≠ 0 := fun h => by
  have := congrFun₂ γ.inv_mul (Fin.last n) (Fin.last n)
  simp [mul_apply, congrFun h] at this
theorem ht_lastColumn_mul_jFin_le (H : St_ht k) (hn : 1 ≤ n) (g : G k (n + 1)) {x : AdicGeneralLinear v (n + 1)} (hx : x ∈ KO v (n + 1)) :
    ht (lastColumn (g * finitePlaceEmbedding v x)) ≤ ht (lastColumn g) := by
  obtain ⟨C, -, h⟩ := H.main n hn
  have := ((h g⁻¹ _ (col_ne 1)).2.2.2.1 v x⁻¹ 1 (Bd.bounded_entries_of_mem_integral (inv_mem hx))).2
  have e (g : G k (n + 1)) := lastColumn_rat 1 g
  simp only [inv_one, map_one, one_mul] at e
  rw [one_mul, map_inv, ← _root_.mul_inv_rev] at this
  rw [e, e]; exact this
theorem lastColumn_up (a : G k n) (g : G k (n + 1)) : lastColumn (up n.le_succ a * g) = lastColumn g := by
  ext1 i
  show ((up n.le_succ a * g)⁻¹).val i _ = (g⁻¹).val i _
  rw [_root_.mul_inv_rev, ← map_inv, Units.val_mul, mul_apply]
  simp only [up_col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
theorem lastColumn_D {g : G k (n + 1)} (h : FirstColumnOnLastAxis (gv v g)) (t) : lastColumn (g * finitePlaceEmbedding v (D n t)) = lastColumn g := by
  ext1 i
  refine (adelic_analysis_basis_statement k).ext _ _ ?_ fun w => ?_
  · show ((glInfiniteComponent (g * finitePlaceEmbedding v (D n t)))⁻¹).val i _ = ((glInfiniteComponent g)⁻¹).val i _
    rw [infiniteComponent_mul_localEmbedding]
  · show ((gv w (g * finitePlaceEmbedding v (D n t)))⁻¹).val i _ = ((gv w g)⁻¹).val i _
    by_cases e : w = v
    · subst e
      rw [localComponent_mul_localEmbedding, _root_.mul_inv_rev, D_inv, Units.val_mul, D_val, diagonal_mul]
      split_ifs with e
      · rw [one_mul]
      · rw [h.inv e, mul_zero]
    · rw [gv_mul_jFin_of_ne e]

variable {S : Finset (Pl k)} {a : Sys k} {V : G k (n + 1) → ℂ}
theorem three (R : St_ready k) (hV : Series S a V) (hv : v ∉ S) {ϖ} (hϖ : Unif v ϖ) : ∃ (c : ℂ) (x : ℝ), 1 ≤ ‖c‖ ∧
    ∀ g, lnd g ≤ x → Ready v g → ‖V (g * finitePlaceEmbedding v (D n ϖ)) - c * V g‖ ≤ Real.exp (lnd g) := by
  obtain ⟨x, h⟩ := R n S a V hV v hv ϖ hϖ
  refine ⟨√(q v) ^ (n * (n + 1 - n)) * (a v).esymm n, x, ?_, fun g h1 h2 => ?_⟩
  · obtain ⟨e, h1⟩ := hV.unit.2 v hv
    have : ‖(a v).prod‖ = 1 := Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) _ (fun x y hx hy => by rw [norm_mul, hx, hy, mul_one]) norm_one h1
    rw [norm_mul, ← e, GeneralLinearForms.Proofs₂.BandIdentityComparison.esymm_card, this, mul_one, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact one_le_pow₀ (Real.one_le_sqrt.2 (one_le_two.trans (q2 v)))
  · have := h g h1 h2 n le_rfl
    have F : Fix v ((finitePlaceEmbedding v).comp (low v)) (KO v n) V := fun x hx g => by
      rw [MonoidHom.comp_apply]; exact hV.v1.2.2.1 v hv _ (lowerBlock_mem_maximalCompact hx) g
    rw [hecke_scalar_apply _ _ F, MonoidHom.comp_apply] at this
    exact this

theorem exists_localEmbedding_partialScalar_eq (i : ℕ) (t : (v.adicCompletion k)ˣ) : ∃ z : (Ad k)ˣ, (finitePlaceEmbedding v (blockScalarDiagonal i t) : G k n) = blockScalarDiagonal i z ∧ ln z = Real.log ‖t.val‖ := by
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1), ?_, ?_⟩
  · ext a b : 2
    by_cases e : a = b
    · subst e
      by_cases h : a.val < i <;> simp [finitePlaceEmbedding, emb, blockScalarDiagonal, h]
    · simp [finitePlaceEmbedding, emb, blockScalarDiagonal, e]
  · have := logDet_mul_jFin (1 : G k 1) (blockScalarDiagonal 1 t)
    rwa [one_mul, det_partialScalar₂ le_rfl, pow_one, ← map_one rat, (reduction_theory_aux_two k 1).lnd.2.2, zero_add] at this
theorem logIdeleNorm_one : ln (1 : (Ad k)ˣ) = 0 := by
  have := (adelic_analysis_logarithm_statement k).mul 1 1
  rw [mul_one] at this; linarith
theorem gr (H : St_ht k) (hn : 1 ≤ n) {ϖ} (hϖ : Unif v ϖ) (r : ℕ) {y g : G k (n + 1)} (hy : Uni y) (e : g = y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r))) :
    lnd g = -(n * (r * Real.log (q v))) ∧ Thick g (Real.exp (-(r * Real.log (q v)))) ∧ ‖lastRow₄ (gv v g)‖ ≤ 1 ∧
    ∀ ξ : Fin (n + 1) → k, ξ ≠ 0 → ξ (Fin.last n) = 0 → Real.exp (r * Real.log (q v)) ≤ ht (g.inv *ᵥ ra ξ) := by
  have M := reductionTheory_matrix_holds (Ad k) (n + 1)
  obtain ⟨C, -, h⟩ := H.main n hn
  obtain ⟨z, ez, hz⟩ := exists_localEmbedding_partialScalar_eq (n := n + 1) n (ϖ ^ r)
  rw [nrm_pow hϖ, Real.log_exp] at hz
  have e' := e
  rw [ez, M.dg.2.2.1] at e'
  have p : 0 ≤ r * Real.log (q v) := mul_nonneg r.cast_nonneg (lq0 v).le
  have ne {ξ : Fin (n + 1) → k} (h0 : ξ ≠ 0) : (Finset.univ.filter fun j => ξ j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    exact ⟨j, by simpa using hj⟩
  refine ⟨?_, fun ξ => ?_, ?_, fun ξ h0 hl => ?_⟩
  · rw [e, logDet_mul_jFin, det_partialScalar₂ n.le_succ, norm_pow, nrm_pow hϖ, Real.log_pow, Real.log_exp, lnd, (M.z0 y).2.2.2.2.2.2 hy, logIdeleNorm_one]; ring
  · obtain ⟨j, hj, hm⟩ := Finset.exists_min_image _ id (ne ξ.2)
    refine le_trans (Real.exp_le_exp.2 ?_) (((h g ξ.1 ξ.2).1 y _ j hy e' (by simpa using hj)).1 fun i hi => ?_)
    · split_ifs
      · exact hz.ge
      · rw [logIdeleNorm_one]; linarith
    · by_contra c; exact hi.not_ge (hm i (by simpa using c))
  · rw [e, localComponent_mul_localEmbedding]
    refine Bd.norm_lastRow_mul_le_one (fun a b => ?_) ?_
    · have : ‖(ϖ ^ r).val‖ ≤ 1 := by rw [nrm_pow hϖ, Real.exp_le_one_iff]; linarith
      simp only [blockScalarDiagonal, diagonal_apply]; split_ifs <;> first | exact this | simp
    · rw [lastRow_eq_val_last, pi_norm_le_iff_of_nonneg zero_le_one]
      intro b
      show ‖pv v (y.val _ b)‖ ≤ 1
      rw [hy _ b (Fin.le_last b)]; split_ifs <;> simp
  · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image _ id (ne h0)
    have hj' : ξ j ≠ 0 := by simpa using hj
    refine le_trans (Real.exp_le_exp.2 ?_) (((h g ξ h0).1 y _ j hy e' hj').2 fun i hi => ?_)
    · have : j.val < n := Fin.val_lt_last fun c => hj' (c ▸ hl)
      simp [this, hz]
    · by_contra c; exact hi.not_ge (hm i (by simpa using c))
theorem big (v : Pl k) (x : ℝ) : ∀ᶠ r : ℕ in atTop, x ≤ r * Real.log (q v) :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (lq0 v)).eventually_ge_atTop x
theorem big' (v : Pl k) (C : ℝ) : ∀ᶠ r : ℕ in atTop, C < Real.exp (r * Real.log (q v) / 2) :=
  (big v (2 * C)).mono fun r h => by linarith [Real.add_one_le_exp (r * Real.log (q v) / 2)]
theorem delta_pos_and_le_one_div_eight (hn : 1 ≤ n) : 0 < dl n ∧ n * (n * dl n) = 1 / 8 ∧ n * dl n ≤ 1 / 8 ∧ dl n ≤ 1 / 8 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < dl n := by unfold dl; positivity
  have h1 : n * (n * dl n) = 1 / 8 := by unfold dl; field_simp
  have h2 : n * dl n ≤ 1 / 8 := by nlinarith [mul_nonneg (sub_nonneg.2 this) (mul_pos (one_pos.trans_le this) h0).le]
  exact ⟨h0, h1, h2, by nlinarith⟩

end GeneralLinearForms.Steinberg.Cusp
