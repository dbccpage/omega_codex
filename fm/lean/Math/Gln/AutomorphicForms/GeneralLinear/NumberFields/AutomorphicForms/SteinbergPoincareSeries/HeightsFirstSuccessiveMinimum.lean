import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.ProductsOverPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
namespace AdelicHeights

theorem uni_row {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) (x : Fin n → R) (j : Fin n) (hx : ∀ i < j, x i = 0) : (x ᵥ* y.val) j = x j := by
  rw [vecMul, dotProduct, Finset.sum_eq_single j]
  · simp [h j j le_rfl]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with e | e
    · rw [hx i e, zero_mul]
    · simp [h i j e.le, hi]
  · simp
theorem uni_col {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) (x : Fin n → R) (j : Fin n) (hx : ∀ i > j, x i = 0) : (y.val *ᵥ x) j = x j := by
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [h j j le_rfl]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with e | e
    · simp [h j i e.le, hi.symm]
    · rw [hx i e, mul_zero]
  · simp
theorem log_idele_inv (z : (Ad k)ˣ) : ln z⁻¹ = -ln z := by
  have h := (adelic_analysis_logarithm_statement k).mul
  have h1 := h 1 1
  have h2 := h z z⁻¹
  rw [mul_one] at h1; rw [mul_inv_cancel] at h2; linarith
theorem tri {ξ : Fin n → k} (h : ξ ≠ 0) {y : G k n} (t : Fin n → (Ad k)ˣ) (j : Fin n) (hy : Uni y) (hj : ξ j ≠ 0) :
    ((∀ i < j, ξ i = 0) → Real.exp (ln (t j)) ≤ ht (ra ξ ᵥ* (y * dg t).val)) ∧
      ((∀ i > j, ξ i = 0) → Real.exp (-ln (t j)) ≤ ht ((y * dg t).inv *ᵥ ra ξ)) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have := entry_le (primitive_vecMul (primitive_rationalVector h) (y * dg t).val_inv) (j := j) (z := id hj * t j) (by
      rw [Units.val_mul, ← vecMul_vecMul]
      refine (vecMul_diagonal _ _ _).trans ?_
      rw [uni_row hy _ _ fun i hi => by simp [ra, h0 i hi]]; rfl)
    rwa [(adelic_analysis_logarithm_statement k).mul, ln_principal_eq_zero, zero_add] at this
  · have M := reductionTheory_matrix_holds (Ad k) n
    have hy' : Uni y⁻¹ := ((M.zs 0).2.2 y ((M.z0 y).2.1.1 hy)).1
    have := entry_le (prim_mv (y * dg t)⁻¹ (primitive_rationalVector h)) (j := j) (z := (t j)⁻¹ * id hj) (by
      rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]
      refine (mulVec_diagonal _ _ _).trans ?_
      rw [uni_col hy' _ _ fun i hi => by simp [ra, h0 i hi]]; rfl)
    rwa [(adelic_analysis_logarithm_statement k).mul, ln_principal_eq_zero, add_zero, log_idele_inv] at this

open scoped Matrix.Norms.Operator in
theorem entry_op (M : Matrix (Fin n) (Fin n) (EE k)) (a b : Fin n) : ‖M a b‖ ≤ ‖M‖ := by
  rw [← coe_nnnorm, ← coe_nnnorm, linfty_opNNNorm_def, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun j => ‖M a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ a))

open scoped Matrix.Norms.Operator in
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries in
theorem height_vecMul_inv_le (g : G k n) {x : Fin n → Ad k} (h : Prim x) :
    ht (x ᵥ* g.inv) ≤ (n.factorial : ℝ) ^ Module.finrank ℚ k * hh g ^ Module.finrank ℚ k * ht x := by
  have s1 : ∀ v, 1 ≤ localMatrixSize v (gv v g) := fun v => le_max_left _ _
  have fs : PlaceProductCondition fun v => localMatrixSize v (gv v g) := by
    filter_upwards [ae_mat g.val, ae_mat g.inv] with v h1 h2
    exact max_eq_left (max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => h1 _ _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => h2 _ _))
  have n0 : ∀ a b, ‖pinf (g.inv a b)‖ ≤ 1 + nm (glInfiniteComponent g) := fun a b =>
    (entry_op (glInfiniteComponent g).inv a b).trans (by rw [nm, ← add_assoc]; exact le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg (glInfiniteComponent g).val)))
  have n1 : 0 ≤ 1 + nm (glInfiniteComponent g) := add_nonneg zero_le_one (add_nonneg (norm_nonneg (glInfiniteComponent g).val) (norm_nonneg (glInfiniteComponent g).inv))
  refine (ht_le (primitive_vecMul h g.inv_val) (fs.mul h) (a := fun w => n.factorial * (1 + nm (glInfiniteComponent g)) * ‖pw w ∘ x‖) (fun w => ?_) fun v => ?_).trans ?_
  · rw [map_comp_vecMul]; exact norm_vecMul_le_factorial_mul _ n1 fun a b => (norm_infinitePlace_le_norm_infinitePart w _).trans (n0 a b)
  · rw [map_comp_vecMul]
    exact norm_vecMul_le_of_isUltrametric _ (zero_le_one.trans (s1 v)) fun a b => le_max_of_le_right (le_max_of_le_right
      (norm_le_pi_norm (fun p : Fin n × Fin n => (gv v g).inv p.1 p.2) (a, b)))
  · rw [P_mul (fun _ => _) _ fs h, P_const, hh, mul_pow, mul_pow, mul_assoc (_ ^ _)]
    refine mul_le_mul_of_nonneg_right ?_ (ht_nonneg x)
    gcongr
    exact le_self_pow₀ (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) s1) Module.finrank_pos.ne'

theorem dot {x z : Fin n → Ad k} (hx : Prim x) (hz : Prim z) {u : (Ad k)ˣ} (e : x ⬝ᵥ z = u.val) :
    Real.exp (ln u) ≤ (n.factorial : ℝ) ^ Module.finrank ℚ k * ht x * ht z := by
  rw [← P_unit]
  refine (P_le (fs_unit u) ((PlaceProductCondition.one.mul hx).mul hz) (a' := fun w => n.factorial * ‖pw w ∘ x‖ * ‖pw w ∘ z‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun w => ?_) fun v => ?_).trans_eq ?_
  · rw [← e, RingHom.map_dotProduct, mul_assoc]; exact dot_le _ _
  · rw [← e, RingHom.map_dotProduct, one_mul]; exact dot_le' _ _
  · rw [P_mul _ _ (PlaceProductCondition.one.mul hx) hz, P_mul (fun _ => _) _ PlaceProductCondition.one hx, P_const, finprod_one, mul_one]; rfl

theorem cramer (g : G k (n + 1)) :
    ht (lastColumn g) ≤ ((n + 1).factorial : ℝ) ^ Module.finrank ℚ k * Real.exp (-lnd g) * ∏ i : Fin n, ht (g.val i.castSucc) := by
  obtain ⟨h1, h2⟩ := smul (GeneralLinearGroup.det g) (prim_lastColumn g)
  have fs : ∀ i : Fin n, PlaceProductCondition fun v => ‖pv v ∘ g.val i.castSucc‖ := fun i => prim_row g _
  have := ht_le h1 (PlaceProductCondition.one.mul (PlaceProductCondition.prod fs)) (a := fun w => (n + 1).factorial * ∏ i : Fin n, ‖pw w ∘ g.val i.castSucc‖)
    (fun w => cramer_le _ g (by positivity) fun A u h => by simpa using Arcs.AdelicMatrixHeights.det_le (A := A) (u := u) (w := 1) (by simpa using h))
    fun v => cramer_le _ g zero_le_one fun A u h => by simpa using Arcs.AdelicMatrixHeights.det_le' (A := A) (u := u) (w := 1) (by simpa using h)
  rw [h2, P_mul (fun _ => _) _ PlaceProductCondition.one (PlaceProductCondition.prod fs), P_const, finprod_one, mul_one, P_prod _ fs] at this
  rw [Real.exp_neg, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact this

theorem height_le [AdeleTopologyProperties k] (hn : 1 ≤ n) (g : G k (n + 1)) (h0 : lnd g ≤ 0) (h : Thick g (Real.exp (lnd g / n))) : Grand.Cusp.height g ≤ Real.exp (-lnd g) := by
  have d0 : 0 < Module.finrank ℚ k := Module.finrank_pos
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s : Real.exp (lnd g / n / Module.finrank ℚ k) ≤ Grand.Cusp.shortest g := by
    refine Grand.Cusp.le_shortest fun ξ r hξ hr => ?_
    have r0 := Grand.Cusp.nonneg_of_cube (hr 0)
    have := (h ⟨ξ, hξ⟩).trans (le (T := ∅) (c := 1) (primitive_vecMul (primitive_rationalVector hξ) g.val_inv) r0 (fun i => (hr i).1) fun v => by
      rw [if_neg (Finset.notMem_empty v)]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hr i).2 v)
    rw [Finset.prod_empty, mul_one] at this
    refine le_of_pow_le_pow_left₀ d0.ne' r0 (le_trans (le_of_eq ?_) this)
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  refine max_le (Real.one_le_exp (by linarith)) ?_
  have e : Grand.Cusp.detRoot g = Real.exp (lnd g * (Module.finrank ℚ k : ℝ)⁻¹) := by
    rw [Real.exp_mul, lnd, ← inorm_eq]; rfl
  rw [e]
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le s _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have : lnd g * (Module.finrank ℚ k : ℝ)⁻¹ - (n + 1 : ℕ) * (lnd g / n / Module.finrank ℚ k) = -lnd g / (n * Module.finrank ℚ k) := by
    push_cast; field_simp; ring
  rw [this]
  exact div_le_self (by linarith) (one_le_mul_of_one_le_of_one_le n1 d1)

theorem fin_place {x : Fin (n + 1) → Ad k} (h : Prim x) (v : Pl k) (y : AdicGeneralLinear v (n + 1)) {c : ℝ} (hc : ∀ a b, ‖y.val a b‖ ≤ c) :
    ht (x ᵥ* (finitePlaceEmbedding v y).val) ≤ c * ht x ∧ ht ((finitePlaceEmbedding v y).val *ᵥ x) ≤ c * ht x := by
  have c0 := (norm_nonneg _).trans (hc 0 0)
  obtain ⟨-, h1, h2⟩ := (adelicAnalysis_aux_three_holds k (n + 1)).jF v y
  have h1' : (finitePlaceEmbedding v y).val.map (pv v) = y.val := congrArg Units.val h1
  have h2' : ∀ u ≠ v, (finitePlaceEmbedding v y).val.map (pv u) = 1 := fun u hu => congrArg Units.val (h2 u hu)
  refine ⟨one_place h (finitePlaceEmbedding v y).val_inv v c0 (map_infinitePlace_localEmbedding v y) h2' (h1' ▸ hc), ?_⟩
  rw [← vecMul_transpose]
  refine one_place h (tr_inv _) v c0 (fun w => ?_) (fun u hu => ?_) fun a b => ?_
  · rw [transpose_map, map_infinitePlace_localEmbedding, transpose_one]
  · rw [transpose_map, h2' u hu, transpose_one]
  · rw [transpose_map, h1']; exact hc b a
end AdelicHeights

open AdelicHeights in
theorem s_ht (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_ht k where
  prim n g := ⟨fun ξ h => ⟨primitive_vecMul (primitive_rationalVector h) g.val_inv, height_rationalVector_vecMul_pos h g.val_inv, prim_mv g (primitive_rationalVector h), by
    rw [← vecMul_transpose]; exact height_rationalVector_vecMul_pos h (tr_inv g)⟩, fun h => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 h
    rw [lastRow_def]; exact prim_row g _⟩
  mono _ _ _ _ _ _ _ hx hz _ _ ha hb := mono hx hz ha hb
  le _ _ _ _ _ hx hC ha hb := le hx hC ha hb
  smul z := ⟨⟨by simp only [Prim, pi_norm_const]; exact fs_unit z, by simp only [ht, pi_norm_const]; exact P_unit z⟩, fun _ _ h => smul z h⟩
  main n hn := by
    refine ⟨((n + 1).factorial : ℝ) ^ Module.finrank ℚ k, by positivity, fun g ξ h => ⟨?_, fun c hc => ?_, ?_, fun v x c hc => ?_, fun h' => ?_,
      cramer g, height_le hn g⟩⟩
    · rintro y t j hy rfl hj
      exact tri h t j hy hj
    · have e : ra (c • ξ) = (AdelicHeights.id hc).val • ra ξ := funext fun i => map_mul (algebraMap k (Ad k)) c (ξ i)
      rw [e, mulVec_smul]
      simpa [ln_principal_eq_zero] using (smul (AdelicHeights.id hc) (prim_mv g⁻¹ (primitive_rationalVector h))).2
    · have := height_vecMul_inv_le g (primitive_vecMul (primitive_rationalVector h) g.val_inv)
      rw [vecMul_vecMul, g.val_inv, vecMul_one] at this
      exact (one_le_height_rationalVector h).trans this
    · rw [Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← mulVec_mulVec]
      exact ⟨(fin_place (primitive_vecMul (primitive_rationalVector h) g.val_inv) v x hc).1, (fin_place (prim_mv g (primitive_rationalVector h)) v x hc).2⟩
    · have := dot (primitive_vecMul (primitive_rationalVector h) g.val_inv) (prim_lastColumn g) (u := AdelicHeights.id h') (by
        change ((ra ξ ᵥ* g.val) ᵥ* g.inv) (Fin.last n) = _
        rw [vecMul_vecMul, g.val_inv, vecMul_one]; rfl)
      rwa [ln_principal_eq_zero, Real.exp_zero] at this

end GeneralLinearForms.Steinberg
