import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHeight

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

def pw (w : InfinitePlace k) : Ad k →+* w.Completion := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
def P (a : InfinitePlace k → ℝ) (b : Pl k → ℝ) : ℝ := (∏ w, a w ^ w.mult) * ∏ᶠ v, b v
def PlaceProductCondition (b : Pl k → ℝ) : Prop := ∀ᶠ v in cofinite, b v = 1
theorem ht_eq (x : Fin n → Ad k) : ht x = P (fun w => ‖pw w ∘ x‖) fun v => ‖pv v ∘ x‖ := rfl
theorem prim_iff (x : Fin n → Ad k) : Prim x ↔ PlaceProductCondition fun v => ‖pv v ∘ x‖ := Iff.rfl
theorem PlaceProductCondition.fin {b : Pl k → ℝ} (h : PlaceProductCondition b) : Function.HasFiniteMulSupport b := h
theorem PlaceProductCondition.mul {b b' : Pl k → ℝ} (h : PlaceProductCondition b) (h' : PlaceProductCondition b') : PlaceProductCondition fun v => b v * b' v := by
  filter_upwards [h, h'] with v e e'; rw [e, e', mul_one]
theorem PlaceProductCondition.one : PlaceProductCondition fun _ : Pl k => 1 := Eventually.of_forall fun _ => rfl
theorem PlaceProductCondition.ite (T : Finset (Pl k)) (c : Pl k → ℝ) : PlaceProductCondition fun v => if v ∈ T then c v else 1 := by
  filter_upwards [T.eventually_cofinite_notMem] with v hv; rw [if_neg hv]
theorem PlaceProductCondition.prod {ι : Type} [Fintype ι] {b : ι → Pl k → ℝ} (h : ∀ i, PlaceProductCondition (b i)) : PlaceProductCondition fun v => ∏ i, b i v := by
  filter_upwards [eventually_all.2 h] with v hv; simp [hv]
theorem P_mul (a a' : InfinitePlace k → ℝ) {b b' : Pl k → ℝ} (h : PlaceProductCondition b) (h' : PlaceProductCondition b') :
    P (fun w => a w * a' w) (fun v => b v * b' v) = P a b * P a' b' := by
  simp only [P, mul_pow, Finset.prod_mul_distrib]; rw [finprod_mul_distrib h.fin h'.fin]; ring
theorem P_prod {ι : Type} [Fintype ι] (a : ι → InfinitePlace k → ℝ) {b : ι → Pl k → ℝ} (h : ∀ i, PlaceProductCondition (b i)) :
    P (fun w => ∏ i, a i w) (fun v => ∏ i, b i v) = ∏ i, P (a i) (b i) := by
  simp only [P, ← Finset.prod_pow, Finset.prod_mul_distrib]
  rw [finprod_prod_comm _ (fun v i => b i v) fun i _ => (h i).fin, Finset.prod_comm]
theorem P_const (C : ℝ) (b : Pl k → ℝ) : P (fun _ => C) b = C ^ Module.finrank ℚ k * ∏ᶠ v, b v := by
  rw [P, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
theorem P_ite (C : ℝ) (T : Finset (Pl k)) (c : Pl k → ℝ) :
    P (fun _ => C) (fun v => if v ∈ T then c v else 1) = C ^ Module.finrank ℚ k * ∏ v ∈ T, c v := by
  rw [P_const, finprod_eq_prod_of_mulSupport_subset (s := T)]
  · congr 1; exact Finset.prod_congr rfl fun v hv => if_pos hv
  · intro v hv; by_contra h; exact hv (if_neg h)
theorem P_le {a a' : InfinitePlace k → ℝ} {b b' : Pl k → ℝ} (h : PlaceProductCondition b) (h' : PlaceProductCondition b') (ha : ∀ w, 0 ≤ a w) (hb : ∀ v, 0 ≤ b v)
    (ha' : ∀ w, a w ≤ a' w) (hb' : ∀ v, b v ≤ b' v) : P a b ≤ P a' b' :=
  mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (ha w) _) fun w _ => pow_le_pow_left₀ (ha w) (ha' w) _)
    (finprod_le_finprod₀ h.fin hb h'.fin hb') (finprod_nonneg hb) (Finset.prod_nonneg fun w _ => pow_nonneg ((ha w).trans (ha' w)) _)
theorem ht_le {x : Fin n → Ad k} {a : InfinitePlace k → ℝ} {b : Pl k → ℝ} (h : Prim x) (h' : PlaceProductCondition b)
    (ha : ∀ w, ‖pw w ∘ x‖ ≤ a w) (hb : ∀ v, ‖pv v ∘ x‖ ≤ b v) : ht x ≤ P a b :=
  P_le h h' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha hb
theorem ht_nonneg (x : Fin n → Ad k) : 0 ≤ ht x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (finprod_nonneg fun _ => norm_nonneg _)
theorem norm_infinitePlace_le_norm_infinitePart (w : InfinitePlace k) (x : Ad k) : ‖pw w x‖ ≤ ‖pinf x‖ :=
  (GaussianFoundations.Ideles.normAtPlace_arch w x).symm.le.trans (GaussianFoundations.Ideles.normAtPlace_le w _)

section
variable {K : Type} [NormedField K]
theorem dot_le (x z : Fin n → K) : ‖x ⬝ᵥ z‖ ≤ n.factorial * (‖x‖ * ‖z‖) := by
  refine (norm_sum_le_of_le _ (n := fun _ => ‖x‖ * ‖z‖) fun i _ => ?_).trans ?_
  · rw [norm_mul]; gcongr <;> apply norm_le_pi_norm
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr; exact Nat.self_le_factorial n
theorem dot_le' [IsUltrametricDist K] (x z : Fin n → K) : ‖x ⬝ᵥ z‖ ≤ ‖x‖ * ‖z‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; gcongr <;> apply norm_le_pi_norm
theorem norm_vecMul_le_factorial_mul (x : Fin n → K) {M : Matrix (Fin n) (Fin m) K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, ‖M a b‖ ≤ c) : ‖x ᵥ* M‖ ≤ n.factorial * c * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (dot_le x _).trans ?_
  rw [mul_assoc, mul_comm c]
  gcongr
  exact (pi_norm_le_iff_of_nonneg hc).2 fun i => h i j
theorem norm_vecMul_le_of_isUltrametric [IsUltrametricDist K] (x : Fin n → K) {M : Matrix (Fin n) (Fin m) K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, ‖M a b‖ ≤ c) :
    ‖x ᵥ* M‖ ≤ c * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (dot_le' x _).trans ?_
  rw [mul_comm c]
  gcongr
  exact (pi_norm_le_iff_of_nonneg hc).2 fun i => h i j
theorem map_comp_vecMul {R : Type} [CommRing R] (f : R →+* K) (x : Fin n → R) (M : Matrix (Fin n) (Fin m) R) : f ∘ (x ᵥ* M) = (f ∘ x) ᵥ* M.map f :=
  funext fun j => RingHom.map_vecMul f M x j
theorem map_smul' {R : Type} [CommRing R] (f : R →+* K) (z : R) (x : Fin n → R) : ‖f ∘ (z • x)‖ = ‖f z‖ * ‖f ∘ x‖ := by
  rw [← norm_smul]; congr 1; ext i; simp
theorem norm_map_rationalVector_vecMul_pos (f : Ad k →+* K) {ξ : Fin n → k} (h : ξ ≠ 0) {M M' : Matrix (Fin n) (Fin n) (Ad k)} (e : M * M' = 1) : 0 < ‖f ∘ (ra ξ ᵥ* M)‖ := by
  refine norm_pos_iff.2 fun h0 => h (funext fun i => ?_)
  have : f ∘ ra ξ = 0 := by rw [← vecMul_one (ra ξ), ← e, ← vecMul_vecMul, map_comp_vecMul, h0, zero_vecMul]
  exact (map_eq_zero (f.comp (algebraMap k (Ad k)))).1 (congrFun this i)
theorem cramer_le (f : Ad k →+* K) (g : G k (n + 1)) {N : ℝ} (hN : 0 ≤ N) (hd : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (u : _ → ℝ), (∀ i j, ‖A i j‖ ≤ u i) →
    ‖A.det‖ ≤ N * ∏ i, u i) : ‖f ∘ (g.val.det • lastColumn g)‖ ≤ N * ∏ i : Fin n, ‖f ∘ g.val i.castSucc‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have e : g.val.det • g.inv = g.val.adjugate := by
    rw [← mul_one g.val.adjugate, ← g.val_inv, ← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul]
  have e' : (g.val.det • lastColumn g) j = (g.val.updateRow (Fin.last n) (Pi.single j 1)).det := by
    rw [← adjugate_apply, ← e]; rfl
  rw [Function.comp_apply, e', f.map_det]
  refine (hd _ (Fin.lastCases 1 fun i => ‖f ∘ g.val i.castSucc‖) fun a b => ?_).trans (by rw [Fin.prod_univ_castSucc]; simp)
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp only [RingHom.mapMatrix_apply, map_apply, updateRow_self, Fin.lastCases_last, Pi.single_apply]
    split_ifs <;> simp
  · simp only [RingHom.mapMatrix_apply, map_apply, updateRow_ne (Fin.castSucc_ne_last a), Fin.lastCases_castSucc]
    exact norm_le_pi_norm (f ∘ g.val a.castSucc) b
end

theorem ae_mat (M : Matrix (Fin n) (Fin m) (Ad k)) : ∀ᶠ v in cofinite, ∀ a b, ‖M.map (pv v) a b‖ ≤ 1 :=
  eventually_all.2 fun a => eventually_all.2 fun b => (adelic_analysis_basis_statement k).ae (M a b)
theorem primitive_vecMul {x : Fin n → Ad k} (h : Prim x) {M M' : Matrix (Fin n) (Fin n) (Ad k)} (e : M * M' = 1) : Prim (x ᵥ* M) := by
  filter_upwards [(prim_iff _).1 h, ae_mat M, ae_mat M'] with v h h1 h2
  change ‖pv v ∘ (x ᵥ* M)‖ = 1
  refine le_antisymm ?_ ?_
  · rw [map_comp_vecMul]; simpa [h] using norm_vecMul_le_of_isUltrametric (pv v ∘ x) zero_le_one h1
  · have := norm_vecMul_le_of_isUltrametric (pv v ∘ (x ᵥ* M)) zero_le_one h2
    rwa [← map_comp_vecMul, vecMul_vecMul, e, vecMul_one, h, one_mul] at this
theorem fs_unit (z : (Ad k)ˣ) : PlaceProductCondition fun v => ‖pv v z.val‖ := by
  filter_upwards [(adelic_analysis_basis_statement k).ae z.val, (adelic_analysis_basis_statement k).ae z.inv] with v h h'
  have : ‖pv v z.val‖ * ‖pv v z.inv‖ = 1 := by rw [← norm_mul, ← map_mul, z.val_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v z.val)]
theorem inorm_eq (z : (Ad k)ˣ) : GaussianFoundations.Ideles.inorm z = Real.exp (ln z) := by
  rw [← Real.exp_log (GaussianFoundations.Ideles.inorm_pos z), GaussianFoundations.Ideles.inorm_eq]; rfl
theorem P_unit (z : (Ad k)ˣ) : P (fun w => ‖pw w z.val‖) (fun v => ‖pv v z.val‖) = Real.exp (ln z) := inorm_eq z
theorem entry_le {x : Fin n → Ad k} (h : Prim x) {j : Fin n} {z : (Ad k)ˣ} (e : x j = z.val) : Real.exp (ln z) ≤ ht x := by
  rw [← P_unit, ← e]
  exact P_le (e ▸ fs_unit z) h (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun w => norm_le_pi_norm (pw w ∘ x) j) fun v => norm_le_pi_norm (pv v ∘ x) j
def id {c : k} (h : c ≠ 0) : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c h)
theorem ln_principal_eq_zero {c : k} (h : c ≠ 0) : ln (id h) = 0 := (adelic_analysis_logarithm_statement k).rat _
theorem primitive_rationalVector {ξ : Fin n → k} (h : ξ ≠ 0) : Prim (ra ξ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  filter_upwards [fs_unit (id hj), eventually_all.2 fun i => (adelic_analysis_basis_statement k).ae (ra ξ i)] with v h h'
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 h') (h.symm.le.trans (norm_le_pi_norm (pv v ∘ ra ξ) j))
theorem one_le_height_rationalVector {ξ : Fin n → k} (h : ξ ≠ 0) : 1 ≤ ht (ra ξ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  simpa [ln_principal_eq_zero] using entry_le (primitive_rationalVector h) (j := j) (z := id hj) rfl
theorem height_rationalVector_vecMul_pos {ξ : Fin n → k} (h : ξ ≠ 0) {M M' : Matrix (Fin n) (Fin n) (Ad k)} (e : M * M' = 1) : 0 < ht (ra ξ ᵥ* M) :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (norm_map_rationalVector_vecMul_pos (pw w) h e) _)
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => norm_map_rationalVector_vecMul_pos (pv v) h e)
theorem tr_inv (g : G k n) : g.valᵀ * g.invᵀ = 1 := by rw [← transpose_mul, g.inv_val, transpose_one]
theorem prim_mv (g : G k n) {x : Fin n → Ad k} (h : Prim x) : Prim (g.val *ᵥ x) := by
  rw [← vecMul_transpose]; exact primitive_vecMul h (tr_inv g)
theorem rationalVector_single (i : Fin n) : ra (Pi.single i (1 : k)) = Pi.single i 1 := by
  ext j; simp only [ra, Pi.single_apply]; split_ifs <;> simp
theorem prim_single (i : Fin n) : Prim (Pi.single i (1 : Ad k)) := rationalVector_single (k := k) i ▸ primitive_rationalVector (by simp)
theorem prim_row (g : G k n) (i : Fin n) : Prim (g.val i) := by
  have := primitive_vecMul (prim_single i) g.val_inv
  rwa [single_one_vecMul] at this
theorem prim_lastColumn (g : G k (n + 1)) : Prim (lastColumn g) := by
  have := prim_mv g⁻¹ (prim_single (Fin.last n))
  rwa [mulVec_single_one] at this
theorem lastRow_def {R : Type} [CommRing R] (g : GL (Fin (n + 1)) R) : lastRow₄ g = g.val (Fin.last n) := by
  rw [lastRow₄, lastEntry, Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro a _ ha; exact if_neg fun e => ha (Fin.ext (by simpa using e))
  · simp
theorem smul (z : (Ad k)ˣ) {x : Fin n → Ad k} (h : Prim x) : Prim (z.val • x) ∧ ht (z.val • x) = Real.exp (ln z) * ht x := by
  rw [prim_iff, ht_eq]
  simp only [map_smul']
  exact ⟨(fs_unit z).mul h, (P_mul _ _ (fs_unit z) h).trans (by rw [P_unit]; rfl)⟩
theorem mono {x : Fin n → Ad k} {z : Fin m → Ad k} {C : ℝ} {T : Finset (Pl k)} {c : Pl k → ℝ} (hx : Prim x) (hz : Prim z)
    (ha : ∀ w, ‖pw w ∘ x‖ ≤ C * ‖pw w ∘ z‖) (hb : ∀ v, ‖pv v ∘ x‖ ≤ (if v ∈ T then c v else 1) * ‖pv v ∘ z‖) :
    ht x ≤ C ^ Module.finrank ℚ k * (∏ v ∈ T, c v) * ht z :=
  (ht_le hx ((PlaceProductCondition.ite T c).mul hz) ha hb).trans_eq (by rw [P_mul (fun _ => C) _ (PlaceProductCondition.ite T c) hz, P_ite]; rfl)
theorem le {x : Fin n → Ad k} {C : ℝ} {T : Finset (Pl k)} {c : Pl k → ℝ} (hx : Prim x) (hC : 0 ≤ C) (ha : ∀ i, ‖pinf (x i)‖ ≤ C)
    (hb : ∀ v, ‖pv v ∘ x‖ ≤ if v ∈ T then c v else 1) : ht x ≤ C ^ Module.finrank ℚ k * ∏ v ∈ T, c v :=
  (ht_le hx (PlaceProductCondition.ite T c) (fun w => (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_infinitePlace_le_norm_infinitePart w _).trans (ha i)) hb).trans_eq (P_ite ..)
theorem one_place {x : Fin n → Ad k} (h : Prim x) {M M' : Matrix (Fin n) (Fin n) (Ad k)} (e : M * M' = 1) (v : Pl k) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ w, M.map (pw w) = 1) (h2 : ∀ u ≠ v, M.map (pv u) = 1) (h3 : ∀ a b, ‖M.map (pv v) a b‖ ≤ c) : ht (x ᵥ* M) ≤ c * ht x := by
  simpa using mono (C := 1) (T := {v}) (c := fun _ => c) (primitive_vecMul h e) h (fun w => by rw [map_comp_vecMul, h1, vecMul_one, one_mul]) fun u => by
    rw [map_comp_vecMul]
    split_ifs with hu
    · obtain rfl := Finset.mem_singleton.1 hu
      exact norm_vecMul_le_of_isUltrametric _ hc h3
    · rw [h2 u (by simpa using hu), vecMul_one, one_mul]
theorem map_infinitePlace_localEmbedding (v : Pl k) (x : AdicGeneralLinear v n) (w : InfinitePlace k) : (finitePlaceEmbedding v x).val.map (pw w) = 1 := by
  refine Matrix.ext fun a b => ?_
  change pw w ((1 : Matrix _ _ (Ad k)) a b + ev v ((x.val - 1) a b)) = _
  rw [map_add, show pw w (ev v _) = 0 from rfl, add_zero, one_apply, one_apply]; split_ifs <;> simp

end AdelicHeights
end GeneralLinearForms.Steinberg
