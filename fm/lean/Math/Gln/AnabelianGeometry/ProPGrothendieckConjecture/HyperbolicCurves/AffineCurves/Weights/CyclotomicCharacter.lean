import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem e1_pick {K I M : Type} [Field K] [Fintype I] [AddCommGroup M] [Module K M] (f : I → M) {n : ℕ}
    (h : n ≤ Module.finrank K (Submodule.span K (Set.range f))) : ∃ J : Fin n → I, LinearIndependent K (f ∘ J) := by
  obtain ⟨κ, a, ai, sp, li⟩ := exists_linearIndependent' K f
  have := Fintype.ofInjective a ai
  rw [← sp, finrank_span_eq_card li] at h
  obtain ⟨e⟩ : Nonempty (Fin n ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨a ∘ e, li.comp e e.injective⟩
theorem e1_rank {L I : Type} [Field L] [CharZero L] [Fintype I] (W : Matrix I I ℚ) (n : ℕ)
    (h : ∀ J : Fin (n + 1) → I, ∃ c : Fin (n + 1) → L, c ≠ 0 ∧ ∀ i, ∑ a, c a * W i (J a) = 0) : W.rank ≤ n := by
  by_contra l
  rw [Matrix.rank_eq_finrank_span_cols] at l
  obtain ⟨J, li⟩ := e1_pick W.col (Nat.succ_le_of_lt (not_le.1 l))
  obtain ⟨c, c0, hc⟩ := h J
  refine c0 (funext fun a => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  refine Fintype.linearIndependent_iff.1 li (fun a => φ (c a)) (funext fun i => ?_) a
  have := congrArg φ (hc i)
  simp only [map_sum, mul_comm (c _), ← Rat.smul_def, map_smul, map_zero] at this
  simpa [mul_comm] using this
theorem e1_sc {K : Type} [Field K] {r : ℕ} (hr : 1 ≤ r) (a : K) (β g : Fin (r + 1) → K) (h : g ⬝ᵥ β = 1 - a) :
    (a • (1 : Matrix _ _ K) + Matrix.vecMulVec β g).det = a ^ r := by
  by_cases a0 : a = 0
  · have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    rw [a0, zero_smul, zero_add, Matrix.det_vecMulVec, zero_pow (by omega)]
  · have : a • (1 : Matrix _ _ K) + Matrix.vecMulVec β g = a • (1 + Matrix.replicateCol Unit (a⁻¹ • β) * Matrix.replicateRow Unit g) := by
      rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec, smul_add, smul_smul, mul_inv_cancel₀ a0, one_smul]
    rw [this, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, h, Fintype.card_fin, smul_eq_mul]
    field_simp
    ring
variable {p : ℕ} [Fact p.Prime]
def e1χ (σ : padicAbsGaloisGroup p) : ℂ_[p] := zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)
theorem cyclotomicCharacter_ne_zero (σ : padicAbsGaloisGroup p) : e1χ σ ≠ 0 := ((Units.isUnit _).map (zC p)).ne_zero
theorem e1_div (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a / b) = σ • a / σ • b := map_div₀ (galoisExtendCompletion σ) a b
theorem e1_lin (tt : TT) (hp : p ≠ 2) {I : Type} [Fintype I] {n : ℕ} (f : I → Fin n → ℂ_[p]) (w : I → ℕ) (w1 : ∀ i, w i ≤ 1) (inj : ∀ v, (∀ i, f i ⬝ᵥ v = 0) → v = 0)
    (U : OpenSubgroup (padicAbsGaloisGroup p)) (hU : ∀ σ ∈ U, ∃ M : Matrix (Fin n) (Fin n) ℂ_[p], ∀ i, (σ • f i) ᵥ* M = e1χ σ ^ w i • f i)
    (W : Submodule ℂ_[p] (Fin n → ℂ_[p])) (hW : ∀ v, v ∈ W ↔ ∀ i, w i = 1 → f i ⬝ᵥ v = 0) :
    ∃ (b : ℂ_[p]) (m : ℕ), b ≠ 0 ∧ Module.finrank ℂ_[p] W + m = n ∧
      ∀ σ (M : Matrix (Fin n) (Fin n) ℂ_[p]), (∀ i, (σ • f i) ᵥ* M = e1χ σ ^ w i • f i) → σ • b * M.det = e1χ σ ^ m * b := by
  obtain ⟨J, li⟩ := e1_pick (K := ℂ_[p]) f (n := n) (by
    have := (Matrix.of f).rank_eq_finrank_span_row
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun v hv => inj v (congrFun hv))] at this
    simp only [Module.finrank_fin_fun] at this
    exact this.le)
  let F : Matrix (Fin n) (Fin n) ℂ_[p] := .of (f ∘ J)
  have u : IsUnit F := Matrix.linearIndependent_rows_iff_isUnit.1 li
  have d := (Matrix.isUnit_iff_isUnit_det F).1 u
  have key : ∀ σ (M : Matrix (Fin n) (Fin n) ℂ_[p]), (∀ i, (σ • f i) ᵥ* M = e1χ σ ^ w i • f i) →
      (MulSemiringAction.toRingHom _ _ σ).mapMatrix F * M = Matrix.diagonal (fun a => e1χ σ ^ w (J a)) * F := fun σ M h => by
    ext a b
    rw [Matrix.diagonal_mul]
    exact congrFun (h (J a)) b
  have al : ∀ i, ∃ α, f i = α ᵥ* F ∧ ∀ a, w (J a) ≠ w i → α a = 0 := fun i => by
    obtain ⟨α, e⟩ := Matrix.vecMul_surjective_iff_isUnit.2 u (f i)
    refine ⟨α, e.symm, fun a ne => (tt p U (α a) hp).1 (w i - w (J a)) (fun σ hσ => ?_) (by omega)⟩
    obtain ⟨M, h⟩ := hU σ hσ
    have e1 : σ • f i = (σ • α) ᵥ* (MulSemiringAction.toRingHom _ _ σ).mapMatrix F := by
      rw [← e]; funext b; exact RingHom.map_vecMul (MulSemiringAction.toRingHom _ _ σ) F α b
    have e2 := h i
    rw [e1, Matrix.vecMul_vecMul, key σ M h, ← Matrix.vecMul_vecMul, ← e, ← Matrix.smul_vecMul] at e2
    have e3 := congrFun (Matrix.vecMul_injective_of_isUnit u e2) a
    rw [Matrix.vecMul_diagonal] at e3
    have := cyclotomicCharacter_ne_zero σ
    show _ = e1χ σ ^ _ * _
    rw [zpow_sub₀ this, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ this)]
    exact e3
  refine ⟨F.det, ∑ a, w (J a), d.ne_zero, ?_, fun σ M h => ?_⟩
  · let φ := (LinearMap.funLeft ℂ_[p] ℂ_[p] ((↑) : {a // w (J a) = 1} → Fin n)).comp F.mulVecLin
    have k : W = LinearMap.ker φ := by
      ext v
      rw [hW, LinearMap.mem_ker]
      refine ⟨fun h => funext fun a => h _ a.2, fun h i hi => ?_⟩
      obtain ⟨α, e, z⟩ := al i
      rw [e, ← Matrix.dotProduct_mulVec]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases c : w (J a) = 1
      · exact mul_eq_zero_of_right _ (congrFun h ⟨a, c⟩)
      · exact mul_eq_zero_of_left (z a (hi ▸ c)) _
    have s : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2
      ((LinearMap.funLeft_surjective_of_injective ℂ_[p] ℂ_[p] _ Subtype.val_injective).comp (Matrix.mulVec_surjective_iff_isUnit.2 u))
    have := φ.finrank_range_add_finrank_ker
    rw [s, ← k, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_subtype, Finset.card_filter] at this
    refine (add_comm _ _).trans (.trans ?_ this)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have := w1 (J a)
    split_ifs <;> omega
  · have := congrArg Matrix.det (key σ M h)
    rwa [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at this
def padicLogNearOne (u : ℂ_[p]) : ℂ_[p] := Classical.epsilon fun x => ‖x‖ ≤ (p : ℝ)⁻¹ ∧ exp x = u
section
variable (hp : p ≠ 2) {u v : ℂ_[p]}
include hp
theorem padicLogNearOne_spec (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogNearOne u‖ ≤ (p : ℝ)⁻¹ ∧ exp (padicLogNearOne u) = u :=
  Classical.epsilon_spec ((ex_holds₂ p ℂ_[p] hp (by simp)).2 u h)
theorem padicLogNearOne_exp (h : ‖u‖ ≤ (p : ℝ)⁻¹) : padicLogNearOne (exp u) = u := by
  obtain ⟨a, b⟩ := padicLogNearOne_spec hp ((exp_norm ex_holds₂ hp (by simp) h).trans_le h)
  have := ((ex_holds₂ p ℂ_[p] hp (by simp)).1 _ _ a h).2.1
  rwa [b, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
theorem e1_add (h : ‖u‖ ≤ (p : ℝ)⁻¹) (h' : ‖v‖ ≤ (p : ℝ)⁻¹) : ‖u + v‖ ≤ (p : ℝ)⁻¹ ∧ exp (u + v) = exp u * exp v :=
  ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h'), ((ex_holds₂ p ℂ_[p] hp (by simp)).1 _ _ h h').2.2 (.all _ _)⟩
theorem padicLogNearOne_mul (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) (h' : ‖v - 1‖ ≤ (p : ℝ)⁻¹) : padicLogNearOne (u * v) = padicLogNearOne u + padicLogNearOne v := by
  obtain ⟨a, b⟩ := e1_add hp (padicLogNearOne_spec hp h).1 (padicLogNearOne_spec hp h').1
  rw [← padicLogNearOne_exp hp a, b, (padicLogNearOne_spec hp h).2, (padicLogNearOne_spec hp h').2]
theorem padicLogNearOne_norm (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogNearOne u‖ = ‖u - 1‖ := by
  rw [← exp_norm ex_holds₂ hp (by simp) (padicLogNearOne_spec hp h).1, (padicLogNearOne_spec hp h).2]
theorem e1_act (σ : padicAbsGaloisGroup p) (h : ‖u‖ ≤ (p : ℝ)⁻¹) : σ • exp u = exp (σ • u) := act_exp ex_holds₂ hp (by simp) norm_padicAbsGalois_smul σ h
theorem padicLogNearOne_smul (σ : padicAbsGaloisGroup p) (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : padicLogNearOne (σ • u) = σ • padicLogNearOne u := by
  rw [← padicLogNearOne_exp hp ((norm_padicAbsGalois_smul σ _).trans_le (padicLogNearOne_spec hp h).1), ← e1_act hp σ (padicLogNearOne_spec hp h).1, (padicLogNearOne_spec hp h).2]
theorem padicLogNearOne_mem (K : Subalgebra ℚ_[p] ℂ_[p]) (c : IsClosed (K : Set ℂ_[p])) (m : u ∈ K) (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : padicLogNearOne u ∈ K := by
  have : CompleteSpace K := c.completeSpace_coe
  have o : ‖(1 : K)‖ ≤ 1 := (norm_one (α := ℂ_[p])).le
  obtain ⟨x, a, b⟩ := (ex_holds₂ p K hp o).2 ⟨u, m⟩ h
  have e := exp_nat ex_holds₂ hp o (by simp) K.val.toRingHom continuous_subtype_val a a
  rw [b] at e
  rw [show u = exp x.1 from e, padicLogNearOne_exp hp (u := x.1) a]
  exact x.2
theorem padicLogNearOne_wt {σ : padicAbsGaloisGroup p} {a : Qb p} {b D : ℂ_[p]} {m : ℕ} {e : ℤ_[p]} (a0 : a ≠ 0) (h : ‖b / a - 1‖ ≤ (p : ℝ)⁻¹) (f : σ a = a) (e1 : ‖e‖ < 1) (e2 : exp (zC p e) = e1χ σ)
    (q : σ • b * D = e1χ σ ^ m * b) : padicLogNearOne D = (m : ℂ_[p]) * zC p e - (σ • padicLogNearOne (b / (a : ℂ_[p])) - padicLogNearOne (b / (a : ℂ_[p]))) := by
  have ne : ‖zC p e‖ ≤ (p : ℝ)⁻¹ := by
    have : ‖e‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one e _).2 (by simpa using e1)
    exact (padicComplex_norm_algebraMap _).trans_le (show ‖e‖ ≤ _ by simpa using this)
  have nm : ∀ m : ℕ, ‖m * zC p e‖ ≤ (p : ℝ)⁻¹ ∧ exp (m * zC p e) = e1χ σ ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_one_mul, pow_succ, ← ih.2, ← e2]; exact e1_add hp ih.1 ne
  obtain ⟨s1, s2⟩ := padicLogNearOne_spec hp h
  have s3 := (norm_padicAbsGalois_smul σ _).trans_le s1
  obtain ⟨t1, t2⟩ := e1_add hp (nm m).1 s1
  have t3 := e1_add hp t1 ((norm_neg _).trans_le s3)
  have t4 := (e1_add hp ((norm_neg _).trans_le s3) s3).2
  have a' : (a : ℂ_[p]) ≠ 0 := by simpa using a0
  rw [neg_add_cancel, exp_zero, ← e1_act hp σ s1, s2, e1_div, padicAbsGalois_smul_coe, f] at t4
  rw [show ∀ x y z : ℂ_[p], x - (y - z) = x + z + -y from fun _ _ _ => by ring, ← padicLogNearOne_exp hp t3.1, t3.2, t2, (nm m).2, s2]
  congr 1
  field_simp at t4 ⊢
  linear_combination D * t4 + exp (-(σ • padicLogNearOne (b / (a : ℂ_[p])))) * q
end
end ProPGrothendieck.HyperbolicCurves
