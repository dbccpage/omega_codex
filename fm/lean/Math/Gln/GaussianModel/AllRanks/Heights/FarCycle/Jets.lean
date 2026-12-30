import Gln.GaussianModel.AllRanks.Heights.Size
import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ} (F : Frame W Q) (z : Qbar) {g g' : τ → Qbar[X]} {n : τ → ℕ} {M : ℕ} {δ : ℝ}

def thinOp (g : τ → Qbar[X]) : L.Map Unit Unit := F.oper Unit Unit fun i p => g i * p %ₘ Q.root z 1 i

theorem root_one (i) : Q.root z 1 i = (X - C z) ^ Q i := by simp [Width.root, Width.len]

theorem monic_root_one (i) : (Q.root z 1 i).Monic := (monic_X_sub_C z).pow _

theorem degree_rem_root (p i) : (p %ₘ Q.root z 1 i).degree < Q i := (degree_modByMonic_lt p (monic_root_one z i)).trans_eq (by simp [root_one])

theorem mul_rem (f p m : Qbar[X]) : f * (p %ₘ m) %ₘ m = f * p %ₘ m := by
  by_cases h : m.Monic
  · exact modByMonic_eq_of_dvd_sub h (mul_sub f .. ▸ (dvd_modByMonic_sub p m).mul_left f)
  · simp [modByMonic_eq_of_not_monic _ h]

theorem rem_eq_taylor (p : Qbar[X]) (n : ℕ) : p %ₘ (X - C z) ^ n = taylor (-z) (taylor z p %ₘ X ^ n) :=
  (div_modByMonic_unique (taylor (-z) (taylor z p /ₘ X ^ n)) _ ((monic_X_sub_C z).pow n)
    ⟨by simpa [taylor_taylor, sub_eq_add_neg] using congrArg (taylor (-z)) (modByMonic_add_div (taylor z p) (X ^ n)), by simpa using degree_cut_lt _ n⟩).2

variable [Q.Linear] [Q'.Linear]

theorem isMonic_root_one : IsMonic Adm Q (Q.root z 1) 1 := .root (by simp) zero_le_one

theorem isOper_thin (h : IsPoly Adm g) : IsOper Adm fun i p => g i * p %ₘ Q.root z 1 i := (isMonic_root_one z).rem.comp (.mul h)

theorem thin_mul (h : IsPoly Adm g) (h' : IsPoly Adm g') : (thinOp F z fun i => g i * g' i) = thinOp F z g * thinOp F z g' := Lin.Map.ext fun x => by
  rw [Lin.Map.mul_apply, thinOp, thinOp, thinOp, F.oper_oper_cut (isOper_thin z h) (isOper_thin z h')]
  exact F.oper_ext fun i p => by rw [cut_eq_self (by simpa using degree_rem_root z _ i), mul_rem, mul_assoc]

theorem thin_add (h : IsPoly Adm g) (h' : IsPoly Adm g') : (thinOp F z fun i => g i + g' i) = thinOp F z g + thinOp F z g' := by
  simpa only [thinOp, add_mul, add_modByMonic] using F.oper_add (isOper_thin (Q := Q) z h) (isOper_thin (Q := Q) z h')

theorem thin_congr (h : IsPoly Adm g) (e : ∀ᶠ i in τ.𝒰, g i = g' i) : thinOp F z g = thinOp F z g' :=
  F.oper_congr (isOper_thin z h) (e.mono fun _ e _ => by rw [e])

theorem thin_one : (thinOp F z fun _ => 1) = 1 := (F.oper_congr_cut (isOper_thin z .one) (.of_forall fun i p d => by
  rw [one_mul, (modByMonic_eq_self_iff (monic_root_one z i)).2 (by simpa [root_one] using d)])).trans F.oper_id

theorem thin_const {x : τ → Qbar} (h : Adm x) : (thinOp F z fun i => C (x i)) = F.act fun i => x i • 1 := Lin.Map.ext fun v => funext fun _ => by
  have := F.oper_C_mul (κ' := Unit) h (isOper_thin (Q := Q) z .one) v ()
  rw [← thinOp, thin_one] at this
  simpa [thinOp, C_mul', smul_modByMonic] using this

theorem isUnit_thin {q : Qbar} (w : z + q ≠ 0) (s : Short n) : IsUnit (thinOp F z fun i => (X + C q) ^ n i) := by
  obtain ⟨u, v, a, -, e⟩ := Bezout.pow (R := Adm) (.adm (-q)) (.adm z) (distinct_adm.2 (by grind)) s (Q.short_len 1)
  have p : IsPoly Adm fun i => (X + C q) ^ n i := .pow (add_mem (by simp) (by simp)) s
  have one : (thinOp F z fun i => u i * (X + C q) ^ n i) = 1 := by
    rw [← thin_one F z, thinOp, thinOp]
    exact F.oper_congr (isOper_thin z (a.mul p)) (.of_forall fun i p =>
      modByMonic_eq_of_dvd_sub (monic_root_one z i) ⟨-v i * p, by rw [← e i]; simp [Width.root]; ring⟩)
  refine isUnit_iff_exists.2 ⟨thinOp F z u, ?_, by rw [← thin_mul F z a p, one]⟩
  rw [← thin_mul F z p a, ← one]; exact congrArg _ (funext fun _ => mul_comm ..)

omit [Q.Linear] in
theorem hasSize_oper {T : τ → Qbar[X] → Qbar[X]} {D : L.Div} (p : 0 ≤ D) (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i ≤ Q i) → Coeffs (W.Size D) fun i => T i (X ^ j i)) :
    HasSize (F.oper Unit Unit T).graph (ddeg D) 0 := by
  have e := entries_operMatrix (R := W.Size D) (k := fun i => Nat.card Unit * Q i) (n := fun i => Nat.card Unit * Q i) (T := T) fun j l =>
    h j (l.mono fun _ l => by simpa using l.le)
  exact .of_height_le₂ (F.mor _ _ e).bundle_graph₃ ((F.ht_graph_le _ _ e p).trans (mul_le_of_le_one_right (divisor_degree_nonneg p) (by simpa using rk_le_card (F.sub (.monomials Q Unit)))))

theorem hasSize_thin {q : Qbar} (w : z + q ≠ 0) (r : (Width.N τ).Ratio n δ) : HasSize (thinOp F z fun i => (X + C q) ^ n i * C ((z + q)⁻¹ ^ n i)).graph
    (Q.scale * (ddeg (taylorSize W z) + ddeg (taylorSize W (-z)) + ddeg (taylorSize W (z + q)⁻¹)) + δ * Real.log 2) 0 := by
  have pos c : 0 ≤ Q.scale • taylorSize W c := smul_nonneg Q.scale_nonneg taylorSize_nonneg
  have shift c : HasSize (F.oper Unit Unit fun _ => taylor c).graph _ 0 :=
    hasSize_oper F (pos c) fun j l => by simpa only [taylor_X_pow] using Coeffs.X_add_C_pow (W := W) c Q.ratio_scale l
  let f i := taylor z ((X + C q) ^ n i * C ((z + q)⁻¹ ^ n i)) %ₘ X ^ Q i
  have two := Real.log_nonneg one_le_two
  have c : Coeffs (W.Size (Q.scale • taylorSize W (z + q)⁻¹ + (δ * Real.log 2) • W.infty)) f := fun j => by
    simp only [f, coeff_modByMonic_X_pow]
    refine SumClosed.ite (fun l => SumClosed.congr (((AllFields.SizeOn.pow_le (z + q)⁻¹ Q.ratio_scale (l.mono fun _ => le_of_lt)).mono
      (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg two W.infty_nonneg)) Q.scale_nonneg)).mul (.choose r (.of_forall fun _ => le_rfl) j))
      (.of_forall fun i => ?_)) fun _ => SumClosed.zero
    rw [taylor_mul, taylor_pow, map_add, taylor_X, taylor_C, taylor_C, add_assoc, ← C_add, coeff_mul_C, coeff_X_add_C_pow]
    obtain l | l := le_or_gt (j i) (n i)
    · rw [pow_sub₀ _ w l, inv_pow, inv_pow]; field
    · simp [Nat.choose_eq_zero_of_lt l]
  have m := hasSize_oper F (T := fun i p => f i * p) (add_nonneg (pos _) (smul_nonneg (mul_nonneg (Width.ratio_nonneg _ r) two) W.infty_nonneg))
    fun j _ => by simpa only [mul_comm] using c.X_pow_mul j
  have o : IsOper Adm fun i p => f i * p :=
    .mul ((IsOper.jet (.adm z) _).poly ((IsPoly.pow (add_mem (by simp) (by simp)) (.of_ratio r)).mul (.const (.pow _ (.of_ratio r)))))
  convert (shift (-z)).comp (m.comp (shift z)) using 1
  · refine congrArg _ (Lin.Map.ext fun x => ?_)
    rw [Lin.Map.comp_apply, Lin.Map.comp_apply, F.oper_oper o (.taylor (.adm z)) (by simp), F.oper_oper_cut (.taylor (.adm _)) (o.comp (.taylor (.adm z)))]
    refine F.oper_ext fun i p => ?_
    rw [Nat.card_unique, one_mul, mul_comm (f i), mul_rem, ← taylor_mul, root_one, rem_eq_taylor, mul_comm p]
  · simp; ring
  · simp

def digits (M j : ℕ) (p : Qbar[X]) : Qbar[X] := contract M (p /ₘ X ^ j)

theorem coeff_digits (m : 0 < M) (j p k) : (digits M j p).coeff k = p.coeff (k * M + j) := by
  conv_rhs => rw [← modByMonic_add_div p (X ^ j)]
  simp [digits, coeff_contract m.ne', coeff_modByMonic_X_pow]

theorem isOper_digits (m : 0 < M) (j) : IsOper (Adm (τ := τ)) fun _ => digits M j :=
  ⟨fun _ => by constructor <;> intros <;> ext <;> simp [coeff_digits m], fun h => ⟨h.short.mono <| .of_forall fun _ =>
    natDegree_le_iff_coeff_eq_zero.2 fun k l => (coeff_digits m ..).trans (coeff_eq_zero_of_natDegree_lt (by nlinarith)),
    fun k => by simpa only [coeff_digits m] using h.coeffs _⟩⟩

theorem thin_eq_sum {F' : Frame W Q'} (c : F.Coarser F'.toActs M) (h : IsPoly Adm g) (d : ∀ᶠ i in τ.𝒰, Q i + (g i).natDegree ≤ Q' i) :
    thinOp F z g = ∑ j ∈ range M, (F'.oper Unit Unit fun _ p => X ^ j * expand _ M p) * F'.rem Unit (Q.root z 1) *
      F'.oper Unit Unit fun i p => g i * digits M j p := by
  have U j : IsOper (Adm (τ := τ)) fun _ p => X ^ j * expand _ M p :=
    (IsOper.mul (.X_pow (.const j))).comp ⟨fun _ => (expand Qbar M).toLinearMap.isLinear, fun h => h.expand M⟩
  have R := (isMonic_root_one (Q := Q) z).rem
  have V j := (IsOper.mul h).comp (isOper_digits c.pos j)
  rw [thinOp, c.oper_eq (isOper_thin z h) (.sum (s := range M) fun j _ => (U j).comp (R.comp (V j))) fun i k r l => ?_, F'.oper_sum fun j _ => (U j).comp (R.comp (V j))]
  · refine sum_congr rfl fun j _ => Lin.Map.ext fun x => ?_
    rw [Lin.Map.mul_apply, Lin.Map.mul_apply, Acts.rem, F'.oper_oper (U j) R fun _ _ => degree_modByMonic_le_left, F'.oper_oper_cut ((U j).comp R) (V j)]
    refine DFunLike.congr_fun (F'.oper_congr_cut (κ := Unit) (κ' := Unit) ((U j).comp (R.comp (V j))) ?_) x
    filter_upwards [c.width, d] with i w d p l
    have : (digits M j p).degree < Q i := (degree_lt_iff_coeff_zero ..).2 fun k le =>
      (coeff_digits c.pos ..).trans ((degree_lt_iff_coeff_zero ..).1 l _ (by rw [Nat.card_unique, w]; nlinarith))
    rw [cut_eq_self (p := g i * _) ((Acts.degree_mul_lt_add le_rfl this).trans_le (by rw [Nat.card_unique, one_mul]; exact_mod_cast d))]
  have e j (m : j < M) : digits M j (X ^ (r + M * k)) = if j = r then X ^ k else 0 := by
    ext u
    have : u * M + j = r + M * k ↔ j = r ∧ u = k := ⟨fun e => by have : u = k := (by nlinarith); grind, by grind⟩
    split <;> simp [coeff_digits c.pos, coeff_X_pow, this, -ite_eq_right_iff] <;> simp_all
  rw [sum_eq_single_of_mem r (mem_range.2 l) fun j m n => by simp [e j (mem_range.1 m), n]]; simp [e r l]

end Grand.FarCycle
