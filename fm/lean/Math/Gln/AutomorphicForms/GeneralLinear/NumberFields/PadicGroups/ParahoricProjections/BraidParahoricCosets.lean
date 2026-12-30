import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.ProjectionLayers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField

open NumberField IsDedekindDomain RamanujanSelberg Matrix IsUltrametricDist
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Steinberg.Braid
open GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

variable (v) in
def wx (x : Fin m → ℝ) (a : Fin m) : ℝ := q v ^ (a.val - x a / m)
theorem wx0 (x : Fin m → ℝ) (a) : 0 < wx v x a := Real.rpow_pos_of_pos q0 _
theorem bd_iff {x : Fin m → ℝ} {s : ℝ} {M : Matrix (Fin m) (Fin m) (v.adicCompletion k)} :
    Bd (wx v x) (q v ^ s) M ↔ ∀ a b, ‖M a b‖ ≤ q v ^ ((x a - x b) / m + b.val - a.val + s) := by
  refine forall₂_congr fun a b => ?_
  rw [sz_le (wx0 x), wx, wx, ← Real.rpow_sub q0, ← Real.rpow_add q0]; congr! 2; ring
theorem mem_stab {x : Fin m → ℝ} {g} : g ∈ stab v x ↔ ‖g.val.det‖ = 1 ∧ Bd (wx v x) 1 g.val := by
  rw [← Real.rpow_zero (q v), bd_iff]; simp [stab]
variable (v) in
def PointStabilizerSubgroup (x : Fin m → ℝ) : Subgroup (AdicGeneralLinear v m) where
  carrier := stab v x
  one_mem' := mem_stab.2 ⟨by simp, bd_one (wx0 x)⟩
  mul_mem' hg hh := mem_stab.2 ⟨by rw [Units.val_mul, det_mul, norm_mul, hg.1, hh.1, mul_one],
    by simpa using bd_mul (wx0 x) (mem_stab.1 hg).2 (mem_stab.1 hh).2⟩
  inv_mem' {g} hg := mem_stab.2 ⟨by rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, hg.1, inv_one],
    by simpa using bd_inv (wx0 x) (mem_stab.1 hg).2 one_pos (by simpa using hg.1)⟩
theorem top (x : Fin m → ℝ) : IsCompact (stab v x) ∧ IsOpen (stab v x) := by
  have := (s_GodementJacquet_St_lcF k v).1
  have cv : Continuous fun g : AdicGeneralLinear v m => g.val := Units.continuous_val
  have cl : IsClopen (stab v x) := by
    rw [stab, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ (isClopen_iInter_of_finite fun a => Set.ofPred_forall _ ▸ isClopen_iInter_of_finite fun b => ?_)
    · simpa only [Metric.sphere, dist_zero_right] using! (isClopen_sphere 0 one_ne_zero).preimage cv.matrix_det
    · simpa only [Metric.closedBall, dist_zero_right] using! (isClopen_closedBall 0 (Real.rpow_pos_of_pos q0 _).ne').preimage (cv.matrix_elem a b)
  have cp (r : Fin m → Fin m → ℝ) : IsCompact {M : Matrix (Fin m) (Fin m) (v.adicCompletion k) | ∀ a b, ‖M a b‖ ≤ r a b} := by
    simpa only [Metric.closedBall, dist_zero_right] using! isCompact_pi_infinite fun a => isCompact_pi_infinite fun b => isCompact_closedBall (0 : v.adicCompletion k) (r a b)
  exact ⟨(Units.isClosedEmbedding_embedProduct.isCompact_preimage ((cp _).prod ((cp _).image MulOpposite.continuous_op))).of_isClosed_subset cl.1
    fun g hg => ⟨hg.2, _, ((PointStabilizerSubgroup v x).inv_mem hg).2, rfl⟩, cl.2⟩
variable (v m) in
abbrev IwahoriGroup : Subgroup (AdicGeneralLinear v m) := PointStabilizerSubgroup v fun a => a.val
variable (v) in
abbrev MinimalParahoricGroup (i : Fin m) : Subgroup (AdicGeneralLinear v m) := PointStabilizerSubgroup v fun a => if (a.val + 1) % m = i.val then a.val + 1 else a.val

section
variable {K : Type} [Field K] {a b : Fin m}
def X (a b : Fin m) (c : K) : GL (Fin m) K := if h : a = b then 1 else
  ⟨transvection a b c, transvection a b (-c), by simp [transvection_mul_transvection_same _ _ h], by simp [transvection_mul_transvection_same _ _ h]⟩
def r (a b : Fin m) (l t : K) : GL (Fin m) K := X b a ((t - 1) / l) * X a b l * X b a (-1 / l)
variable (h : a ≠ b)
include h
theorem X_val (c : K) : (X a b c).val = transvection a b c := by simp [X, h]
theorem X_mul (c : K) (g : GL (Fin m) K) (d e) : (X a b c * g).val d e = g.val d e + if d = a then c * g.val b e else 0 := by
  rw [Units.val_mul, X_val h]; split_ifs with h'
  · rw [h', transvection_mul_apply_same]
  · rw [transvection_mul_apply_of_ne _ _ _ _ h', add_zero]
theorem r_mul {l : K} (hl : l ≠ 0) (t : K) (g : GL (Fin m) K) (d e) : (r a b l t * g).val d e =
    if d = a then l * g.val b e else if d = b then t * g.val b e - g.val a e / l else g.val d e := by
  simp only [r, mul_assoc, X_mul h, X_mul h.symm, h, ite_true, ite_false]
  split_ifs with h1 h2 h2
  · exact absurd (h2.symm.trans h1) h
  · subst h1; field_simp; ring
  · subst h2; field_simp; ring
  · simp
theorem r_val {l : K} (hl : l ≠ 0) (t : K) : (r a b l t).val a b = l ∧ (r a b l t).val b b = t := by
  rw [← mul_one (r a b l t)]; simp only [r_mul h hl]; simp [h, h.symm]
theorem r_inv {l : K} (hl : l ≠ 0) (t : K) (g : GL (Fin m) K) (e) : ((r a b l t)⁻¹ * g).val a e = t * g.val a e - l * g.val b e := by
  obtain ⟨y, rfl⟩ : ∃ y, g = r a b l t * y := ⟨_, (mul_inv_cancel_left _ _).symm⟩
  rw [inv_mul_cancel_left]; simp only [r_mul h hl, h.symm, ite_true, ite_false]; field_simp; ring
theorem r_comm {c d} (h' : c ≠ d) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) {l l' : K} (hl : l ≠ 0) (hl' : l' ≠ 0) (t u : K) :
    r a b l t * r c d l' u = r c d l' u * r a b l t := by
  rw [← mul_one (r a b l t * _), ← mul_one (r c d l' u * _)]
  ext x y
  simp only [mul_assoc, r_mul h hl, r_mul h' hl', h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, ite_false]
  split_ifs <;> simp_all
theorem r_braid {c} (h' : b ≠ c) (h1 : a ≠ c) {l l' : K} (hl : l ≠ 0) (hl' : l' ≠ 0) (t u w u' : K) :
    r a b l t * (r b c l' u * r a b l w) = r b c l' w * (r a b l u' * r b c l' t) * X a c (l * l' * (u + u' - w * t)) := by
  rw [← mul_one (r a b l t * _), ← mul_one (_ * X _ _ _)]
  ext x y
  simp only [mul_assoc, r_mul h hl, r_mul h' hl', X_mul h1, h, h', h1, h.symm, h'.symm, h1.symm, ite_true, ite_false]
  by_cases x1 : x = a
  · simp [x1, h, h1]
  by_cases x2 : x = b
  · simp only [x2, h.symm, ite_true, ite_false]; field_simp; ring
  by_cases x3 : x = c
  · simp only [x3, h'.symm, h1.symm, ite_true, ite_false]; field_simp; ring
  simp [x1, x2, x3]
end

theorem X_mem {x : Fin m → ℝ} {a b : Fin m} (h : a ≠ b) {c : v.adicCompletion k} (hc : ‖c‖ ≤ q v ^ ((x a - x b) / m + b.val - a.val)) : X a b c ∈ PointStabilizerSubgroup v x := by
  refine ⟨by rw [X_val h, det_transvection_of_ne _ _ h, norm_one], fun d e => ?_⟩
  rw [← mul_one (X a b c), X_mul h]
  by_cases h' : d = a ∧ b = e
  · obtain ⟨rfl, rfl⟩ := h'; simpa [h] using hc
  · convert (PointStabilizerSubgroup v x).one_mem.2 d e using 2
    by_cases h1 : d = a <;> simp_all

variable (v) in
structure Root (a i : Fin m) (l : v.adicCompletion k) : Prop where
  big : 4 ≤ m
  nx : (a.val + 1) % m = i.val
  nl : ‖l‖ = q v ^ (((a.val + 1 : ℝ) - i.val) / m + i.val - a.val)
theorem ex_root (hm : 4 ≤ m) (i : Fin m) : ∃ a l, Root v a i l := by
  obtain ⟨σ, hσ⟩ := Layer.ex_rot hm
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have (j : ℤ) : ‖ϖ.val ^ (-j)‖ = q v ^ (j : ℝ) := by simp [nrm_unif hϖ]
  have m0 : (m : ℝ) ≠ 0 := by positivity
  rcases Layer.succ_mod a with h | h
  · exact ⟨a, _, hm, (hσ a).symm, (this 1).trans (by rw [hσ, h.1]; congr 1; simp)⟩
  · refine ⟨a, _, hm, (hσ a).symm, (this (1 - a.val)).trans ?_⟩
    have : (a.val + 1 : ℝ) = m := by exact_mod_cast h.2
    rw [hσ, h.1, this]; congr 1; simp [m0]

theorem disc (hm : 4 ≤ m) {x : v.adicCompletion k} {c d : ℕ} {u : ℝ} (h : ∀ j : ℤ, ‖x‖ = q v ^ ((j * m : ℝ) / m + d - c) → j * m ≤ u) : ‖x‖ ≤ q v ^ (u / m + d - c) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [norm_zero]; exact Real.rpow_nonneg q0.le _
  obtain ⟨j, hj⟩ := nrm h0
  have m0 : (0 : ℝ) < m := by positivity
  have e : ‖x‖ = q v ^ (((c - d - j : ℤ) * m : ℝ) / m + d - c) := by
    rw [hj, ← Real.rpow_intCast, mul_div_cancel_right₀ _ m0.ne']; congr 1; push_cast; ring
  rw [e]; have := h _ e; have := (hq (v := v)).le; gcongr
theorem exp_le (hm : 4 ≤ m) {u u' c d : ℝ} : q v ^ (u / m + d - c) ≤ q v ^ (u' / m + d - c) ↔ u ≤ u' := by
  rw [Real.rpow_le_rpow_left_iff hq, sub_le_sub_iff_right, add_le_add_iff_right, div_le_div_iff_of_pos_right (by positivity)]
theorem cases_mul (j : ℤ) (m : ℕ) : j * m ≤ -m ∨ j * m = 0 ∨ j * m = m ∨ 2 * m ≤ j * m := by
  have : (0 : ℤ) ≤ m := by positivity
  rcases (by omega : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h | h
  exacts [.inl (by nlinarith), by simp [h], by simp [h], .inr (.inr (.inr (by nlinarith)))]
theorem I_le (hm : 4 ≤ m) (i : Fin m) : IwahoriGroup m v ≤ MinimalParahoricGroup v i := fun g hg => ⟨hg.1, fun c d => disc hm fun j hj => by
  have h := hg.2 c d
  rw [hj, exp_le hm] at h
  beta_reduce at h ⊢
  have h' : j * m ≤ (c.val : ℤ) - d.val := by exact_mod_cast h
  have := cases_mul j m
  have : j * m ≤ ((if (c.val + 1) % m = i.val then c.val + 1 else c.val : ℕ) : ℤ) - (if (d.val + 1) % m = i.val then d.val + 1 else d.val : ℕ) := by
    by_cases e : c.val = d.val
    · rw [e]; omega
    split_ifs <;> omega
  exact_mod_cast this⟩

namespace Root
variable {a i : Fin m} {l : v.adicCompletion k} (R : Root v a i l)
include R
theorem ne : a ≠ i := fun h => by have := R.nx; have := R.big; have := Layer.succ_mod a; rw [← h] at *; omega
theorem l0 : l ≠ 0 := norm_pos_iff.1 (R.nl ▸ Real.rpow_pos_of_pos q0 _)
theorem iff {c : Fin m} : (c.val + 1) % m = i.val ↔ c = a := by
  have := R.nx; have := Layer.succ_mod a; have := Layer.succ_mod c; rw [Fin.ext_iff]; omega
theorem r_mem {x : Fin m → ℝ} (h1 : x a = a.val + 1) (h2 : x i = i.val) {t} (ht : ‖t‖ ≤ 1) : r a i l t ∈ PointStabilizerSubgroup v x := by
  have e {s : v.adicCompletion k} (hs : ‖s‖ ≤ 1) : X i a (s / l) ∈ PointStabilizerSubgroup v x := X_mem R.ne.symm (by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 R.l0), R.nl, ← Real.rpow_add q0, h1, h2]
    refine hs.trans_eq ((Real.rpow_zero (q v)).symm.trans ?_); congr 1; ring)
  refine mul_mem (mul_mem (e ?_) (X_mem R.ne (by rw [h1, h2, R.nl]))) (e (by simp))
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (by simpa using ht)
theorem r_J {t} (ht : ‖t‖ ≤ 1) : r a i l t ∈ MinimalParahoricGroup v i := R.r_mem (by simp [R.nx]) (by simp [R.iff, R.ne.symm]) ht
theorem J_le {g} (hg : g ∈ MinimalParahoricGroup v i) : ‖g.val a i‖ ≤ ‖l‖ ∧ ‖g.val i i‖ ≤ 1 :=
  ⟨by simpa [R.iff, R.ne.symm, R.nl] using hg.2 a i, by simpa using hg.2 i i⟩
theorem I_iff {g} (hg : g ∈ MinimalParahoricGroup v i) : g ∈ IwahoriGroup m v ↔ ‖g.val a i‖ < ‖l‖ := by
  refine ⟨fun h => (h.2 a i).trans_lt ?_, fun h => ⟨hg.1, fun c d => disc R.big fun j hj => ?_⟩⟩
  · rw [R.nl, ← not_le, exp_le R.big]; simp
  have h1 := hg.2 c d
  rw [hj, exp_le R.big] at h1
  beta_reduce at h1 ⊢
  have h2 : j * m ≤ ((if (c.val + 1) % m = i.val then c.val + 1 else c.val : ℕ) : ℤ) - (if (d.val + 1) % m = i.val then d.val + 1 else d.val : ℕ) := by
    exact_mod_cast h1
  have h3 : c = a → d = i → j * m < (a.val + 1 : ℤ) - i.val := by
    rintro rfl rfl
    rw [hj, R.nl, ← not_le, exp_le R.big, not_le] at h; exact_mod_cast h
  have := cases_mul j m; have := R.nx; have := Layer.succ_mod a; have := R.big
  have : j * m ≤ (c.val : ℤ) - d.val := by
    simp only [R.iff, Fin.ext_iff] at h2 h3
    split_ifs at h2 <;> omega
  exact_mod_cast this
end Root

end GeneralLinearForms.Steinberg.Braid
