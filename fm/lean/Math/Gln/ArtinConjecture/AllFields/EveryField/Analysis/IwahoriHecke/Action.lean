import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.CosetEvaluation
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L Topology
variable {p N q h j : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {x : GL (Fin N) K} {ϖ z : Kˣ}

theorem mem_iwahori_iff₆ : x ∈ iwahoriSubgroup₈ K N ↔ x ∈ Vec.cpt K N ∧ ∀ i j, j < i → ‖x i j‖ < 1 := by rw [IwAux.iwahori_eq_local_iwahori, IwAux.mem_loc]
theorem mem_lev : x ∈ lev K N h ↔ ∀ i j, ‖(x.val - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
  have lt : (p : ℝ)⁻¹ ^ (h + 1) < 1 := pow_lt_one₀ (by positivity) (C.Rec.LF.norm_p p K ▸ C.Rec.LF.norm_p_lt p K) h.succ_ne_zero
  have int {y} (hy : y ∈ lev K N h) := (mem_iwahori_iff₆.1 ((Subgroup.closure_le (iwahoriSubgroup₈ K N)).2 (fun _ h => IwAux.mem_of_near fun i j => (h i j).trans_lt lt) hy)).1.1
  refine ⟨fun hx => ?_, fun hx => Subgroup.subset_closure hx⟩
  induction hx using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => simp
  | mul x y mx _ hx hy =>
    rw [show (x * y).val - 1 = x.val * (y.val - 1) + (x.val - 1) by simp [mul_sub]]
    exact fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IwAux.norm_mul_le (int mx) hy i j).trans (one_mul _).le) (hx i j))
  | inv x mx hx =>
    rw [show x⁻¹.val - 1 = -(x⁻¹.val * (x.val - 1)) by rw [mul_sub, x.inv_mul, mul_one, neg_sub]]
    exact fun i j => (norm_neg _).trans_le ((IwAux.norm_mul_le (int (inv_mem mx)) hx i j).trans (one_mul _).le)
theorem mem_integral_iff_norm_le_one : x ∈ intg K N ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  refine ⟨fun hx => ?_, fun hx => Submonoid.subset_closure hx⟩
  induction hx using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact IwAux.norm_one_le
  | mul x y _ _ hx hy => exact fun i j => (IwAux.norm_mul_le hx hy i j).trans (one_mul _).le
theorem mem_mon [NeZero N] : x ∈ mon K N ↔ ‖x 0 0‖ ≤ 1 ∧ (∀ i j, ‖x i j‖ ≤ ‖x 0 0‖) ∧ ∀ i ≠ 0, ‖x i 0‖ < ‖x 0 0‖ := by
  refine ⟨fun hx => ?_, fun hx => Submonoid.subset_closure hx⟩
  have pos {y : GL (Fin N) K} (h : ∀ i j, ‖y i j‖ ≤ ‖y 0 0‖) : 0 < ‖y 0 0‖ :=
    not_le.1 fun c => y.ne_zero (Matrix.ext fun i j => norm_le_zero_iff.1 ((h i j).trans c))
  induction hx using Submonoid.closure_induction with
  | mem _ h => exact h
  | one =>
    rw [Units.val_one, Matrix.one_apply_eq, norm_one]
    exact ⟨le_rfl, IwAux.norm_one_le, fun i h => by simp [h]⟩
  | mul x y _ _ hx hy =>
    have lt (i k) (h : k ≠ 0) : ‖x i k * y k 0‖ < ‖x 0 0‖ * ‖y 0 0‖ :=
      (norm_mul _ _).trans_lt (mul_lt_mul' (hx.2.1 i k) (hy.2.2 k h) (norm_nonneg _) (pos hx.2.1))
    have p0 := mul_pos (pos hx.2.1) (pos hy.2.1)
    have e : ‖(x * y) 0 0‖ = ‖x 0 0‖ * ‖y 0 0‖ := by
      have := IwAux.norm_sum_lt (s := Finset.univ.erase 0) p0 fun k h => lt 0 k (Finset.ne_of_mem_erase h)
      rw [← norm_mul] at this ⊢
      rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le]
    rw [e]
    refine ⟨mul_le_one₀ hx.1 (norm_nonneg _) hy.1, IwAux.norm_mul_le hx.2.1 hy.2.1, fun i h => IwAux.norm_sum_lt p0 fun k _ => ?_⟩
    obtain rfl | c := eq_or_ne k 0
    exacts [(norm_mul _ _).trans_lt (mul_lt_mul_of_pos_right (hx.2.2 i h) (pos hy.2.1)), lt i k c]
theorem norm_diag (hx : x ∈ iwahoriSubgroup₈ K N) (i) : ‖x i i‖ = 1 := ArtinAllFields.Loc.IwahoriGroup₂.norm_diag (ι := Fin N) (F := K) IwAux.tame (IwAux.to_loc hx) i
theorem lev_le : lev K N h ≤ iwahoriSubgroup₈ K N := fun _ hx => IwAux.mem_of_near fun i j => (mem_lev.1 hx i j).trans_lt
  (pow_lt_one₀ (by positivity) (C.Rec.LF.norm_p p K ▸ C.Rec.LF.norm_p_lt p K) h.succ_ne_zero)
theorem iwahori_le_monoid [NeZero N] : (iwahoriSubgroup₈ K N).toSubmonoid ≤ mon K N := fun x hx => by
  rw [mem_mon, norm_diag hx]
  exact ⟨le_rfl, (mem_iwahori_iff₆.1 hx).1.1, fun i h => (mem_iwahori_iff₆.1 hx).2 i 0 (Fin.pos_iff_ne_zero.2 h)⟩
theorem mon_le [NeZero N] : mon K N ≤ intg K N := fun _ h => mem_integral_iff_norm_le_one.2 fun i j => ((mem_mon.1 h).2.1 i j).trans (mem_mon.1 h).1
theorem stepDiagonal_mem_monoid [NeZero N] (hz : ‖(z : K)‖ ≤ 1) : dg N j z ∈ mon K N := by
  have e : 0 < ‖dg N j z 0 0‖ ∧ ‖dg N j z 0 0‖ ≤ 1 := by
    rw [IwAux.stepDiagonal_val, Matrix.diagonal_apply_eq]
    split_ifs
    exacts [by simp, ⟨norm_pos_iff.2 z.ne_zero, hz⟩]
  have o {a b} (h : a ≠ b) : ‖dg N j z a b‖ < ‖dg N j z 0 0‖ := (norm_eq_zero.2 (IwAux.stepDiagonal_isDiag h)).trans_lt e.1
  refine mem_mon.2 ⟨e.2, fun a b => ?_, fun _ => o⟩
  obtain rfl | c := eq_or_ne a b
  exacts [IwAux.antitone_norm_dg_diag hz (Fin.zero_le a), (o c).le]
theorem basis_lev : (𝓝 (1 : GL (Fin N) K)).HasAntitoneBasis fun h => lev K N h := by
  have p0 : 0 < (p : ℝ)⁻¹ := by simpa using (Fact.out : p.Prime).pos
  have p1 : (p : ℝ)⁻¹ < 1 := C.Rec.LF.norm_p p K ▸ C.Rec.LF.norm_p_lt p K
  have cp : IsCompact (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := (IwAux.facts (F := K) (N := N) (C.Rec.LF.proper p K) IwAux.tame (iwahoriSubgroup₈ K N) IwAux.iwahori_eq_local_iwahori).2.1
  have anti : Antitone fun h => (lev K N h : Set (GL (Fin N) K)) := fun a b h x hx =>
    mem_lev.2 fun i j => (mem_lev.1 hx i j).trans (pow_le_pow_of_le_one p0.le p1.le (by omega))
  have cl (h) : IsClopen (lev K N h : Set (GL (Fin N) K)) := by
    convert isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
      (IsUltrametricDist.isClopen_closedBall (0 : K) (pow_pos p0 (h + 1)).ne').preimage
        (((Units.continuous_val (M := Matrix (Fin N) (Fin N) K)).sub (continuous_const (y := 1))).matrix_elem i j)
    ext x
    simp only [SetLike.mem_coe, mem_lev, Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff, Pi.sub_apply]
  refine ⟨⟨fun S => ⟨fun hS => ?_, fun ⟨h, _, s⟩ => Filter.mem_of_superset ((cl h).2.mem_nhds (one_mem _)) s⟩⟩, anti⟩
  refine (exists_subset_nhds_of_isCompact' anti.directed_ge (fun h => cp.of_isClosed_subset (cl h).1 lev_le)
    (fun h => (cl h).1) <| mem_nhdsSet_iff_forall.2 fun x hx => ?_).imp fun _ h => ⟨trivial, h⟩
  obtain rfl : x = 1 := Units.ext <| sub_eq_zero.1 <| Matrix.ext fun i j => norm_le_zero_iff.1 <|
    ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1).comp (Filter.tendsto_add_atTop_nat 1)) fun h => mem_lev.1 (Set.mem_iInter.1 hx h) i j
  exact hS
theorem isOpen_iwahori₇ : IsOpen (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := (IwAux.facts (F := K) (N := N) (C.Rec.LF.proper p K) IwAux.tame (iwahoriSubgroup₈ K N) IwAux.iwahori_eq_local_iwahori).1
theorem isCompact_iwahori₅ : IsCompact (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := (IwAux.facts (F := K) (N := N) (C.Rec.LF.proper p K) IwAux.tame (iwahoriSubgroup₈ K N) IwAux.iwahori_eq_local_iwahori).2.1
theorem isUnif_of (h : ∀ x : K, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(ϖ : K)‖) : ∃ f : ℕ, IsUnif ϖ (p ^ (f + 1)) := by
  obtain ⟨U, e⟩ := C.Rec.LF.exists_unif (p := p) ((h ϖ).2 le_rfl) fun x => (h x).1
  refine ⟨U.f - 1, h, ?_⟩
  rw [Nat.sub_add_cancel (C.Rec.LF.f_pos U), ← e, mul_comm, Nat.cast_pow, U.norm_pow]
variable (K) in
theorem exists_isUnif : ∃ (ϖ : Kˣ) (f : ℕ), IsUnif ϖ (p ^ (f + 1)) :=
  let ⟨U⟩ := C.Rec.LF.nonempty_unif p K
  ⟨.mk0 _ U.ne, isUnif_of fun x => ⟨U.max x, fun h => h.trans_lt U.lt⟩⟩
theorem IsUnif.exists_reps (h : IsUnif ϖ q) : ∃ r : Fin q → K, (∀ i, ‖r i‖ ≤ 1) ∧ ∀ x : K, ‖x‖ ≤ 1 → ∃! i, ‖x - r i‖ < 1 := by
  obtain ⟨U, e⟩ := C.Rec.LF.exists_unif (p := p) ((h.lt ϖ).2 le_rfl) fun x => (h.lt x).1
  obtain rfl : q = p ^ U.f := by
    exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h.card) (h.card.trans ((mul_comm _ _).trans (e ▸ U.norm_pow)).symm)
  have c := C.Rec.LF.card_digits U
  have := Nat.finite_of_card_ne_zero (c.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have f := (Finite.equivFinOfCardEq c).symm
  refine ⟨fun i => f i, fun i => C.Rec.LF.norm_digit U (f i).2, fun x hx => ?_⟩
  obtain ⟨t, ht, u⟩ := C.Rec.LF.existsUnique_digit U hx
  exact ⟨f.symm ⟨t, ht.1⟩, by simpa only [f.apply_symm_apply] using ht.2, fun i hi => f.eq_symm_apply.2 (Subtype.ext (u _ ⟨(f i).2, hi⟩))⟩

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {Δ : Submonoid (GL (Fin N) K)} {A : GL (Fin N) K → M → M} {a b : IwahoriModuleEnd K N} {m : M}

theorem IwahoriModuleEnd.mem_ring (le : (iwahoriSubgroup₈ K N).toSubmonoid ≤ Δ) : a ∈ IwahoriModuleEnd.ring Δ ↔
    (∀ (g : GL (Fin N) K) f, a (Finsupp.mapDomain (g • ·) f) = (a f).mapDomain (g • ·)) ∧
    ∀ x : GL (Fin N) K, a (.single ((1 : GL (Fin N) K) : _ ⧸ iwahoriSubgroup₈ K N) 1) x ≠ 0 → x⁻¹ ∈ Δ := IwAux.mem_ring (IwAux.fin (K := K) (N := N)) le

theorem IwahoriModuleEnd.map_op (le : (iwahoriSubgroup₈ K N).toSubmonoid ≤ Δ) (ha : a ∈ IwahoriModuleEnd.ring Δ) (f : M →+ M') {A' : GL (Fin N) K → M' → M'}
    (e : ∀ x ∈ Δ, f (A x m) = A' x (f m)) : f (a.op A m) = a.op A' (f m) :=
  (map_finsuppSum f _ _).trans <| Finsupp.sum_congr fun c hc => by rw [map_zsmul, e _ (((mem_ring le).1 ha).2 _ (by simpa using hc))]
theorem IwahoriModuleEnd.add_op : (a + b).op A m = a.op A m + b.op A m := map_add (IwAux.ev A m) _ _

namespace IsAct
variable (hA : IsAct Δ A)
include hA
theorem onFun : IsAct Δ (onFun A) :=
  ⟨hA.le, fun _ _ _ => funext fun _ => hA.add .., fun _ => funext fun _ => by simp [An.onFun, hA.one],
    fun x hx y hy _ => funext fun _ => by simp [An.onFun, hA.mul x hx y hy, mul_assoc]⟩
variable (hm : ∀ k ∈ iwahoriSubgroup₈ K N, A k m = m)
include hm
theorem op_fixed (ha : a ∈ IwahoriModuleEnd.ring Δ) : ∀ k ∈ iwahoriSubgroup₈ K N, A k (a.op A m) = a.op A m := fun k hk => by
  obtain ⟨e, s⟩ := (IwahoriModuleEnd.mem_ring hA.le).1 ha
  have := IwAux.ev_smul hA hm (x := k⁻¹) (by rw [inv_inv]; exact hA.le hk) s
  rw [inv_inv, ← e, Finsupp.mapDomain_single,
    show k⁻¹ • ((1 : GL (Fin N) K) : _ ⧸ iwahoriSubgroup₈ K N) = (1 : GL (Fin N) K) from QuotientGroup.eq.2 (by simpa using hk)] at this
  exact this.symm
theorem one_op : IwahoriModuleEnd.op 1 A m = m := by
  rw [IwAux.op_eq, Module.End.one_apply, IwAux.ev_single hA hm (by simp), inv_one, hA.one]
theorem mul_op (ha : a ∈ IwahoriModuleEnd.ring Δ) (hb : b ∈ IwahoriModuleEnd.ring Δ) : (a * b).op A m = b.op A (a.op A m) := by
  obtain ⟨e, s⟩ := (IwahoriModuleEnd.mem_ring hA.le).1 ha
  rw [IwAux.op_eq, Module.End.mul_apply, IwAux.eqv_apply e, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [map_zsmul, IwAux.ev_smul hA hm (((IwahoriModuleEnd.mem_ring hA.le).1 hb).2 _ (by simpa using hc)) s]
  rfl
theorem op_T (hx : x ∈ Δ) {ι : Type} [Fintype ι] (r : ι → iwahoriSubgroup₈ K N) (hr : ∀ k ∈ iwahoriSubgroup₈ K N, ∃! i, x * k * (x * r i)⁻¹ ∈ iwahoriSubgroup₈ K N) :
    (IwahoriModuleEnd.T x).op A m = ∑ i, A (x * r i) m := by
  rw [IwAux.op_eq, IwAux.T_eq, IwAux.Reps.hecke_single_eq_sum hr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, IwAux.ev_single hA hm (by rw [inv_inv]; exact mul_mem hx (hA.le (r i).2)), inv_inv]
end IsAct

theorem exists_reps (x : GL (Fin N) K) : ∃ (n : ℕ) (r : Fin n → iwahoriSubgroup₈ K N), ∀ k ∈ iwahoriSubgroup₈ K N, ∃! i, x * k * (x * r i)⁻¹ ∈ iwahoriSubgroup₈ K N :=
  IwAux.exists_reps (IwAux.fin (K := K) (N := N) _)

namespace IwahoriModuleEnd
theorem T_mul {x y : GL (Fin N) K} (hx : x.val.IsDiag) (hy : y.val.IsDiag) (ax : Antitone fun i => ‖x i i‖) (ay : Antitone fun i => ‖y i i‖) :
    T (x * y) = T x * T y := IwAux.hecke_mul_inv_of_good (IwAux.fin (K := K) (N := N)) (IwAux.good hx ax) (IwAux.good hy ay)
theorem U_top (h : N ≤ j) : U N z j = 1 := by
  rw [U, show dg N j z = 1 from Units.ext (by simp [IwAux.stepDiagonal_val, fun i : Fin N => i.2.trans_le h]), IwAux.T_one]
theorem U_pow (hz : ‖(z : K)‖ ≤ 1) (n : ℕ) : U N z j ^ n = U N (z ^ n) j := by
  induction n with
  | zero => rw [pow_zero, pow_zero, U, show dg N j (1 : Kˣ) = 1 from Units.ext (by simp [IwAux.stepDiagonal_val]), IwAux.T_one]
  | succ n ih =>
    have : ‖((z ^ n : Kˣ) : K)‖ ≤ 1 := by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    rw [pow_succ, ih, U, U, ← T_mul IwAux.stepDiagonal_isDiag IwAux.stepDiagonal_isDiag (IwAux.antitone_norm_dg_diag this) (IwAux.antitone_norm_dg_diag hz)]
    refine congrArg T (Units.ext ?_)
    simp only [Units.val_mul, IwAux.stepDiagonal_val, Matrix.diagonal_mul_diagonal, pow_succ, ite_mul_ite, mul_one]
theorem U_comm (hz : ‖(z : K)‖ ≤ 1) (i j) : Commute (U N z i) (U N z j) := by
  simp only [commute_iff_eq, U, ← T_mul IwAux.stepDiagonal_isDiag IwAux.stepDiagonal_isDiag (IwAux.antitone_norm_dg_diag hz) (IwAux.antitone_norm_dg_diag hz)]
  refine congrArg T (Units.ext ?_)
  simp only [Units.val_mul, IwAux.stepDiagonal_val, Matrix.diagonal_mul_diagonal, mul_comm]
theorem U_mem [NeZero N] (hz : ‖(z : K)‖ ≤ 1) : U N z j ∈ ring (mon K N) := Subring.subset_closure ⟨_, stepDiagonal_mem_monoid hz, rfl⟩
end IwahoriModuleEnd
end ArtinAllFields.EF.An
