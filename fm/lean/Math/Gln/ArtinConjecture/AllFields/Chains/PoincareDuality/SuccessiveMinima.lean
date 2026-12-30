import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Hull
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open Filter Function Topology Set
namespace ArtinAllFields.Ch.PD.SuccessiveMinimaFlag
open Cut (rk rk_le pre)
variable {K V : Type} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} {N m i t u : ℕ} {ev : (Fin N → K) → V →ₗ[ℝ] ℝ}
  {q : GeneralLinearOver K N → CoordSubspace K N → V} {Δ : Subgroup (GeneralLinearOver K N)} {Λ : Submodule ℤ (Fin N → K)} {F : CoordSubspace K N} {v : FibreVertex₂ K N} {x : Fin N → K} {P Q : X} {a b : ℝ} {j j' : ℤ}

def pw (t : ℕ) (j : ℤ) : ℝ := (t + 2) ^ j

theorem one_lt (t : ℕ) : 1 < (t + 2 : ℝ) := by norm_cast; omega
theorem geomSeq_pos : 0 < pw t j := by unfold pw; positivity
theorem geomSeq_mono (l : j ≤ j') : pw t j ≤ pw t j' := zpow_le_zpow_right₀ (one_lt t).le l
theorem geomSeq_succ : pw t (j + 1) = pw t j * (t + 2) := zpow_add_one₀ (by positivity) _
theorem geomSeq_mul_le_of_lt (l : j < j') : pw t j * (t + 2) ≤ pw t j' := geomSeq_succ.ge.trans (geomSeq_mono l)

theorem eventually_pw_neg_le_and_le_pw (t) (a0 : 0 < a) (b) : ∀ᶠ n : ℕ in atTop, pw t (-n) ≤ a ∧ b ≤ pw t n := by
  have k := (tendsto_pow_atTop_atTop_of_one_lt (one_lt t)).eventually_ge_atTop
  filter_upwards [k a⁻¹, k b] with n u v
  simpa [pw, v] using inv_le_of_inv_le₀ a0 u

def st (N i : ℕ) : ℕ := (3 * N + 9) * i
def idx (F : CoordSubspace K N) (i : ℕ) : ℕ := st N i + N + 4 + rk F
def ep (N m u k : ℕ) : ℤ := 2 * k + if k < 3 * N + 9 then -(u : ℤ) else if st N m ≤ k then u else 0

def thr (m u : ℕ) (F : CoordSubspace K N) (i : ℕ) : ℤ := ep N m u (idx F i) + 1

def lv (N m : ℕ) (j : ℤ) : ℕ := min m (j.toNat / (6 * N + 18))

@[simp] theorem st_zero : st N 0 = 0 := rfl
theorem st_le (N) (l : i ≤ m) : st N i ≤ st N m := Nat.mul_le_mul_left _ l
theorem st_lt (N) (l : i < m) : st N i + (3 * N + 9) ≤ st N m := st_le N l
theorem level_mono₃ (l : j ≤ j') : lv N m j ≤ lv N m j' := min_le_min_left _ (Nat.div_le_div_right (by omega))

theorem level_eq_of_bounds (l : i ≤ m) (a : i = 0 ∨ 2 * st N i ≤ j) (b : i = m ∨ j < 2 * st N i + 6 * N + 18) : lv N m j = i := by
  have k (i : ℕ) : i ≤ j.toNat / (6 * N + 18) ↔ 2 * st N i ≤ j.toNat := by rw [Nat.le_div_iff_mul_le (by omega), st]; ring_nf
  have e : st N (i + 1) = st N i + (3 * N + 9) := rfl
  unfold lv; generalize j.toNat / _ = d at k
  have := k i; have := k (i + 1); omega

theorem thr_eq_of_pos_of_lt (lo : 0 < i) (hi : i < m) : thr m u F i = 2 * st N i + 2 * N + 9 + 2 * rk F := by
  have := st_lt N lo; have := st_lt N hi; have := rk_le F
  unfold thr ep idx; split_ifs <;> omega

theorem thr_zero_add_le_and_le_thr_self (m u) [NeZero m] (F : CoordSubspace K N) : thr m u F 0 + u ≤ 4 * N + 9 ∧ 2 * st N m + u ≤ thr m u F m := by
  have := st_lt N (NeZero.pos m); have := rk_le F; have := st_zero (N := N)
  unfold thr ep idx; split_ifs <;> omega

theorem eventually_thr_zero_le_neg_and_le_thr (N m n : ℕ) [NeZero m] : ∀ᶠ u in atTop, ∀ F : CoordSubspace K N, thr m u F 0 ≤ -n ∧ n ≤ thr m u F m :=
  (eventually_ge_atTop (n + 4 * N + 9)).mono fun u l F => by have := thr_zero_add_le_and_le_thr_self m u F; omega

theorem lv_thr_eq_self [NeZero m] (l : i ≤ m) : lv N m (thr m u F i) = i := by
  have := thr_zero_add_le_and_le_thr_self m u F; have := rk_le F; have := thr_eq_of_pos_of_lt (i := i) (m := m) (u := u) (F := F)
  obtain rfl | rfl | k : i = 0 ∨ i = m ∨ 0 < i ∧ i < m := by omega
  all_goals apply level_eq_of_bounds l <;> omega

theorem bd_nil [NeZero N] : (fib K N m).bd [] := ⟨⊤, .inl ⟨top_ne_bot, by simp [Shares]⟩⟩

variable (ev Λ) in
abbrev SuccessiveMinimaSubspace (t : ℕ) (Q : X) (j : ℤ) : CoordSubspace K N := sv ev Λ Q (pw t j)

theorem sv_le_sv_of_le (l : a ≤ b) : sv ev Λ Q a ≤ sv ev Λ Q b := Submodule.span_mono fun _ m => ⟨m.1, m.2.trans l⟩
theorem successiveMinimaSubspace_mono (l : j ≤ j') : SuccessiveMinimaSubspace ev Λ t Q j ≤ SuccessiveMinimaSubspace ev Λ t Q j' := sv_le_sv_of_le (geomSeq_mono l)

theorem auxiliaryValue_le : sv ev Λ Q a ≤ F ↔ ∀ x ∈ Λ, x ∉ F → a < ev x Q :=
  Submodule.span_le.trans ⟨fun k _ l n => not_le.1 fun e => n (k ⟨l, e⟩), fun k x m => by_contra fun n => (k x m.1 n).not_ge m.2⟩

theorem hull_ev_le {s} (p : P ∈ hull s) (k : ∀ Q ∈ s, ev x Q.1 ≤ a) : ev x P ≤ a := hull_min ((convex_Iic a).linear_preimage (ev x)) k p
theorem hull_lt_ev {s} (p : P ∈ hull s) (k : ∀ Q ∈ s, a < ev x Q.1) : a < ev x P := hull_min ((convex_Ioi a).linear_preimage (ev x)) k p

theorem ev_span {A : Set (Fin N → K)} {P : ℕ → _ → Prop} (k : ∀ x ∈ A, ∀ᶠ n in atTop, P n x) :
    ∀ᶠ n in atTop, Submodule.span K A ≤ .span K {x | x ∈ A ∧ P n x} := by
  obtain ⟨S, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) A).1 (IsNoetherian.noetherian _)
  exact (S.eventually_all.2 fun x m => k x (sub m)).mono fun n k => e.le.trans (Submodule.span_mono fun x m => ⟨sub m, k x m⟩)

theorem ev_lat [CharZero K] (L : IsLat Δ Λ) {P : ℕ → _ → Prop} (k : ∀ x ∈ F, ∀ᶠ n in atTop, P n x) : ∀ᶠ n in atTop, F ≤ .span K {x | x ∈ Λ ∧ P n x} := by
  filter_upwards [ev_span (A := {x | x ∈ Λ ∧ x ∈ F}) fun x m => k x m.2] with n k x m
  obtain ⟨c, c0, l⟩ := L.full x
  rw [← Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := K)).2 c0), Nat.cast_smul_eq_nsmul]
  exact Submodule.span_mono (by grind) (k (Submodule.subset_span ⟨l, nsmul_mem m c⟩))

variable (ev) in
def IsComparableFormList (t : ℕ) (s : List X) : Prop := ∀ P ∈ s, ∀ Q ∈ s, ∀ x, ev x P.1 ≤ (t + 2) * ev x Q.1

variable (ev Λ) in
def IsFwd (m t : ℕ) (f : X → FibreVertex₂ K N) : Prop := ∀ Q j, (SuccessiveMinimaSubspace ev Λ t Q j, lv N m j) ∈ (f Q).fl

section
variable {f : X → FibreVertex₂ K N} {s : List X} (lab : IsFwd ev Λ m t f) (k : IsComparableFormList ev t s) (hQ : Q ∈ s)
include k hQ

theorem IsComparableFormList.ev_le (p : P ∈ s) (l : j < j') (e : ev x Q ≤ pw t j) : ev x P ≤ pw t j' :=
  (k P p Q hQ x).trans (le_trans (by rw [mul_comm]; gcongr) (geomSeq_mul_le_of_lt l))

theorem IsComparableFormList.le (p : P ∈ s) (l : j < j') : SuccessiveMinimaSubspace ev Λ t Q j ≤ SuccessiveMinimaSubspace ev Λ t P j' := Submodule.span_mono fun _ m => ⟨m.1, k.ev_le hQ p l m.2⟩

include lab

theorem IsFwd.shares (l : i ≤ m) (d : ℕ) (hd : d ≤ 4 * N + 10) :
    ∃ j : ℤ, 2 * st N i + d ≤ j ∧ j ≤ 2 * st N i + d + 2 * N ∧ Shares (s.map f) (SuccessiveMinimaSubspace ev Λ t Q j, i) := by
  obtain ⟨j, a, b, e⟩ : ∃ j : ℤ, 2 * st N i + d ≤ j ∧ j ≤ 2 * st N i + d + 2 * N ∧ SuccessiveMinimaSubspace ev Λ t Q (j + 1) ≤ SuccessiveMinimaSubspace ev Λ t Q (j - 1) := by
    generalize (2 * st N i + d : ℤ) = j
    by_contra! no
    have up (n : ℕ) (l : n ≤ N + 1) : n ≤ rk (SuccessiveMinimaSubspace ev Λ t Q (j + 2 * n - 1)) := by
      induction n with
      | zero => omega
      | succ n ih =>
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          ((lt_of_le_not_ge (successiveMinimaSubspace_mono (by omega)) (no (j + 2 * n) (by omega) (by omega))).trans_le (successiveMinimaSubspace_mono (by omega))))
    simpa using (up _ le_rfl).trans (rk_le _)
  refine ⟨j, a, b, List.forall_mem_map.2 fun P p => ?_⟩
  have e : SuccessiveMinimaSubspace ev Λ t P j = SuccessiveMinimaSubspace ev Λ t Q j :=
    le_antisymm ((k.le p hQ (by omega)).trans (e.trans (successiveMinimaSubspace_mono (by omega)))) ((successiveMinimaSubspace_mono (by omega)).trans (e.trans (k.le hQ p (by omega))))
  simpa only [e, level_eq_of_bounds (N := N) (j := j) l (by omega) (by omega)] using lab P j

theorem IsFwd.ok : (fib K N m).ok (s.map f) := fun _ _ l => let ⟨_, e⟩ := lab.shares k hQ l.le _ le_rfl; ⟨_, e.2.2⟩

theorem IsFwd.bot : ∃ E, SuccessiveMinimaSubspace ev Λ t Q 0 ≤ E ∧ Shares (s.map f) (E, 0) :=
  let ⟨_, _, _, e⟩ := lab.shares k hQ m.zero_le 0 (by omega); ⟨_, successiveMinimaSubspace_mono (by omega), e⟩

theorem IsFwd.top : ∃ E, E ≤ SuccessiveMinimaSubspace ev Λ t Q (2 * st N m + 2 * N) ∧ Shares (s.map f) (E, m) :=
  let ⟨_, _, _, e⟩ := lab.shares k hQ le_rfl 0 (by omega); ⟨_, successiveMinimaSubspace_mono (by omega), e⟩

end

def below (v : FibreVertex₂ K N) (k : ℕ) : CoordSubspace K N := sSup {F | ∃ i, (F, i) ∈ v.fl ∧ idx F i < k}

theorem below_idx (k : (F, i) ∈ v.fl) : below v (idx F i + 1) = F := by
  refine le_antisymm (sSup_le fun E ⟨j, a, b⟩ => (v.chain.total a k).elim (·.1) fun l => (Submodule.eq_of_le_of_finrank_le l.1 ?_).ge) (le_sSup ⟨i, k, by omega⟩)
  have : st N i ≤ st N j := st_le N l.2
  change rk E ≤ rk F
  unfold idx at b; omega

theorem below_smul (γ : GeneralLinearOver K N) (k) : below (γ • v) k = CoordSubspace.move γ (below v k) := by
  rw [Cut.move_eq, below, below, OrderIso.map_sSup_eq_sSup_symm_preimage]; simp [Cut.mem_smul, idx]

variable [MulAction (GeneralLinearOver K N) X] (h : IsForms X ev q)

def back (m t u : ℕ) (v : FibreVertex₂ K N) : X := ⟨∑ k ∈ .range (st N m + 2 * N + 6), pw t (ep N m u k) • q v.g (below v k), by
  rw [Finset.sum_range_succ', add_comm]
  refine h.add_mem _ geomSeq_pos _ (by simpa [below] using h.q_bot _) _ fun x => ?_
  simp only [map_sum, map_smul]; exact Finset.sum_nonneg fun _ _ => mul_nonneg geomSeq_pos.le (h.q_nonneg ..)⟩

theorem ev_back : ev x (back h m t u v) = ∑ k ∈ .range (st N m + 2 * N + 6), pw t (ep N m u k) * ev x (q v.g (below v k)) := by simp [back]

theorem surj (γ : GeneralLinearOver K N) (x : Fin N → K) : ∃ y, γ.val.mulVec y = x := Matrix.mulVec_surjective_iff_isUnit.2 γ.isUnit x

theorem back_smul (γ : GeneralLinearOver K N) : back h m t u (γ • v) = γ • back h m t u v := Subtype.ext (h.ext _ _ fun x => by
  obtain ⟨x, rfl⟩ := surj γ x
  simp only [h.ev_smul, ev_back, below_smul, show (γ • v).g = γ * v.g from rfl, h.q_smul])

theorem back_le (k : (F, i) ∈ v.fl) (hx : x ∈ F) : ∀ᶠ t in atTop, ∀ u, ev x (back h m t u v) ≤ pw t (thr m u F i) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ k ∈ .range (st N m + 2 * N + 6), ev x (q v.g (below v k)))] with t l u
  rw [ev_back, thr, geomSeq_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l.trans (by simp)) geomSeq_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  obtain l | l := lt_or_ge (idx F i) n
  · simp [h.q_zero v.g (below v n) x ((le_sSup ⟨i, k, l⟩ : F ≤ below v n) hx)]
  · exact mul_le_mul_of_nonneg_right (geomSeq_mono (by unfold ep; split_ifs <;> omega)) (h.q_nonneg ..)

def Good (Λ : Submodule ℤ (Fin N → K)) (m t : ℕ) (s : List (FibreVertex₂ K N)) : Prop := ∀ F i, i ≤ m → Shares s (F, i) → ∀ u u',
  ∀ P ∈ hull (s.map (back h m t u) ++ s.map (back h m t u')), ∀ j,
    (thr m u F i ≤ j → thr m u' F i ≤ j → F ≤ SuccessiveMinimaSubspace ev Λ t P j) ∧ (j ≤ thr m u F i → j ≤ thr m u' F i → SuccessiveMinimaSubspace ev Λ t P j ≤ F)

include h

theorem isSmall (t) : IsSmall (GeneralLinearOver K N) (IsComparableFormList (X := X) ev t) where
  act γ s k := List.forall_mem_map.2 fun P p => List.forall_mem_map.2 fun Q q x => by
    obtain ⟨x, rfl⟩ := surj γ x
    simpa only [h.ev_smul] using k P p Q q x
  near P := (h.near _ (one_lt t) P).imp fun _ k => ⟨k.1, fun _ m P p Q q => k.2 P (m P p) Q (m Q q)⟩

variable (L : IsLat Δ Λ)
include L

theorem lt_back (k : (F, i) ∈ v.fl) (l : i ≤ m) : ∀ᶠ t in atTop, ∀ u, ∀ x ∈ Λ, x ∉ F → pw t (thr m u F i) < ev x (back h m t u v) := by
  obtain ⟨c, c0, hc⟩ := h.q_pos v.g F Λ L.fg
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const c0).eventually_ge_atTop 1] with t lt u x a b
  rw [ev_back]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := idx F i + 1) (fun _ _ => mul_nonneg geomSeq_pos.le (h.q_nonneg ..)) (Finset.mem_range.2 ?_))
  · rw [below_idx k]
    refine lt_of_lt_of_le ?_ (mul_le_mul (geomSeq_mul_le_of_lt (j := thr m u F i) (by unfold thr ep; split_ifs <;> omega)) (hc x a b) c0.le geomSeq_pos.le)
    rw [mul_assoc]; exact lt_mul_right geomSeq_pos (by linarith)
  · have := st_le N l; have := rk_le F; unfold idx; omega

theorem pre_sv_smul_eq_sv {γ} (m : γ ∈ Δ) : pre γ (sv ev Λ (γ • Q) a) = sv ev Λ Q a := by
  rw [OrderIso.apply_eq_iff_eq_symm_apply, ← Cut.move_eq, CoordSubspace.move_coe, sv, sv, Submodule.map_span]
  refine congrArg _ (Subset.antisymm (fun x k => ?_) (image_subset_iff.2 fun x k => ⟨L.stable γ m x k.1, (h.ev_smul ..).trans_le k.2⟩))
  obtain ⟨x, rfl⟩ := surj γ x
  exact ⟨x, ⟨by simpa using L.stable _ (inv_mem m) _ k.1, (h.ev_smul ..).ge.trans k.2⟩, rfl⟩

theorem exists_fwd (neat : IsNeat Δ) (m t) : ∃ f : X → FibreVertex₂ K N, (∀ (γ : Δ) Q, f (γ • Q) = γ • f Q) ∧ IsFwd ev Λ m t f :=
  (Fn.eqv_choice (G := Δ) (X := X) (Z := FibreVertex₂ K N) (· • ·) (· • ·) (one_smul _) mul_smul mul_smul (fun Q v => ∀ j, (SuccessiveMinimaSubspace ev Λ t Q j, lv N m j) ∈ v.fl)
    (fun γ Q v k j => by simpa only [Subgroup.smul_def, Cut.mem_smul, pre_sv_smul_eq_sv h L γ.2] using k j)
    fun Q => ⟨⟨1, _, Monotone.isChain_range (f := fun j => (SuccessiveMinimaSubspace ev Λ t Q j, lv N m j)) fun _ _ l => ⟨successiveMinimaSubspace_mono l, level_mono₃ l⟩⟩, fun j => ⟨j, rfl⟩,
      fun γ e => by rw [(h.proper Δ neat).free γ Q e, one_smul]⟩).imp fun _ => And.symm

theorem bdd (t) {B : Set X} (cp : IsCompact B) : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ B, SuccessiveMinimaSubspace ev Λ t Q (-n) = ⊥ ∧ SuccessiveMinimaSubspace ev Λ t Q n = ⊤ :=
  let ⟨_, a, R, k⟩ := h.bdd Δ Λ L B cp
  (eventually_pw_neg_le_and_le_pw t a R).mono fun _ l Q m => ⟨eq_bot_mono (sv_le_sv_of_le l.1) (k Q m).1, eq_top_mono (sv_le_sv_of_le l.2) (k Q m).2⟩

theorem ev_good [CharZero K] (m) (s : List (FibreVertex₂ K N)) : ∀ᶠ t in atTop, ∀ γ : Δ, Good h Λ m t (s.map (γ • ·)) := by
  suffices k : ∀ᶠ t in atTop, Good h Λ m t s from k.mono fun t g ⟨γ, k⟩ F i l sh u u' P p j => by
    obtain ⟨P, rfl⟩ := MulAction.surjective γ P
    have := g _ i l (Cut.shares_smul.1 sh) u u' P ((h.hull_smul γ).1 (by simpa [comp_def, back_smul] using p)) j
    rw [SuccessiveMinimaSubspace, ← pre_sv_smul_eq_sv h L k] at this
    simpa only [thr, idx, Cut.rk_pre, OrderIso.le_iff_le] using this
  obtain rfl | ne := eq_or_ne s []
  · simp [Good]
  have fin : {l : CoordSubspace K N × ℕ | l.2 ≤ m ∧ Shares s l}.Finite := (((finite_Iic (st N m + 2 * N + 6)).image (below (s.head ne))).prod (finite_Iic m)).subset
    fun l k => ⟨⟨idx l.1 l.2 + 1, by have := st_le N k.1; have := rk_le l.1; rw [mem_Iic, idx]; omega, below_idx (k.2 _ (s.head_mem ne))⟩, k.1⟩
  filter_upwards [fin.eventually_all.2 fun l k => ev_lat L fun x hx => s.finite_toSet.eventually_all.2 fun v hv => back_le (m := m) h (k.2 v hv) hx,
    fin.eventually_all.2 fun l k => s.finite_toSet.eventually_all.2 fun v hv => lt_back h L (k.2 v hv) k.1] with t a b F i l sh u u' P p j
  refine ⟨fun l₁ l₂ => (a (F, i) ⟨l, sh⟩).trans (Submodule.span_mono fun x k => ⟨k.1, hull_ev_le p ?_⟩), fun l₁ l₂ => auxiliaryValue_le.2 fun x hx nm => hull_lt_ev p ?_⟩ <;>
    simp only [List.forall_mem_append, List.forall_mem_map]
  · constructor <;> exact fun v hv => (k.2 v hv _).trans (geomSeq_mono ‹_›)
  · constructor <;> exact fun v hv => (b (F, i) ⟨l, sh⟩ v hv _ x hx nm).trans_le' (geomSeq_mono ‹_›)

end ArtinAllFields.Ch.PD.SuccessiveMinimaFlag
