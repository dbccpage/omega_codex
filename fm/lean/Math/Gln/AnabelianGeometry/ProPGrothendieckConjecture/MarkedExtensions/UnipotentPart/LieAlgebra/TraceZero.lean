import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Module Submodule
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
def vectorFlag (Y : End K V) (v : V) : ℕ → Submodule K V
  | 0 => ⊥
  | k + 1 => span K {v} ⊔ (vectorFlag Y v k).map Y
theorem o2_mono (Y : End K V) (v : V) : Monotone (vectorFlag Y v) := monotone_nat_of_le_succ fun k => by
  induction k with
  | zero => exact bot_le
  | succ k h => exact sup_le_sup_left (Submodule.map_mono h) _
variable {L : Set (End K V)} {Y : End K V} {v : V} (br : ∀ X ∈ L, X * Y - Y * X ∈ L) (h : ∀ X ∈ L, ∃ c : K, X - c • Y ∈ L ∧ (X - c • Y) v = 0)
include br h
theorem o2_tri (k : ℕ) : ∀ X ∈ L, X v = 0 → ∀ μ : K, X * Y - Y * X - μ • Y ∈ L → (X * Y - Y * X - μ • Y) v = 0 → ∀ w ∈ vectorFlag Y v (k + 1), X w - (k * μ) • w ∈ vectorFlag Y v k := by
  induction k with
  | zero =>
    intro X _ o μ _ _ w m
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 (by simpa [vectorFlag] using m)
    simp [o]
  | succ k ih =>
    intro X m o μ m' o' w u
    obtain ⟨_, a', _, ⟨w, b, rfl⟩, rfl⟩ := mem_sup.1 u
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 a'
    obtain ⟨c, c1, c2⟩ := h _ (br _ m')
    have := add_mem (add_mem (mem_sup_left (smul_mem _ (-(((k : K) + 1) * μ * a)) (mem_span_singleton_self v))) (mem_sup_right (mem_map_of_mem (f := Y) (ih X m o μ m' o' w b))))
      (add_mem (o2_mono Y v k.le_succ (ih _ m' o' c c1 c2 w b)) (smul_mem _ (k * c) b))
    convert this using 1
    · rfl
    simp only [map_add, map_smul, o, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, End.mul_apply]
    push_cast
    module
theorem o2_alg [IsAlgClosed K] [CharZero K] [FiniteDimensional K V] (y : Y ∈ L) (v0 : v ≠ 0)
    (tr : ∀ (W : Submodule K V) (s : ∀ X ∈ L, ∀ w ∈ W, X w ∈ W) X m, LinearMap.trace K W (LinearMap.restrict X (s X m)) = 0) : ∃ u ≠ 0, ∀ X ∈ L, X u = 0 := by
  by_cases o : Y v = 0
  · exact ⟨v, v0, fun X m => let ⟨c, _, e⟩ := h X m; by simpa [o] using e⟩
  have st : ∀ W : Submodule K V, (∀ w ∈ W, Y w ∈ W) → (∀ X ∈ L, X v = 0 → ∀ w ∈ W, X w ∈ W) → ∀ X ∈ L, ∀ w ∈ W, X w ∈ W := fun W a b X m w u =>
    let ⟨c, e, f⟩ := h X m; by simpa using add_mem (b _ e f w u) (smul_mem _ c (a w u))
  have mw := fun w => mem_iSup_of_directed (x := w) _ (o2_mono Y v).directed_le
  have s := st (⨆ k, vectorFlag Y v k) (fun w u => let ⟨k, u⟩ := (mw w).1 u; (mw _).2 ⟨k + 1, mem_sup_right (mem_map_of_mem u)⟩) fun X m e w u => by
    obtain ⟨k, u⟩ := (mw w).1 u
    obtain ⟨c, c1, c2⟩ := h _ (br _ m)
    exact (mw _).2 ⟨k, by simpa using add_mem (o2_tri br h k X m e c c1 c2 w (o2_mono Y v k.le_succ u)) (smul_mem _ (k * c) u)⟩
  have z : ∀ X ∈ L, X v = 0 → X (Y v) = 0 := fun X m e => by
    obtain ⟨c, c1, c2⟩ := h _ (br _ m)
    have c3 : X (Y v) = c • Y v := by simpa [e, sub_eq_zero] using c2
    have t := tr _ s X m
    rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)] at t
    have r := fun a => (Polynomial.mem_roots (LinearMap.charpoly_monic (X.restrict (s X m))).ne_zero).trans (End.hasEigenvalue_iff_isRoot_charpoly _ a).symm
    obtain ⟨R, f⟩ := Multiset.exists_cons_of_mem ((r c).2 (End.hasEigenvalue_of_hasEigenvector (x := ⟨Y v, (mw _).2 ⟨2, mem_sup_right (mem_map_of_mem (mem_sup_left (mem_span_singleton_self v)))⟩⟩)
      ⟨End.mem_eigenspace_iff.2 (Subtype.ext c3), fun e => o (congrArg Subtype.val e)⟩))
    obtain ⟨N, n⟩ := (AddSubmonoid.multiples c).multiset_sum_mem R fun a u => by
      obtain ⟨⟨w, w1⟩, w2⟩ := ((r a).1 (f ▸ Multiset.mem_cons_of_mem u)).exists_hasEigenvector
      have w3 : X w = a • w := congrArg Subtype.val w2.apply_eq_smul
      obtain ⟨k, u⟩ := (mw w).1 w1
      by_contra n
      refine w2.2 (Subtype.ext (?_ : w = 0))
      clear w2 w1
      induction k with
      | zero => exact u
      | succ k ih =>
        have := o2_tri br h k X m e c c1 c2 w u
        rw [w3, ← sub_smul] at this
        exact ih ((smul_mem_iff _ (sub_ne_zero.2 fun e => n ⟨k, by simp [e]⟩)).1 this)
    rw [f, Multiset.sum_cons, ← n] at t
    rw [c3, (mul_eq_zero.1 (show ((N : K) + 1) * c = 0 by simpa [add_mul, add_comm] using t)).resolve_left (Nat.cast_add_one_ne_zero N), zero_smul]
  let Z : Submodule K V := ⨅ X ∈ L, ⨅ _ : X v = 0, LinearMap.ker X
  have mz : ∀ w, w ∈ Z ↔ ∀ X ∈ L, X v = 0 → X w = 0 := fun w => by simp [Z]
  have : Nontrivial Z := ⟨⟨v, (mz v).2 fun _ _ e => e⟩, 0, fun e => v0 (congrArg Subtype.val e)⟩
  obtain ⟨c, e⟩ := End.exists_eigenvalue (Y.restrict (p := Z) (q := Z) fun w u => (mz _).2 fun X m e => by
    simpa [(mz w).1 u X m e] using (mz w).1 u _ (br X m) (by simp [e, z X m e]))
  obtain ⟨⟨u, u1⟩, u2⟩ := e.exists_hasEigenvector
  have u3 : Y u = c • u := congrArg Subtype.val u2.apply_eq_smul
  have u0 : u ≠ 0 := fun e => u2.2 (Subtype.ext e)
  have k : ∀ w ∈ span K {u}, Y w = c • w := fun w m => by
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
    rw [map_smul, u3, smul_comm]
  have s' := st (span K {u}) (fun w m => k w m ▸ smul_mem _ c m) fun X m e w n => by
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 n
    simp [(mz u).1 u1 X m e]
  have t := tr _ s' Y y
  rw [show Y.restrict (s' Y y) = c • LinearMap.id from LinearMap.ext fun w => Subtype.ext (k w w.2)] at t
  obtain rfl : c = 0 := by simpa [finrank_span_singleton u0] using t
  exact ⟨u, u0, fun X m => let ⟨d, e, f⟩ := h X m; by simpa [u3] using (mz u).1 u1 _ e f⟩
end
variable {p : ℕ} [Fact p.Prime]
theorem o2_root {ζ : PadicAlgCl p} (f : IsOfFinOrder ζ) (h : ‖ζ - 1‖ < ‖(p : ℚ_[p])‖) : ζ = 1 := by
  by_contra n
  obtain ⟨q, hq, m, e⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have pw : ∀ i, ‖ζ ^ i - 1‖ ≤ ‖ζ - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show ζ ^ (i + 1) - 1 = ζ * (ζ ^ i - 1) + (ζ - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_mul, f.norm_eq_one, one_mul]) le_rfl)
  have z := ((IsPrimitiveRoot.orderOf ζ).pow f.orderOf_pos (e.trans (mul_comm _ _))).geom_sum_eq_zero hq.one_lt
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range q) (f := fun i => (ζ ^ m) ^ i - 1) (norm_nonneg (ζ - 1)) fun i _ => by rw [← pow_mul]; exact pw _
  rw [Finset.sum_sub_distrib, z, zero_sub, norm_neg, Finset.sum_const, Finset.card_range, nsmul_one, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap'] at this
  replace := this.trans_lt h
  have l := Padic.norm_natCast_lt_one_iff.1 (this.trans Padic.norm_p_lt_one)
  rw [← (Nat.prime_dvd_prime_iff_eq Fact.out hq).1 l] at this
  exact this.false
theorem o2_det {n : Type} [Fintype n] [DecidableEq n] {s : ℕ → PadicAlgCl p} {B : ℕ → Matrix n n (PadicAlgCl p)} {A} (s0 : ∀ k, s k ≠ 0) (hs : Tendsto s atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 A))
    (f : ∀ᶠ k in atTop, IsOfFinOrder (1 + s k • B k).det) : A.trace = 0 := by
  obtain ⟨R, e⟩ : ∃ R : C(PadicAlgCl p × Matrix n n (PadicAlgCl p), PadicAlgCl p), ∀ z, (1 + z.1 • z.2).det = 1 + z.2.trace * z.1 + R z * z.1 ^ 2 := by
    have := Matrix.det_one_add_smul (ContinuousMap.fst : C(PadicAlgCl p × Matrix n n (PadicAlgCl p), _)) (.of fun i j => ⟨fun z => z.2 i j, by fun_prop⟩)
    generalize Polynomial.eval (ContinuousMap.fst : C(PadicAlgCl p × Matrix n n (PadicAlgCl p), _)) _ = R at this
    refine ⟨R, fun z => ?_⟩
    replace := congrArg (ContinuousMap.evalAlgHom ℤ _ z) this
    rw [AlgHom.map_det] at this
    convert this using 2
    · ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl
    · simp [Matrix.trace]
  have t := hs.prodMk_nhds hB
  have d : Tendsto (fun k => ‖(1 + s k • B k).det - 1‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Continuous.tendsto (f := fun z : PadicAlgCl p × Matrix n n (PadicAlgCl p) => ‖(1 + z.1 • z.2).det - 1‖) (by fun_prop) _).comp t
  refine tendsto_nhds_unique_of_eventuallyEq ((continuous_id.matrix_trace.tendsto A).comp hB) (by simpa using (((R.2.tendsto _).comp t).mul hs).neg) ?_
  filter_upwards [f, d.eventually (gt_mem_nhds (norm_pos_iff.2 (NeZero.ne (p : ℚ_[p]))))] with k a b
  have := (e (s k, B k)).symm.trans (o2_root a b)
  exact mul_right_cancel₀ (s0 k) (by dsimp; linear_combination this)
end ProPGrothendieck.MarkedExtensions₂.B
