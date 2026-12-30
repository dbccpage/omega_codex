import Gln.GaussianModel.Ramanujan.Laminations.Germs.Poles

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct

section

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] {M V : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup V]
  [Module X.A V] {J J' : Ideal X.A} {x y : X.Point} {m : M} {v : V}

theorem tmul_eq_zero_of_mem (h : m ∈ (J • ⊤ : Submodule X.A M)) (z : ∀ a ∈ J, a • v = 0) : v ⊗ₜ[X.A] m = 0 :=
  Submodule.smul_induction_on h (fun a h n _ => by rw [← smul_tmul, z a h, zero_tmul]) fun _ _ a b => by rw [tmul_add, a, b, add_zero]

theorem FlatOn.smul_mem_of_tmul (flat : X.FlatOn {x} M) (h : v ⊗ₜ[X.A] m = 0) (l : ∀ a : X.A, a • v = 0 → a ∈ J) :
    ∃ a ∉ x.ideal, a • m ∈ (J • ⊤ : Submodule X.A M) := by
  let K : Ideal X.A := (LinearMap.toSpanSingleton X.A V v).ker
  have i : X.InjOn {x} (K.liftQ (.toSpanSingleton X.A V v) le_rfl) := .of_injective (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl))
  obtain ⟨a, ha, e⟩ := injOn_iff.1 (flat.injOn_rTensor i) x rfl (Ideal.Quotient.mk K 1 ⊗ₜ m) ((congrArg (· ⊗ₜ[X.A] m) (one_smul X.A v)).trans h)
  have := congrArg (quotTensorEquivQuotSMul M K) e
  rw [map_smul, quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  exact ⟨a, ha, Submodule.smul_mono_left (show K ≤ J from l) this⟩

private theorem smul_mk {a b : X.A} : a • (Submodule.Quotient.mk b : X.A ⧸ J) = 0 ↔ a * b ∈ J := Submodule.Quotient.mk_eq_zero J (x := a * b)

theorem FlatOn.smul_mem_inf (flat : X.FlatOn {x} M) (h : m ∈ (J • ⊤ : Submodule X.A M)) (h' : m ∈ (J' • ⊤ : Submodule X.A M)) :
    ∃ a ∉ x.ideal, a • m ∈ ((J ⊓ J') • ⊤ : Submodule X.A M) := by
  refine flat.smul_mem_of_tmul (V := (X.A ⧸ J) × X.A ⧸ J') (v := (Submodule.Quotient.mk 1, 0) + (0, Submodule.Quotient.mk 1)) ?_ fun a => ?_
  · rw [add_tmul, tmul_eq_zero_of_mem h, tmul_eq_zero_of_mem h', add_zero] <;>
      simp +contextual only [Prod.smul_mk, Prod.mk_eq_zero, smul_mk, mul_one, smul_zero, and_self, implies_true]
  · simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.smul_mk, Prod.mk_eq_zero, smul_mk, mul_one]; exact id

theorem smul_mem_smul_top {t : X.A} (l : ∀ a ∈ J, t * a ∈ J') (h : m ∈ (J • ⊤ : Submodule X.A M)) : t • m ∈ (J' • ⊤ : Submodule X.A M) :=
  Submodule.smul_induction_on h (fun a h n _ => mul_smul t a n ▸ Submodule.smul_mem_smul (l a h) trivial) fun _ _ a b => by
    rw [smul_add]; exact add_mem a b

theorem FlatOn.smul_mem_colon (flat : X.FlatOn {x} M) {t u : X.A} (h : u • m ∈ (J • ⊤ : Submodule X.A M)) (l : ∀ a, u * a ∈ J → t * a ∈ J) :
    ∃ a ∉ x.ideal, a • t • m ∈ (J • ⊤ : Submodule X.A M) := by
  obtain ⟨a, ha, e⟩ := flat.smul_mem_of_tmul (J := Submodule.comap (LinearMap.mulLeft X.A t) J) (v := u • (Submodule.Quotient.mk 1 : X.A ⧸ J))
    ((smul_tmul ..).trans (tmul_eq_zero_of_mem h fun a h => smul_mk.2 (by simpa))) fun a h => l a (by rwa [smul_smul, smul_mk, mul_one, mul_comm] at h)
  exact ⟨a, ha, smul_comm t a m ▸ smul_mem_smul_top (fun _ h => h) e⟩

theorem Point.exists_witness [IsNoetherianRing X.A] (y : X.Point) (J : Ideal X.A) :
    ∃ t : X.Form, t.val ∉ y.ideal ∧ ∀ (u : X.Form) a, u.val ∉ y.ideal → u.val * a ∈ J → t.val * a ∈ J := by
  obtain ⟨t, ht, max⟩ := exists_maximalFor_of_wellFoundedGT (fun t : X.Form => t.val ∉ y.ideal)
    (fun t => Submodule.comap (LinearMap.mulLeft X.A t.val) J) ⟨1, y.ideal.one_notMem⟩
  exact ⟨t, ht, fun u a hu h => @max (t * u) (y.isPrime.mul_notMem ht hu)
    (fun b h => (mul_right_comm t.val b u.val ▸ J.mul_mem_right u.val h : t.val * u.val * b ∈ J)) a
    (mul_assoc t.val u.val _ ▸ J.mul_mem_left t.val h : t.val * u.val * _ ∈ J)⟩

namespace Covering

variable (C : X.Covering Γ) {γ : Γ}

theorem exists_inf_eq {R : Type} [CommRing R] [IsNoetherianRing R] {J : Ideal R} {a b : R} (e : a * b ∈ J) :
    ∃ n : ℕ, (J ⊔ .span {a ^ n}) ⊓ (J ⊔ .span {b}) = J := by
  obtain ⟨n, d⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R› ⟨fun n => Submodule.comap (LinearMap.mulLeft R (a ^ n)) J,
    fun i j l c h => J.mem_of_dvd (mul_dvd_mul_right (pow_dvd_pow a l) c) h⟩
  refine ⟨n, le_antisymm (fun c h => ?_) (le_inf le_sup_left le_sup_left)⟩
  rw [Ideal.mem_inf, sup_comm J, sup_comm J, Ideal.mem_span_singleton_sup, Ideal.mem_span_singleton_sup] at h
  obtain ⟨⟨u, i, hi, rfl⟩, v, j, hj, r⟩ := h
  refine add_mem (mul_comm (a ^ n) u ▸ (SetLike.ext_iff.1 (d (n + 1) n.le_succ) u).2 (show a ^ (n + 1) * u ∈ J from ?_)) hi
  convert add_mem (J.mul_mem_left v e) (J.mul_mem_left a (sub_mem hj hi)) using 1
  linear_combination -a * r

theorem exists_piece_of_primary [hJ : X.Homog J] (z : X.zeros J ⊆ C.Z) (h : ¬ ∃ a b : X.Form, a.val * b.val ∈ J ∧ a.val ∉ J.radical ∧ b.val ∉ J) :
    ∃ T : C.Piece, X.zeros J ⊆ T.base := by
  obtain e | ⟨y, hy⟩ := (X.zeros J).eq_empty_or_nonempty
  · exact ⟨⊥, e.le.trans (Set.empty_subset _)⟩
  have le {y : X.Point} (h : y ∈ X.zeros J) : J.radical ≤ y.ideal := y.isPrime.radical_le_iff.2 h
  have : X.Homog J.radical := inferInstance
  have : J.radical.IsPrime := isPrime_of_forms (ne_top_of_le_ne_top y.isPrime.ne_top (le hy)) fun a b ⟨n, e⟩ => by
    by_contra! o
    exact h ⟨a ^ n, b ^ n, by simpa [mul_pow] using e, mt Ideal.mem_radical_of_pow_mem o.1, fun h => o.2 ⟨n, h⟩⟩
  let x : X.Point := ⟨J.radical, fun l => y.relevant (l.trans (le hy))⟩
  exact ⟨C.closure x (z Ideal.le_radical) 1, fun w h => base_closure.ge (le h)⟩

theorem ideal_induction [IsNoetherianRing X.A] {P : ∀ J : Ideal X.A, [X.Homog J] → Prop} (piece : ∀ J [X.Homog J] (T : C.Piece), X.zeros J ⊆ T.base → P J)
    (inf : ∀ J J' [X.Homog J] [X.Homog J'], X.zeros J ⊆ C.Z → X.zeros J' ⊆ C.Z → P J → P J' → P (J ⊓ J')) (J) : ∀ [X.Homog J], X.zeros J ⊆ C.Z → P J := by
  induction J using WellFoundedGT.induction with | ind J ih
  intro hJ z
  by_cases h : ∃ a b : X.Form, a.val * b.val ∈ J ∧ a.val ∉ J.radical ∧ b.val ∉ J
  swap; · exact (exists_piece_of_primary C z h).elim (piece J)
  obtain ⟨a, b, e, ha, hb⟩ := h
  obtain ⟨n, eq⟩ := exists_inf_eq e
  have sub K : X.zeros (J ⊔ K) ⊆ C.Z := (zeros_anti le_sup_left).trans z
  have step (s : X.Form) (n : s.val ∉ J) := ih (J ⊔ Ideal.span {s.val}) (left_lt_sup.2 (mt (Ideal.span_singleton_le_iff_mem J).1 n)) (sub _)
  have congr {K} [X.Homog K] (e : K = J) (h : P K) : P J := by subst e; exact h
  exact congr (K := (J ⊔ Ideal.span {(a ^ n).val}) ⊓ (J ⊔ Ideal.span {b.val})) eq (inf _ _ (sub _) (sub _) (step (a ^ n) fun h => ha ⟨n, h⟩) (step b hb))

variable (M) in
def vanishNear (y : X.Point) (γ : Γ) (J : Ideal X.A) : Submodule X.A (C.Germs M) :=
  ⨅ (x) (_ : x ∈ C.Z) (_ : x ≤ y) (δ) (_ : δ * C.move x y = γ) (n), (J • ⊤ : Submodule X.A _).comap (C.germ x n δ)

variable {C} {φ ψ : C.Germs M}

theorem mem_vanishNear : φ ∈ C.vanishNear M y γ J ↔ ∀ x ∈ C.Z, x ≤ y → ∀ δ, δ * C.move x y = γ → ∀ n, φ x n δ ∈ (J • ⊤ : Submodule X.A _) := by
  simp only [vanishNear, Submodule.mem_iInf]; rfl

theorem vanishNear_le (t : X.Form) (ht : t.val ∉ y.ideal) (l : ∀ a ∈ J, t.val * a ∈ J') : C.vanishNear M y γ J ≤ C.vanishNear M y γ J' := fun _ h =>
  mem_vanishNear.2 fun x z le δ e n => (Point.germ_cancel_mem fun m => ht (le m)).1 (smul_mem_smul_top l (mem_vanishNear.1 h x z le δ e n))

theorem vanishNear_mono (l : J ≤ J') : C.vanishNear M y γ J ≤ C.vanishNear M y γ J' :=
  vanishNear_le 1 y.ideal.one_notMem fun _ h => J'.mul_mem_left _ (l h)

theorem agree_of_vanishNear {n : ℕ} (h : φ - ψ ∈ C.vanishNear M y γ (C.I ^ n)) : C.Agree y n γ φ ψ := fun x z l j le δ e =>
  sub_eq_zero.1 (Submodule.smul_le (P := ⊥).2 (fun _ h w _ => (Submodule.mem_bot _).2 (Point.smul_germ (Ideal.pow_le_pow_right le h) w))
    (mem_vanishNear.1 h x z l δ e j))

theorem Piece.exists_vanish_le (T : C.Piece) (y γ) :
    ∃ ε : Γ, ∀ J [X.Homog J], X.zeros J ⊆ T.base → C.vanish M (ε • T) J ≤ C.vanishNear M y γ J := by
  obtain ⟨α, h⟩ : ∃ α, ∀ δ, (y, δ) ∈ T.pts → δ = α := by
    by_cases h : y ∈ T.base
    · exact h.imp fun _ h _ m => T.unique m h
    · exact ⟨1, fun _ m => (h ⟨_, m⟩).elim⟩
  refine ⟨γ * α⁻¹, fun J _ base φ v => mem_vanishNear.2 fun x _ l δ e n => ?_⟩
  by_cases z : x ∈ X.zeros J
  · obtain ⟨β, m⟩ := base z
    exact mem_vanish.1 v x δ (by simpa [← e, ← h _ (T.spec m l), mul_assoc] using m) n
  · obtain ⟨s, j, o⟩ := exists_form z
    exact (Point.germ_cancel_mem o).1 (Submodule.smul_mem_smul j trivial)

variable [IsNoetherianRing X.A] [X.Homog J] [X.Homog J']

theorem exists_of_vanishNear (z : X.zeros J ⊆ C.Z) (h : C.toGerms m ∈ C.vanishNear M y γ J) :
    ∃ u : X.Form, u.val ∉ y.ideal ∧ u.val • m ∈ (J • ⊤ : Submodule X.A M) := by
  by_cases hy : y ∈ X.zeros J
  · obtain ⟨n, o⟩ := exists_order (M := M) z
    exact o n le_rfl y m (mem_vanishNear.1 h y (z hy) le_rfl γ (by rw [C.move_self (z hy), mul_one]) n)
  · exact (exists_form hy).imp fun s e => ⟨e.2, Submodule.smul_mem_smul e.1 trivial⟩

variable {M : X.Mod} {g : X.G} {φ : C.Germs M} (flat : X.FlatOn C.Z M) (hφ : φ ∈ C.formal M g) (z : X.zeros J ⊆ C.Z) (z' : X.zeros J' ⊆ C.Z)

include flat hφ z z'

theorem mem_vanishNear_inf (h : φ ∈ C.vanishNear M y γ J) (h' : φ ∈ C.vanishNear M y γ J') : φ ∈ C.vanishNear M y γ (J ⊓ J') := by
  refine mem_vanishNear.2 fun x hx l δ d n => ?_
  obtain ⟨i, o⟩ := exists_order (M := M) z
  obtain ⟨j, o'⟩ := exists_order (M := M) z'
  obtain ⟨s, hs, m, hm, e⟩ := hφ x (i + j + n) δ
  obtain ⟨t, ht, a⟩ := o (i + j + n) (by omega) x m (Set.mem_of_eq_of_mem e.apply.symm (Submodule.smul_mem _ s.val (mem_vanishNear.1 h x hx l δ d _)))
  obtain ⟨u, hu, b⟩ := o' (i + j + n) (by omega) x m (Set.mem_of_eq_of_mem e.apply.symm (Submodule.smul_mem _ s.val (mem_vanishNear.1 h' x hx l δ d _)))
  obtain ⟨c, hc, r⟩ := (flat.mono (Set.singleton_subset_iff.2 hx)).smul_mem_inf (Submodule.smul_mem _ u.val a)
    (smul_comm t.val u.val m ▸ Submodule.smul_mem _ t.val b)
  rw [smul_smul, smul_smul] at r
  obtain ⟨w, hw, r⟩ := M.exists_form_smul_mem hm (x.isPrime.mul_notMem (x.isPrime.mul_notMem hc hu) ht) r
  exact (Point.germ_cancel_mem hs).1 (Set.mem_of_eq_of_mem (e.mono le_add_self).apply (Point.one_tmul_mem.2 ⟨w, hw, Submodule.smul_mono_left le_sup_right r⟩))

theorem exists_numerator_inf {m m' : M} (hm : m ∈ M.deg g) (hm' : m' ∈ M.deg g) (v : φ - C.toGerms m ∈ C.vanishNear M y γ J)
    (v' : φ - C.toGerms m' ∈ C.vanishNear M y γ J') (t : X.Form) (w : ∀ n ∈ M.deg g, ∀ u : X.Form, u.val ∉ y.ideal →
      u.val • n ∈ ((J ⊔ J') • ⊤ : Submodule X.A M) → t.val • n ∈ ((J ⊔ J') • ⊤ : Submodule X.A M)) :
    ∃ n ∈ M.deg (t.deg + g), t.val • φ - C.toGerms n ∈ C.vanishNear M y γ (J ⊓ J') := by
  have := sub_mem (vanishNear_mono (le_sup_right (a := J)) v') (vanishNear_mono le_sup_left v)
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  obtain ⟨u, hu, h⟩ := exists_of_vanishNear ((zeros_anti le_sup_left).trans z) this
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((Submodule.sup_smul ..).le (w _ (sub_mem hm hm') u hu h))
  replace e := congrArg (M.proj (t.deg + g)) e
  rw [map_add, M.proj_of_mem (M.smul_mem t.mem (sub_mem hm hm'))] at e
  have key {K : Ideal X.A} [X.Homog K] {m a : M} (v : φ - C.toGerms m ∈ C.vanishNear M y γ K) (h : a ∈ (K • ⊤ : Submodule X.A M)) :
      t.val • φ - C.toGerms (t.val • m - M.proj (t.deg + g) a) ∈ C.vanishNear M y γ K := by
    rw [map_sub, map_smul, ← sub_add, ← smul_sub t.val φ]
    exact add_mem (Submodule.smul_mem _ _ v) (mem_vanishNear.2 fun _ _ _ _ _ _ =>
      Submodule.smul_top_le_comap_smul_top K (TensorProduct.mk X.A _ M 1) (M.proj_mem_of_mem h _))
  have mem := sub_mem (M.smul_mem t.mem hm) (M.proj_mem (t.deg + g) a)
  refine ⟨_, mem, mem_vanishNear_inf flat (sub_mem (smul_mem_formal t.mem hφ rfl) (toGerms_mem mem)) z z' (key v ha) ?_⟩
  rw [show t.val • m - M.proj (t.deg + g) a = t.val • m' - M.proj (t.deg + g) (-b) by rw [map_neg, eq_sub_of_add_eq e]; module]
  exact key v' (neg_mem hb)

end Covering

end

theorem Covering.exists_denominator' {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] (C : X.Covering Γ) (y : X.Point) (n : ℕ)
    (g : X.G) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∀ γ (V : Type) [AddCommGroup V] [Module k V], ∀ φ ∈ C.formal (X.const V) g,
      ∃ m ∈ X.constDeg V (g + s.deg), C.Agree y n γ (s.val • φ) (C.toGerms m) := by
  refine (C.ideal_induction (P := fun J _ => ∃ s : X.Form, s.val ∉ y.ideal ∧ ∀ γ (V : Type) [AddCommGroup V] [Module k V], ∀ φ ∈ C.formal (X.const V) g,
    ∃ m ∈ X.constDeg V (s.deg + g), s.val • φ - C.toGerms m ∈ C.vanishNear _ y γ J) (fun J _ T base => ?_) ?_ (C.I ^ n)
    fun x h => x.isPrime.le_of_pow_le h).imp fun s h => ⟨h.1, fun γ V _ _ φ f => (h.2 γ V φ f).imp fun m h => ⟨add_comm s.deg g ▸ h.1, agree_of_vanishNear h.2⟩⟩
  · obtain ⟨N, h⟩ := C.exists_clears J g
    obtain ⟨u, i, hu⟩ := y.exists_form
    refine ⟨u ^ N, mt (y.isPrime.mem_of_pow_mem _) hu, fun γ V _ _ φ f => ?_⟩
    obtain ⟨ε, l⟩ := T.exists_vanish_le (M := X.A ⊗[k] V) y γ
    exact (h (u ^ N) (Ideal.pow_mem_pow i N) (ε • T) (by simpa) V φ f).imp fun _ h => ⟨h.1, l J base h.2⟩
  · rintro J J' _ _ z z' ⟨s, hs, H⟩ ⟨s', hs', H'⟩
    obtain ⟨t, ht, w⟩ := y.exists_witness (J ⊔ J')
    refine ⟨t * (s' * s), y.isPrime.mul_notMem ht (y.isPrime.mul_notMem hs' hs), fun γ V _ _ φ f => ?_⟩
    obtain ⟨⟨m, hm, v⟩, m', hm', v'⟩ := H γ V φ f, H' γ V φ f
    have a := Submodule.smul_mem _ s'.val v
    have b := Submodule.smul_mem _ s.val v'
    rw [smul_sub (A := C.Germs _), ← mul_smul, ← map_smul] at a b
    rw [mul_comm] at b
    rw [Form.deg_mul, add_assoc, Form.val_mul, mul_smul]
    refine exists_numerator_inf (M := X.const V) flatOn_of_flat (smul_mem_formal (s' * s).mem f rfl) z z' ((X.const V).smul_mem' s'.mem hm (by simp; abel))
      ((X.const V).smul_mem' s.mem hm' (by simp; abel)) a b t fun n _ u hu h => mem_smul_of_coord fun i => ?_
    rw [map_smul]
    exact w u _ hu (by simpa using Submodule.smul_top_le_comap_smul_top _ ((X.constBasis V).coord i) h)

end RamanujanBound.Variety
