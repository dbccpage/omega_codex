import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ChainRule

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Sheaves Filter Topology

variable {P J : Type} {Y : Space P}

structure Line (F : Setup Y) where
  g : F.coords
  nonneg (p) : 0 ≤ g.1 p
  le_one (p) : g.1 p ≤ 1
  flat : Y.FlatOn {p | 0 < F.z p ∧ 0 < g.1 p ∧ g.1 p < 1} (F.z * g.1)

theorem Setup.near_mono {F : Setup Y} {Z W : P → ℝ} (h : W ≤ Z) (l) : F.near W l ≤ F.near Z l :=
  fun _ ⟨E, d, e, k⟩ => ⟨E, d, e, fun p a b => k p a (b.trans_le (h p))⟩

theorem Setup.Semi.mono {F : Setup Y} {l l' u} (h : F.Semi l u) (le : l' ≤ l) : F.Semi l' u := fun ε e => (h ε e).imp fun _ => .imp_left (le ·)

namespace Line

variable {F : Setup Y} (L : Line F) (Z : P → ℝ) (T : Sheaves P)

def inner : P → ℝ := Z ⊓ (F.z * (1 - L.g.1))

def outer : P → ℝ := Z ⊓ (F.z * L.g.1)

structure Glues (s t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn Z) t
  inner {M} : T.LiesOn (L.inner Z) M → t M = s M
  outer {M} : T.LiesOn (L.outer Z) M → t M = 0

def Divides (ζ : J → Poly P) : Prop :=
  ∀ W ≤ Z, ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < W p) → F.co (F.near W U) L.g = 0 → HasSum (fun j => F.cls (F.near W U) (ζ j)) 0

variable {L Z T} {W : P → ℝ} {ζ : J → Poly P} {c : J → ℝ} {s t s' t' : T.Ob → ℝ}

theorem Glues.mono (h : L.Glues Z T s t) (le : W ≤ Z) : L.Glues W T s t :=
  ⟨h.1.mono fun _ m => m.mono fun p _ => le p, fun m => h.2 (m.mono fun p _ => inf_le_inf_right _ (le p)),
    fun m => h.3 (m.mono fun p _ => inf_le_inf_right _ (le p))⟩

theorem Glues.add (h : L.Glues Z T s t) (k : L.Glues Z T s' t') : L.Glues Z T (s + s') (t + t') :=
  ⟨h.1.add k.1, fun m => by simp [h.2 m, k.2 m], fun m => by simp [h.3 m, k.3 m]⟩

theorem Glues.smul (h : L.Glues Z T s t) (c : ℝ) : L.Glues Z T (c • s) (c • t) := ⟨h.1.smul c, fun m => by simp [h.2 m], fun m => by simp [h.3 m]⟩

variable (L)

theorem exists_cover (le : Z ≤ F.z) : ∃ E : Bool → P → ℝ, (∀ i, E i ∈ Y.Div) ∧ (∀ p, 0 < Z p → ∃ i, Z p ≤ 2 * E i p) ∧
    L.inner Z = Z ⊓ E false ∧ L.outer Z = Z ⊓ E true := by
  refine ⟨fun i => F.z * (bif i then L.g else 1 - L.g).1, fun i => Setup.tame_div (bif i then L.g else 1 - L.g).2.one, fun p _ => ?_, rfl, rfl⟩
  by_contra! h
  have a := h false; have b := h true
  simp at a b
  linarith [le p]

theorem eventually_unique (d : Z ∈ Y.Div) (le : Z ≤ F.z) : ∀ᶠ T in F.theories, ∀ s t s' t', L.Glues Z T s t → L.Glues Z T s' t' →
    (∀ M, T.LiesOn Z M → s M = s' M) → ∀ M, T.LiesOn Z M → t M = t' M := by
  obtain ⟨E, e, cov, a, b⟩ := L.exists_cover le
  filter_upwards [F.rich (Space.eventually_cover E d e 2 cov)] with T r s t s' t' h k eq M m
  refine sub_eq_zero.1 (r _ (h.1.sub k.1) (fun i N m => ?_) M m)
  cases i
  · simp [h.2 (a ▸ m), k.2 (a ▸ m), eq N (m.mono fun _ _ => inf_le_left)]
  · simp [h.3 (b ▸ m), k.3 (b ▸ m)]

theorem eventually_isTest (z : F.Concave Z) :
    ∀ᶠ T in F.theories, ∀ a s t, L.Glues Z T s t → T.IsTest (T.LiesOn Z) a s → T.IsTest (T.LiesOn Z) (a * 4 ^ F.C) t := by
  obtain ⟨E, e, cov, p, q⟩ := L.exists_cover z.le
  filter_upwards [F.fits, F.rich (Space.eventually_isTest E e z.div z.nonneg z.on 2 cov one_le_two)] with T f r a s t h k
  refine (r t a k.2 h.1 fun i N m => ?_).of_le (by rw [Objects.cost, pow_right_comm, f.dim]; norm_num)
  cases i
  · exact h.2 (p ▸ m) ▸ k.le (m.mono fun _ _ => inf_le_left)
  · simpa [h.3 (q ▸ m)] using mul_nonneg k.2 (T.mass_nonneg N)

theorem eventually_polynomial {U} (d : Z ∈ Y.Div) (u : U ∈ Y.Div) (eq : ∀ p, 0 < F.z p → L.g.1 p < 1 → U p = F.z p * L.g.1 p)
    (flat : Y.FlatOn {p | 0 < F.z p * L.g.1 p} U) : ∀ᶠ T in Y.rich, ∀ ζ b χ, T.IsTest (T.LiesOn Z) b χ →
      L.Glues Z T (T.op (.X (F.z * L.g.1) * ζ) χ) (T.op (.X U * ζ) χ) := by
  have g := Setup.tame_div L.g.2.one
  have a : .X U - .X (F.z * L.g.1) ∈ Y.null (L.inner Z) := by
    rw [Space.mem_null, map_sub, sub_eq_zero]
    refine Space.cls_congr (fun p m => ?_) u g
    have m : 0 < F.z p * (1 - L.g.1 p) := (lt_inf_iff.1 m).2
    exact eq p (pos_of_mul_pos_left m (sub_nonneg.2 (L.le_one p))) (sub_pos.1 (pos_of_mul_pos_right m (F.nonneg p)))
  have b : .X U ∈ Y.null (L.outer Z) := Space.cls_eq_zero.1 (Space.cls_flat (flat.mono fun p (m : 0 < L.outer Z p) => (lt_inf_iff.1 m).2) u)
  filter_upwards [Space.eventually_null a (Space.inf_div d (Setup.tame_div (1 - L.g).2.one)), Space.eventually_null b (Space.inf_div d g)] with T a b ζ c χ t
  obtain ⟨_, s⟩ := (thick_liesOn Z).exists_op t ζ
  have r (E) := s.mono (Q' := T.LiesOn (Z ⊓ E)) fun _ m => m.mono fun _ _ => inf_le_left
  rw [op_mul, op_mul]
  exact ⟨(thick_liesOn Z).additive_op s.1 _, fun m => sub_eq_zero.1 (by simpa using a (r _) m), fun m => b (r _) m⟩

variable {L}

theorem Divides.exists_glues [Countable J] (h : L.Divides Z ζ) (s : F.Series Z ζ c) (d : Z ∈ Y.Div) (pos : 0 ≤ Z) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → ∃ t, L.Glues Z T (series T ζ χ) t := by
  have di : L.inner Z ∈ Y.Div := Space.inf_div d (Setup.tame_div (1 - L.g).2.one)
  have dout : L.outer Z ∈ Y.Div := Space.inf_div d (Setup.tame_div L.g.2.one)
  have pi : 0 ≤ L.inner Z := le_inf pos (mul_nonneg F.nonneg (sub_nonneg.2 L.le_one))
  have po : 0 ≤ L.outer Z := le_inf pos (mul_nonneg F.nonneg L.nonneg)
  have le : L.inner Z ⊓ L.outer Z ≤ Z := inf_le_left.trans inf_le_left
  have := s.eq_zero (Space.inf_div di dout) (le_inf pi po) le fun U u => by
    have k {u} (h : Y.ConvexOn {p | 0 < F.z p ∧ 0 < L.g.1 p ∧ L.g.1 p < 1} u) : F.Semi (F.near (L.inner Z ⊓ L.outer Z) U) u := fun ε e =>
      ⟨_, F.near_pos, on_add (on_smul (on_of_mem F.convex) e.le) (on_mono h fun p ⟨z, m⟩ => by simp_all [inner, outer])⟩
    exact ⟨_, h _ le U u (Setup.Flat.cls ⟨k L.flat.1, k L.flat.2⟩ L.g.2.one), by simp⟩
  filter_upwards [this, s.isTest, F.rich (Space.eventually_div di), F.rich (Space.eventually_div dout), F.rich (Space.eventually_inf di dout)]
    with T zero test di dout inf b χ t
  obtain ⟨r, add, p, q⟩ := T.glue (t' := 0) ⟨di, pi⟩ ⟨dout, po⟩ ((test b χ t).2.1.mono fun _ m => m.mono fun _ _ => inf_le_left)
    (fun _ _ _ _ _ _ _ => by simp) fun M m n => zero b χ t M (inf M m n)
  refine ⟨r, add.mono fun M m => m.mono fun x _ => ?_, p _, q _⟩
  have a := pi x; have b := po x; have c := s.le x
  simp only [inner, outer, Pi.add_apply, Pi.inf_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at a b ⊢
  grind

end Line

end FormsAsCovers.Infinity.Norm
