import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.GreenForms

noncomputable section

namespace FormsAsCovers.Infinity.Norm.Atlas

open Tests Filter Topology Setup
open MvPolynomial (X)

variable {P J J' : Type} {Y : Space P} {n m : ℕ} {F : Setup Y} (A : Atlas n F.toFibre) (L : Line F) {Z W : P → ℝ}

structure Expands (Z : P → ℝ) (G : J → List (Term F (m + 1))) (c : J → ℝ)
    (ω : Point n → Jet n) : Prop where
  series : F.Series Z (fun j => poly L.g (G j)) c
  fades (j) : ∀ a ∈ G j, A.TendsToConstantAtEscape Z a.f
  sum : ∀ x ∈ A.points Z, ∃ w : J → _, (∀ j, A.Presents x (G j) (w j)) ∧ A.Sums x (m + 1) (fun j => jet (w j) x) (ω x)

abbrev degree (G : J → List (Term F m)) (T : Sheaves P) := series T fun j => poly L.g (G j)

variable {A L} {G : J → List (Term F (m + 1))} {G' : J' → List (Term F (m + 1))} {c : J → ℝ} {c' : J' → ℝ}

theorem points_mono (le : W ≤ Z) : A.points W ⊆ A.points Z :=
  Set.inter_subset_inter_right _ (closure_mono fun _ ⟨p, a, b⟩ => ⟨p, a.trans_le (le p), b⟩)

theorem escapes_or {U : Ultrafilter P} (u : ∀ᶠ p in U, 0 < Z p) : A.Escapes Z U ∨ ∃ x ∈ A.points Z, A.Converges U x :=
  or_iff_not_imp_right.2 fun no => ⟨u, fun x m h => no ⟨x, h.mem_points m u, h⟩⟩

theorem Expands.add {ω ω'} (h : A.Expands L Z G c ω) (k : A.Expands L Z G' c' ω') : A.Expands L Z (Sum.elim G G') (Sum.elim c c') (ω + ω') := by
  refine ⟨⟨h.1.1, fun _ => poly_mem _ _, Sum.forall.2 ⟨h.1.3, k.1.3⟩, (HasSum.sum (f := Sum.elim c c') h.1.4.hasSum k.1.4.hasSum).summable⟩,
    Sum.forall.2 ⟨h.2, k.2⟩, fun x m => ?_⟩
  obtain ⟨⟨v, a, b⟩, w, c, d⟩ := And.intro (h.3 x m) (k.3 x m)
  exact ⟨Sum.elim v w, Sum.forall.2 ⟨a, c⟩, fun E _ _ Λ K l => by rw [Pi.add_apply, map_add]; exact .sum (b E Λ K l) (d E Λ K l)⟩

variable (L) in
theorem exists_single {G : List (Term F (m + 1))} {w} (d : Z ∈ Y.Div) (le : Z ≤ F.z) (f : ∀ a ∈ G, A.TendsToConstantAtEscape Z a.f)
    (h : ∀ x ∈ A.points Z, A.Presents x G w) : ∃ c, A.Expands L Z (fun _ : Unit => G) c (jet w) :=
  (exists_series (poly_mem L.g G) d le).imp fun _ s => ⟨s, fun _ => f, fun x m => ⟨fun _ => w, fun _ => h x m, sums_of_hasSum (hasSum_unique _)⟩⟩

variable (L m) in
theorem exists_bound_poly : ∃ K > 0, ∀ (t : Term F m) (a b : ℝ), 0 < a → 0 < b → (∀ p, |t.f.1 p| ≤ a) → F.Dom a (F.z * t.f.1) →
    F.Dom (a ^ 2) (F.z * t.f.1 ^ 2) → (∀ i, F.Dom b (t.u i)) → F.Bound .univ (poly L.g [t]) (a * K * (b * F.K) ^ m) := by
  obtain ⟨-, ⟨R, r, d⟩, S, s, d'⟩ := L.g.2
  have := F.K_pos
  refine ⟨(4 * (R + 2) + S + 1) / 2 * F.K, by positivity, fun t a b p q le one two dom => ?_⟩
  have k (c : ℝ) (e : |c| = a⁻¹) : (4 * (R + 2) + S + 1) • F.H + (2 * c) • (F.z * (L.g * t.f).1) ∈ Y.Convex := by
    have bd (x) : |L.g.1 x + c * t.f.1 x| ≤ 2 := by grw [abs_add_le, abs_mul, le, e, abs_of_nonneg (L.nonneg x), L.le_one]; norm_num [p.ne']
    have := mem_of_on (F.on_of_lines (S := .univ) (G := (4 * (R + 2)) • F.H) (u := fun x => (L.g.1 x + c * t.f.1 x) ^ 2) (A := 4) zero_le_two bd (fun l m => by
      rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at m
      exact mem_congr (((F.dom_z.smul l.1).add ((d.add (one.smul c)).smul l.2)).mono (b := 4 * (R + 2))
        (by rw [e, inv_mul_cancel₀ p.ne']; nlinarith)).1 fun x => by simp; ring) fun x _ =>
      ⟨(-(L.g.1 x + c * t.f.1 x) ^ 2, 2 * (L.g.1 x + c * t.f.1 x)), norm_prod_le_iff.2 (by
        simp only [norm_neg, norm_pow, norm_mul, Real.norm_eq_abs]; grw [bd]; norm_num), by ring, fun y _ => by
        linarith [sq_nonneg (L.g.1 x + c * t.f.1 x - (L.g.1 y + c * t.f.1 y))]⟩)
    exact mem_congr (add_mem this ((d'.add (two.smul (c ^ 2))).mono (b := S + 1) (by rw [abs_pow, e]; simp [p.ne'])).2) fun x => by simp; ring
  have prod (s : Finset (Fin m)) : F.Bound .univ (∏ i ∈ s, X (t.u i).1) ((b * F.K) ^ s.card) := by
    induction s using Finset.cons_induction with
    | empty => simpa using F.bound_const 1
    | cons i s _ ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; simpa using (bound_dom (S := .univ) q (dom i)).mul ih
  have h : F.Dom (a * ((4 * (R + 2) + S + 1) / 2)) (F.z * (L.g * t.f).1) :=
    ⟨mem_congr (Y.Convex.smul_mem (half_pos p).le (k a⁻¹ (by simp [p.le]))) fun x => by simp; field_simp,
      mem_congr (Y.Convex.smul_mem (half_pos p).le (k (-a⁻¹) (by simp [p.le]))) fun x => by simp; field_simp; ring⟩
  simpa [poly, mul_assoc] using (bound_dom (S := .univ) (by positivity) h).mul (prod .univ)

theorem Expands.divides {ω} (h : A.Expands L Z G c ω) (closed : ∀ x ∈ A.points Z, (ω x).2 = 0) : L.Divides Z fun j => poly L.g (G j) := by
  intro W le U u z
  rcases escapes_or (A := A) u with u | ⟨x, mem, conv⟩
  · convert hasSum_zero with j
    exact (cls_poly ..).trans (List.sum_eq_zero (List.forall_mem_map.2 fun a m => by
      obtain ⟨t, -, e⟩ := (h.2 j a m).co_mul le u L.g
      rw [e, z, smul_zero, zero_mul]))
  · obtain ⟨Λ, e, l, k⟩ := (A.exists_local m L).choose_spec.2 W U x mem.1 conv
    obtain ⟨w, p, s⟩ := h.3 x (points_mono le mem)
    simpa only [e _ _ (p _), k z _ (closed x (points_mono le mem))] using s _ Λ _ l

theorem Expands.exists_glues [Countable J] {ω} (h : A.Expands L Z G c ω) (d : Z ∈ Y.Div) (pos : 0 ≤ Z) (closed : ∀ x ∈ A.points Z, (ω x).2 = 0) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → ∃ t, L.Glues Z T (degree L G T χ) t := (h.divides closed).exists_glues h.1 d pos

variable (A L m) in
theorem exists_localLE : ∃ K ≥ 0, ∀ {J : Type} {Z W} {G : J → List (Term F (m + 1))} {c ω a}, A.Expands L Z G c ω →
    (∀ j, ∀ a ∈ G j, A.Vanishes a.f) → W ≤ Z → 0 ≤ a → (∀ x ∈ A.points W, A.JetLE x (m + 1) (ω x) a) → F.LocalLE W (fun j => poly L.g (G j)) (a * K) := by
  obtain ⟨K, k, r⟩ := A.exists_local m L
  refine ⟨K, k, fun {J Z W G c w a} h v le p small U u => ?_⟩
  rcases escapes_or (A := A) u with u | ⟨x, mem, conv⟩
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    convert hasSum_zero with j
    refine (cls_poly ..).trans (List.sum_eq_zero (List.forall_mem_map.2 fun a m => ?_))
    have le := le.trans h.1.1
    rw [co_congr (g := 0) (((v j a m U (u.mono le)).filter_mono (near_mono le U)).mono fun p e => by simp [e]), map_zero, zero_mul]
  · obtain ⟨Λ, e, l, -⟩ := r W U x mem.1 conv
    obtain ⟨v, p, s⟩ := h.3 x (points_mono le mem)
    exact ⟨_, by simpa only [e _ _ (p _)] using s _ Λ _ l, l _ _ (small x mem)⟩

theorem Expands.eq_zero [Countable J] {ω} (h : A.Expands L Z G c ω) (v : ∀ j, ∀ a ∈ G j, A.Vanishes a.f) (d : W ∈ Y.Div) (pos : 0 ≤ W)
    (le : W ≤ Z) (z : ∀ x ∈ A.points W, ω x = 0) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn W M → degree L G T χ M = 0 := by
  obtain ⟨K, -, r⟩ := A.exists_localLE m L
  exact h.1.eq_zero d pos le (zero_mul K ▸ r h v le le_rfl fun x m => z x m ▸ jetLE_zero)

variable (A L m) in
theorem exists_norm : ∃ K ≥ 0, ∀ {J : Type} [Countable J] {Z W} {G : J → List (Term F (m + 1))} {c ω a}, A.Expands L Z G c ω →
    (∀ j, ∀ a ∈ G j, A.Vanishes a.f) → F.Concave W → W ≤ Z → 0 ≤ a → (∀ x ∈ A.points W, A.JetLE x (m + 1) (ω x) a) →
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn W) (a * K * b) (degree L G T χ) := by
  obtain ⟨K, k, r⟩ := A.exists_localLE m L
  exact ⟨K * 4 ^ F.C, by positivity, fun h v z le p s => (h.1.norm_le z le (mul_nonneg p k) (r h v le p s)).mono fun T r b χ t => (r b χ t).of_le (by linarith)⟩

variable (L) in
theorem exists_expands {w : J → _} {ω : Point n → Jet n} (z : F.Concave Z) (piece : ∀ j, A.Piece (m + 1) (w j)) (p : 0 ≤ c) (s : Summable c)
    (h : ∀ x ∈ A.points Z, (∀ j, A.JetLE x (m + 1) (jet (w j) x) (c j)) ∧ A.Sums x (m + 1) (fun j => jet (w j) x) (ω x)) :
    ∃ (G : J → List (Term F (m + 1))) (c : _), (∀ j, ∀ a ∈ G j, A.Vanishes a.f) ∧ A.Expands L Z G c ω := by
  obtain ⟨K, k, r⟩ := A.exists_norm m L
  choose G v e using fun j => (piece j).exists_green
  have f (j a m) := (v j a m).fades z.le
  refine ⟨G, _, v, ⟨z.le, fun _ => poly_mem _ _, fun j => ?_, s.mul_right K⟩, f, fun x m => ⟨w, (e · x), (h x m).2⟩⟩
  obtain ⟨_, one⟩ := exists_single L z.div z.le (f j) fun x _ => e j x
  simpa [degree] using r one (fun _ => v j) z le_rfl (p j) fun x m => (h x m).1 j

variable (L) in
theorem Limit.exists_expands {ω} (h : A.Limit Z (m + 1) ω) (z : F.Concave Z) :
    ∃ (G : Unit ⊕ ℕ → List (Term F (m + 1))) (c : _), (∀ j, ∀ a ∈ G j, A.Vanishes a.f) ∧ A.Expands L Z G c ω := by
  obtain ⟨v, w, c, p, q, pos, s, h⟩ := h.exists_series
  obtain ⟨G, _, a, e⟩ := Atlas.exists_expands L z q pos s h
  obtain ⟨G₀, b, r⟩ := p.exists_green
  obtain ⟨_, e₀⟩ := exists_single L z.div z.le (fun a m => (b a m).fades z.le) fun x _ => r x
  exact ⟨_, _, Sum.rec (fun _ => b) a, add_sub_cancel (jet v) ω ▸ e₀.add e⟩

variable (A L m) in
theorem exists_test : ∃ K ≥ 0, ∀ {J : Type} [Countable J] {Z c ω₀ ω} {G : J → List (Term F (m + 1))}, F.Concave Z →
    A.Expands L Z G c ω₀ → A.Limit Z (m + 1) ω → (∀ x ∈ A.points Z, (ω₀ x + ω x).2 = 0) →
    ∃ (B : ℝ) (s : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ),
      (∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → ∃ t, L.Glues Z T (degree L G T χ + s T χ) t ∧ T.IsTest (T.LiesOn Z) (B * b) t) ∧
      ∀ W a, F.Concave W → W ≤ Z → 0 ≤ a → (∀ x ∈ A.points W, A.JetLE x (m + 1) (ω x) a) →
        ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn W) (a * K * b) (s T χ) := by
  obtain ⟨K, k, r⟩ := A.exists_norm m L
  refine ⟨K, k, fun {J _ Z c₀ ω₀ ω G₀} z e₀ lim closed => ?_⟩
  obtain ⟨G, c, v, e⟩ := lim.exists_expands L z
  refine ⟨(∑' j, Sum.elim c₀ c j) * 4 ^ F.C, degree L G, ?_, fun W a => r e v⟩
  filter_upwards [(e₀.add e).exists_glues z.div z.nonneg closed, (e₀.add e).1.isTest, e₀.1.isTest, e.1.isTest, L.eventually_isTest z]
    with T glue all s₀ s bound b χ t
  obtain ⟨r, g⟩ := glue b χ t
  refine ⟨r, ⟨g.1, fun {M} m => (g.2 m).trans ?_, g.3⟩, (bound _ _ _ g (all b χ t).2).of_le (by linarith)⟩
  have m : T.LiesOn Z M := m.mono fun _ _ => inf_le_left
  exact HasSum.tsum_eq (.sum ((s₀ b χ t).1 M m).hasSum ((s b χ t).1 M m).hasSum)

end FormsAsCovers.Infinity.Norm.Atlas
