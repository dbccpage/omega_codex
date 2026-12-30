import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.PureTestApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CountableTestFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open Filter Scales
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (eventually_nef)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (rename)

variable {P₀ P Q ι : Type} [Divisors P₀] [Divisors P] [Divisors Q] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d e : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  (f : Line.Product ι X₀ X) [f.IsPerfect] {b : Band P} {U U' : (convex P).Convex} {S S' Z Z' υ O : P → ℝ} {σ : ℚ → P → P} {𝓢 : AddSubmonoid (P → ℝ)}

theorem IsLatticeEnlargement.mono {x : LinePolynomialData d b} {θ} (h : IsLatticeEnlargement f.stretch e U S Z x θ) (u : IsConvex (U'.1 - U.1)) (s : IsConvex (S' - S)) (z : IsConvex (Z' - Z)) : IsLatticeEnlargement f.stretch e U' S' Z' x θ := by
  refine ⟨fun w pos => ⟨(h.pure pos).1, (h.pure pos).2, fun two under => ?_⟩, h.2, h.near.imp fun _ => .imp_right fun k w pos r r0 => ?_, h.4⟩
  · filter_upwards [(h.pure pos).3 two under, eventually_nef (Y := whole P) u,
      eventually_nef (Y := whole P) ((f.frobenius (r := (w : ℚ)⁻¹) (by positivity)).hom.isPull.convex (s.add (z.const_mul w.cast_nonneg)))] with T k x y fit u R one nef
    exact k fit (by simpa using add_mem u x) R one (by convert add_mem nef y using 1; ext; dsimp; ring)
  simpa only [one_smul, one_mul] using broad_smul (U' := S' + r⁻¹ • b.z) (k pos r r0) zero_le_one (by rwa [add_sub_add_right_eq_sub])

theorem isLatticeEnlargement_spare (unit : υ ∈ Grand.Limit.units P) (big : pointNorm d ≤ b.B) (long : IsConvex (b.Z - υ ⊔ 0)) (low : IsConvex (b.U - b.Z)) (new : ∀ r p, υ (σ r p) = r * υ p) :
    IsLatticeEnlargement σ e U S Z (spare unit big long) fun _ _ => .X (υ ⊔ 0) := by
  have zero {a} (p : 0 ≤ a) (C) : Faint d b ((fun _ => .X (υ ⊔ 0)) - fun _ => .X (υ ⊔ 0)) a C := by rw [sub_self]; exact faint_zero p
  refine ⟨fun _ _ => Long.isPure_spare .., fun _ _ => MvPolynomial.X_mem_supported.2 (Fibres.unit_div unit), ⟨0, le_rfl, fun w pos r _ => ?_⟩,
    fun _ _ => ⟨_, isFat_spare unit big long low _, fun _ p => zero p.le _, zero le_rfl⟩⟩
  refine (Tests.Space.eventually_div (Fibres.unit_div unit)).mono fun T div _ _ => .of_forall fun _ _ _ t M _ => ?_
  have eq : (υ ⊔ 0) ∘ σ w = (w : ℝ) • (υ ⊔ 0) := funext fun p => by simp [new, mul_max_of_nonneg]
  simp [spare, eq, T.thick_top.op_X_smul t trivial div, pos.ne']

theorem isLatticeEnlargement_green {n m : ℕ} [Grand.HasField n] {pr : Q → Graph.Pair n} {z V graph B R} {s : Scales.Source d m pr z V graph B} {ρ : P → Q} (g : Long.Green s) (h : s.Serves b ρ υ R)
    (big : g.norm ≤ b.B) (same : ∀ r p, ρ (σ r p) = ρ p ∧ υ (σ r p) = r * υ p) (fat : ∀ w > (0 : ℕ), letI θ j := (w : ℝ) • rename (· ∘ Exact.thin w ∘ fun p => (ρ p, υ p)) (s.ζ.line V j)
      h.factorPolynomialData.IsFat w θ ∧ ∀ ε > 0, Faint d b (θ - h.factorPolynomialData.θ) ε (b.V - υ ⊔ 0)) :
    IsLatticeEnlargement σ g.e ⟨_, h.pulls.line (zero_mem _) s.convex.1⟩ ((s.H + s.Z) ∘ fun p => (ρ p, υ p)) (g.Z₀ ∘ fun p => (ρ p, υ p)) h.factorPolynomialData fun w => g.θ w ρ υ := by
  have cS := h.pulls.line h.unit (s.convex.1.add s.convex.2); have R1 := h.one_le
  refine ⟨fun w pos => g.isPure h (Nat.one_le_cast.2 pos) big (IsConvex.zero.congr fun _ => by simp) (IsConvex.zero.congr fun _ => by simp [Long.Green.round, Exact.thin, same]), fun w j => ?_,
    ⟨g.small.choose * R ^ g.e, mul_nonneg g.small.choose_spec.1 (by positivity), fun w pos r r0 => ?_⟩, fun w pos => ⟨_, (fat w pos).1, (fat w pos).2, g.faint h⟩⟩
  · have mem := MvPolynomial.mem_supported.1 (sub_mem ((s.valid.pull .fst).poly (Exact.point_div (Exact.div_of_concave (Exact.Pulls.fst s.concave)) Infinity.True.unit_snd)
      (fun _ => le_max_right ..) j) (g.mem j))
    refine Subalgebra.smul_mem _ (MvPolynomial.mem_supported.2 fun u i => ?_) _
    obtain ⟨v, i, rfl⟩ := MvPolynomial.mem_vars_rename _ _ i
    exact (h.pulls.line (Submodule.smul_mem _ (w : ℝ)⁻¹ h.unit)).div (mem ‹_›)
  convert g.exists_near h le_rfl cS ((cS.const_mul (sub_nonneg.2 R1)).congr fun _ => by simp [Exact.thin]; ring) r0 using 1
  · exact congrArg₂ _ h.rename_line_eq_theta.symm (funext fun j => by simp [Long.Green.θ, MvPolynomial.rename_rename, Function.comp_def, Exact.thin, same, pos.ne'])
  ring

variable (b e O 𝓢) in
structure Serve (k : List (LinePolynomialData d b)) (U : (convex P).Convex) (S Z : P → ℝ) : Prop where
  flat : U.1 ∘ middle f = U
  nef : IsConvex S ∧ IsConvex Z ∧ IsConvex ((k.length : ℝ) • b.Z - Z)
  nonneg : 0 ≤ Z
  low : ∃ C, ∀ p, 0 < b.V p → Z (middle f p) ≤ C * b.z p
  tied : ∃ C, ∀ p, Z (middle f p) ≤ C * O p
  each : ∀ x ∈ k, ∃ θ, IsLatticeEnlargement f.stretch e U S Z x θ
  mem : Z ∈ 𝓢 ∧ (k.length : ℝ) • b.Z - Z ∈ 𝓢

theorem exists_serve {k : List (LinePolynomialData d b)} (h : ∀ x ∈ k, ∃ U S Z, Serve e f b O 𝓢 [x] U S Z) : ∃ U S Z, Serve e f b O 𝓢 k U S Z := by
  induction k with
  | nil => exact ⟨0, 0, 0, rfl, ⟨.zero, .zero, by simpa using! IsConvex.zero⟩, le_rfl, ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, by simp⟩
  | cons x k ih =>
  obtain ⟨⟨U, S, Z, u⟩, U', S', Z', v⟩ := (List.forall_mem_cons.1 h).imp_right ih
  obtain ⟨⟨A, a⟩, ⟨B, c⟩, ⟨A', a'⟩, B', c'⟩ := And.intro u.low (And.intro v.low (And.intro u.tied v.tied))
  exact ⟨U + U', S + S', Z + Z', congrArg₂ (· + ·) u.1 v.1, ⟨u.nef.1.add v.nef.1, u.nef.2.1.add v.nef.2.1, (u.nef.2.2.add v.nef.2.2).congr fun _ => by simp; ring⟩, add_nonneg u.3 v.3,
    ⟨A + B, fun p l => (add_le_add (a p l) (c p l)).trans (add_mul ..).ge⟩, ⟨A' + B', fun p => (add_le_add (a' p) (c' p)).trans (add_mul ..).ge⟩, List.forall_mem_cons.2
      ⟨(u.each x (.head _)).imp fun _ k => k.mono f (IsConvex.congr U'.2 fun _ => (add_sub_cancel_left ..).symm) (by simpa using v.nef.1) (by simpa using v.nef.2.1),
        fun y m => (v.each y m).imp fun _ k => k.mono f (IsConvex.congr U.2 fun _ => (add_sub_cancel_right ..).symm) (by simpa using u.nef.1) (by simpa using u.nef.2.1)⟩,
    add_mem u.mem.1 v.mem.1, by convert add_mem u.mem.2 v.mem.2 using 1; ext; simp; ring⟩

open Main Joint Short

variable {G : Given} {C : Choices G} (w : Fibres.FactorWithLines C.pr C.total X)

structure Matches : Prop where
  base (p v) : w.σ (f.pair (f.fst p) v) = w.σ p
  factor : ∀ x ∈ w.l, ∀ p v, (x.1 (f.pair (f.fst p) v)).1 = (x.1 p).1
  card : w.spare.length + w.l.length = Fintype.card ι
  lines (υ : P → ℝ) : υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare ↔ ∃ i, f.υ i = υ

def seeded : AddSubmonoid (P → ℝ) where
  carrier := {u | ∀ ⦃P₁ α κ : Type⦄ [Divisors P₁] [Fintype α] [Fintype κ] ⦃d₁⦄ ⦃X₁ : Summit.Model P₁ d₁⦄ ⦃turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P → P⦄
    ⦃R : Seeded C.o κ C.𝓖 X X₁ turn fun p => (C.pr (w.σ p)).det⦄, R.Serves w → R.Comes (u ∘ Global.middle f)}
  zero_mem' := by intro _ _ _ _ _ _ _ _ _ R _; simpa using! R.unit 0
  add_mem' a b := by intro _ _ _ _ _ _ _ _ _ _ h; exact (a h).add (b h)

variable {f w}

theorem Matches.line_middle (h : Matches f w) {υ : P → ℝ} (m : υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare) (p) : υ (Global.middle f p) = 0 :=
  ((h.lines υ).1 m).elim fun _ e => e ▸ f.υ_pair ..

theorem Matches.comp_place_mem_seeded (h : Matches f w) {u x} (own : Exact.IsOwn C.o (fun x : _ × ℝ => (C.T.moved C.k x.1).det) Prod.snd u) (m : x ∈ w.l) (s) : u ∘ place s x.1 ∈ seeded f w := by
  intro _ _ _ _ _ _ _ _ _ R k
  exact R.comp_mem_base_of_line_multiple own (place s x.1 ∘ Global.middle f) _ (fun p => ((exists_scale (-s)).choose_spec (C.pr (x.1 (Global.middle f p)).1)).trans
    (congrArg (_ • ·) (by rw [h.factor x m]; exact (k.factor x m).1 p))) (.inl (funext fun p => mul_eq_zero_of_right _ (h.line_middle (List.mem_append_left _ (List.mem_map_of_mem m)) p)))

theorem Matches.walls_mem (h : Matches f w) (s) : ∀ u ∈ walls w s, u ∈ seeded f w := by
  have line {υ : P → ℝ} (m : υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare) : (Real.exp s • υ)⁺ ∈ seeded f w := by
    intro _ _ _ _ _ _ _ _ _ R k
    convert (seeded f w).zero_mem k using 1; ext p; simp [h.line_middle (υ := υ) m p]
  exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ m => h.comp_place_mem_seeded C.classes.far.own m s, List.forall_mem_map.2 (List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun _ m => line (List.mem_append_left _ (List.mem_map_of_mem m)), List.forall_mem_map.2 fun _ m => line (List.mem_append_right _ m)⟩)⟩

set_option maxHeartbeats 800000 in
theorem Matches.eventually_walls (h : Matches f w) (sound : IsSound w) : ∀ᶠ B in atTop, ∀ ⦃s⦄ (ρ : Rig w s) (c : Pick w), B ≤ ρ.b.B →
    ∃ W : Walls f (ρ.lineTestList c), W.U.1 ∘ Global.middle f = W.U ∧ IsConvex (((ρ.lineTestList c).length : ℝ) • ρ.b.Z - W.Z) ∧
      (∃ A, ∀ p, W.Z (Global.middle f p) ≤ A * (ρ.b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)) ∧
        W.Z ∈ seeded f w ∧ ((ρ.lineTestList c).length : ℝ) • ρ.b.Z - W.Z ∈ seeded f w := by
  classical
  let Own := Exact.IsOwn C.o (fun x : _ × ℝ => (C.T.moved C.k x.1).det) Prod.snd
  have pure (a) : ∀ᶠ B in atTop, ∀ ⦃A⦄ (s : Scales.Source d (Grand.frank G.n - 1) (C.T.moved C.k) (C.T.moved C.k · |>.chain.z) C.classes.V (Short.graph C) A),
      s.ζ = C.classes.far.ζ a ∧ s.H = C.classes.far.H ∧ s.Z = C.classes.far.Z → ∃ g : Long.Green s, g.e = Grand.frank G.n - 1 + 1 ∧ g.norm ≤ B ∧ IsConvex (s.Z - g.Z₀) ∧
        Own g.Z₀ ∧ Own (C.classes.far.Z - g.Z₀) := by
    obtain ⟨p, under, tied, own⟩ := C.classes.far.purity a C.classes.far.height
    refine (eventually_ge_atTop (p.lower sound.costs).lean.choose).mono ?_
    rintro B le A ⟨ζ, H, Z⟩ ⟨rfl : ζ = _, rfl : H = _, rfl : Z = _⟩
    exact ⟨.of (p.lower sound.costs) tied, rfl, le, under, own⟩
  filter_upwards [eventually_all.2 pure] with B pure s ρ c big
  have new {υ : P → ℝ} (m : υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare) (r p) : (Real.exp s • υ) (f.stretch r p) = r * (Real.exp s • υ) p := by obtain ⟨i, rfl⟩ := (h.lines υ).1 m; simp [mul_left_comm]
  obtain ⟨U, S, Z, serve⟩ := exists_serve (e := Grand.frank G.n - 1 + 1) (O := fun p => ρ.b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)
      (𝓢 := seeded f w) f (k := ρ.lineTestList c) fun x m => by
    obtain ⟨υ, m, rfl⟩ | ⟨y, i, rfl⟩ := (List.mem_append.1 m).imp List.mem_pmap.1 List.mem_pmap.1
    · obtain ⟨u, i, rfl⟩ := List.mem_map.1 ‹υ ∈ _›
      exact ⟨0, 0, 0, rfl, ⟨.zero, .zero, by simpa using ρ.b.convex.2⟩, le_rfl, ⟨0, by simp⟩, ⟨0, by simp⟩,
        List.forall_mem_singleton.2 ⟨_, isLatticeEnlargement_spare _ _ _ ρ.above.1 (new (List.mem_append_right _ i))⟩, zero_mem _, by simpa [ρ.base] using list_sum_mem (h.walls_mem s)⟩
    have mem : y.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem i; have serves := ρ.serves y.1 mem y.2; have same := ρ.same y.2
    obtain ⟨g, e, le, under, own⟩ := pure y.2 _ same
    have pulls := serves.pulls.line serves.unit
    have old (p v) : (place (C := C) s y.1.1 (f.pair (f.fst p) v)).1 = (place s y.1.1 p).1 := congrArg (Exact.place C.k (-s)) (h.factor _ mem p v)
    have mid (p) : g.Z₀ (place s y.1.1 (Global.middle f p)) = g.Z₀ ((place s y.1.1 p).1, 0) := ((h.lines _).1 (List.mem_append_left _ (List.mem_map_of_mem mem))).elim fun i eq =>
      congrArg g.Z₀ (Prod.ext (old ..) (mul_eq_zero_of_right _ ((congrFun eq _).symm.trans (f.υ_pair ..))))
    refine ⟨_, _, _, ?_, ⟨pulls ((ρ.source y.2).convex.1.add (ρ.source y.2).convex.2), pulls g.base.1, (serves.base.add (pulls under)).congr fun _ => by simp⟩, fun _ => g.base.2 _,
      g.base.3.elim fun A k => ⟨A, fun p l => (mid p).trans_le ?_⟩, g.tied.le.elim fun A k => ⟨A, fun p => (mid p).trans_le ((k _).trans_eq ?_)⟩,
      List.forall_mem_singleton.2 ⟨_, e ▸ isLatticeEnlargement_green g serves (le.trans big) (fun r p => ⟨old .., new (List.mem_append_left _ (List.mem_map_of_mem mem)) r p⟩)
        fun n pos => ?_⟩, h.comp_place_mem_seeded own.1 mem s, by
          have sum := List.sum_erase (l := walls w s) (List.mem_append_left _ (List.mem_map_of_mem mem))
          convert add_mem (h.comp_place_mem_seeded own.2 mem s) (list_sum_mem fun u m => h.walls_mem s u (List.mem_of_mem_erase (b := C.classes.far.Z ∘ place s y.1.1) m)) using 1
          rw [ρ.base, ← sum, List.length_singleton, Nat.cast_one, one_smul, add_sub_right_comm]; rfl⟩
    · exact funext fun p => congrArg (fun q => (ρ.source y.2).H (q, 0)) (old ..)
    · rw [serves.V] at l; rw [serves.z]
      exact (k ((place s y.1.1 p).1, 0) l).trans_eq (by rw [neg_zero, max_self, add_zero]; rfl)
    · rw [neg_zero, max_self, add_zero, serves.z]
      change _ * (_ + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (y.1.1 p).1))) 0) = _
      simp only [Exact.Theta.theta, Exact.scale_det, (w.factors.each _ mem).2.2.2.1]; rfl
    obtain ⟨R, wall, large⟩ := ((ρ.fat _ mem n).and (eventually_ge_atTop ρ.R)).exists
    exact ⟨serves.isFat (Nat.one_le_cast.2 pos) (by rw [same.2.1]; exact ρ.middle _ mem) large (by rw [same.2.1, same.2.2]; exact wall),
      fun _ => serves.faint (same.1.symm ▸ C.classes.far.finite y.2) C.classes.family rfl C.classes.outer.le (Nat.one_le_cast.2 pos)⟩
  choose! θ each using serve.each
  obtain ⟨M, size⟩ := serve.nef.1.exists_size
  have cM := IsConvex.const_mul (Divisors.majorant_mem (P := P)) size.nonneg
  refine ⟨⟨_, U, S + M • majorant, Z, θ, Nat.succ_pos _, ⟨serve.nef.1.add cM, serve.nef.2.1⟩, ⟨fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (size p)), serve.3⟩,
    serve.low.imp fun _ k p l => (abs_of_nonneg (serve.3 _)).trans_le (k p l),
    fun x m => (each x m).mono f (by simpa using! IsConvex.zero) (by rwa [add_sub_cancel_left]) (by simpa using! IsConvex.zero),
    fun r p => by simp [ρ.eq.1, ρ.eq.2.1, placeClassProfile, Line.Product.stretch, h.base], by simp [Rig.lineTestList, Joint.spare, ← h.card, ← congrArg List.length c.eq],
    Real.exp s, Real.exp_pos s, fun x m => ?_, fun i => ?_⟩, serve.1, serve.nef.2.2, serve.tied, serve.mem⟩
  · obtain ⟨y, i, e⟩ | ⟨υ, i, e⟩ := (List.mem_append.1 (ρ.mem_units m)).imp List.mem_map.1 List.mem_map.1
    exacts [((h.lines _).1 (List.mem_append_left _ (List.mem_map_of_mem i))).elim fun i k => ⟨i, by rw [k]; exact e⟩, ((h.lines _).1 (List.mem_append_right _ i)).elim fun i k => ⟨i, by rw [k]; exact e⟩]
  obtain ⟨x, m, e⟩ | m := (List.mem_append.1 ((h.lines _).2 ⟨i, rfl⟩)).imp_left List.mem_map.1
  · obtain ⟨y, k, rfl⟩ := List.mem_map.1 (c.eq ▸ m)
    exact ⟨_, List.mem_append_right _ (List.mem_pmap.2 ⟨y, k, rfl⟩), congrArg _ e.symm⟩
  exact ⟨_, List.mem_append_left _ (List.mem_pmap.2 ⟨_, List.mem_map_of_mem m, rfl⟩), rfl⟩

end FormsAsCovers.Summit.Far.Global
