import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.DeepNorms

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Finset Near.Arch Grand.GradedComplexes
open FormsAsCovers.Infinity.Norm (Setup)
open Near (KilledByDominatedDivisor NormOn)
open MvPolynomial (X)

variable {P : Type} {Y : Space P}

theorem exists_second (n : ℕ) : ∃ Q : Polynomial ℝ, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : A), x ^ n = 0 →
    x = x * Polynomial.aeval x (exists_logPoly n).choose - (x * Polynomial.aeval x (exists_logPoly n).choose) ^ 2 * Polynomial.aeval x Q := by
  have spec := (exists_logPoly n).choose_spec
  generalize (exists_logPoly n).choose = L at spec ⊢
  have key {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] {x : A} (h : x ^ n = 0) : ∃ c, x = x * Polynomial.aeval x L - (x * Polynomial.aeval x L) ^ 2 * c := by
    obtain ⟨a, e⟩ := nilLog_spec (show IsNilpotent (1 - x - 1) by simpa using ⟨n, h⟩)
    exact (exists_exp_eq a).imp fun c hc => by rw [e, spec A x h] at hc; linear_combination -hc
  obtain ⟨f, ef⟩ : ∃ f : Polynomial ℝ, f = Polynomial.X ^ n := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := key (x := AdjoinRoot.root f) (by rw [← AdjoinRoot.mk_X, ← map_pow, ← ef, AdjoinRoot.mk_self])
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [AdjoinRoot.aeval_eq] at hc
  refine ⟨Q, fun A _ _ x h => ?_⟩
  have zero : f.eval₂ (algebraMap ℝ A) x = 0 := by simpa [ef] using h
  simpa [Polynomial.aeval_def] using congrArg (AdjoinRoot.lift _ x zero) hc

theorem kills_cone {T : Sheaves P} {M u v} (h : T.Kills u M) (p : 0 ≤ u) (e : T.Eff v) : T.Kills ((2 : ℝ) • u) (T.cone v M) :=
  let ⟨_, t, _, k⟩ := T.rotate (T.ext_cone e M); two_smul ℝ u ▸ T.kills_ext t p p h ((k _).2 (T.kills_twist _ h))

theorem eventually_mul (a : ℝ) {c : ℝ} (p : 0 < c) : ∀ᶠ θ in 𝓝[>] 0, 0 < θ ∧ a * θ ≤ c :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_const_mul a).tendsto 0).eventually_le_const (by simpa)))

namespace Data

variable (S : Data Y) {G E u v : P → ℝ} {ζ ξ Θ : Tests.Poly P} {a b c : ℝ}

theorem eventually_normLE (Q : Polynomial ℝ) : ∃ A > 0, ∀ᶠ x in S.late, ∀ u, x.T.Dom 1 u → x.T.NormLE (Polynomial.aeval (1 - x.T.shift (-u)) Q) A := by
  obtain ⟨n, h⟩ := exists_power (Q.comp (1 - .X))
  refine ⟨(2 ^ S.F.C) ^ n, by positivity, (S.theories (price_eventually_theory_constants_eq S.F)).mono fun T e u d => ?_⟩
  simpa [Polynomial.aeval_comp, e.2] using h (cost_two_le_sheavesConstant le_rfl) (normLE_shift le_rfl d.neg)

theorem exists_expand (t : u ∈ S.F.Tame) : ∃ A ≥ 0, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ x in S.late, ∀ χ, x.T.IsTest (fun _ => True) 1 χ → ∃ ψ, x.T.IsTest (fun _ => True) A ψ ∧
    ∀ ζ M, x.T.op ζ χ (x.T.twist (θ • u) M) = x.T.op ζ χ M + θ * (x.T.op (X u * ζ) χ M + θ * x.T.op (X u * ζ) ψ M) := by
  obtain ⟨Q, second⟩ := exists_second (2 * S.F.C)
  obtain ⟨A, pA, norm⟩ := S.eventually_normLE Q
  obtain ⟨R, bdd⟩ := bounded_of_mem (Setup.X_mem t)
  refine ⟨R * (A * 1), by have := bdd.nonneg; positivity, (S.eventually_dom t one_pos).mono fun θ dom => ?_⟩
  filter_upwards [S.isLong, norm, dom, S.theories bdd.norm, S.rich (eventually_div (Setup.tame_div t))] with ⟨T, _, _⟩ long norm dom bdd du χ test
  dsimp only at *
  have t₁ := norm _ dom.neg thick_top test
  have t₂ : T.IsTest _ _ (T.op (X u) _) := bdd thick_top t₁
  refine ⟨_, t₂, fun ζ M => ?_⟩
  have log {c ψ} (t : T.IsTest (fun _ => True) c ψ) : T.act (T.log (-(θ • u))) ψ = -θ • T.op (X u) ψ :=
    funext fun M => by rw [← op_X, ← neg_smul]; exact thick_top.op_X_smul t trivial du _
  have triv : T.shift (θ • u) - (1 - T.log (-(θ • u)) + T.log (-(θ • u)) * (T.log (-(θ • u)) * Polynomial.aeval (1 - T.shift (-(-(θ • u)))) Q)) ∈ T.triv := by
    have := second _ (Ideal.Quotient.mkₐ ℝ T.triv (1 - T.shift (θ • u))) (by rw [← map_pow, ← long.rules.const]; exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_triv _))
    refine Ideal.Quotient.eq.1 (show Ideal.Quotient.mkₐ ℝ T.triv _ = Ideal.Quotient.mkₐ ℝ T.triv _ from ?_)
    rw [Sheaves.log, todd, congrArg (fun C => (exists_logPoly (2 * C)).choose) long.rules.const]
    simp only [neg_neg, map_add, map_sub, map_mul, map_one, ← Polynomial.aeval_algHom_apply] at this ⊢
    linear_combination -this
  have eq : T.act _ χ = 0 := funext fun M => thick_top.act_triv triv test.1 trivial
  simp only [map_sub T.act, map_add T.act, map_mul T.act, map_one, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, log test, log t₁, map_smul, log t₂, sub_eq_zero] at eq
  rw [← act_shift (χ := T.op ζ χ) dom.div, op_apply, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, ← op_apply, Module.End.mul_apply, eq, mul_comm (X u)]
  simp [mul_add, add_assoc]

theorem eventually_cone (t : v ∈ S.F.Tame) (p : 0 ≤ v) : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ A > 0, ∀ᶠ x in S.late, x.T.Eff (κ • v) ∧
    ∀ {Q ζ b}, NormOn x.T Q ζ b → 0 ≤ b → NormOn x.T (fun M => Q (x.T.cone (κ • v) M)) (X v * ζ) (A * b) := by
  have := local_to_sheaf_const_pos S.F
  filter_upwards [S.eventually_dom t one_pos, eventually_mem_nhdsWithin] with κ dom (pκ : 0 < κ)
  refine ⟨κ⁻¹ * fee S.F * (1 + 2 ^ S.F.C), by positivity, ?_⟩
  filter_upwards [dom, S.theories (price_eventually_theory_constants_eq S.F)] with ⟨T, _, _⟩ dom price
  dsimp only at *
  have eff : T.Eff (κ • v) := ⟨dom.div, smul_nonneg pκ.le p⟩
  refine ⟨eff, fun {Q ζ b} h pb c χ test M on => ?_⟩
  have t' := (normLE_todd_log le_rfl dom).1 thick_top test
  have e : T.op (X (κ • v)) (T.op ζ χ) = T.act (1 - T.shift (-(κ • v))) (T.op ζ (T.act (T.todd (κ • v)) χ)) := by
    rw [op_X, op_apply]; simp only [← Module.End.mul_apply, ← map_mul, Sheaves.log]; congr 2; ring
  have k := thick_top.op_X_smul (thick_top.exists_op test ζ).choose_spec (M := M) trivial dom.div κ⁻¹
  rw [inv_smul_smul₀ pκ.ne', e, thick_top.act_cone (thick_top.additive_op t'.1 ζ) eff trivial] at k
  have := t'.2
  grw [op_mul, k, abs_mul, h t' on, Near.mass_ext₃ (T.ext_cone eff M), dom.neg.mass_le le_rfl, price.1, price.2, abs_of_pos (inv_pos.2 pκ)]
  apply le_of_eq; ring

variable {S}

theorem IsEdge.kills (h : S.IsEdge E Θ) : ∃ b > 0, ∃ c > (0 : ℝ), S.Deep (fun T => T.Kills (c • E)) Θ b ∧ S.Tiny (fun T => T.Kills (c • E)) Θ :=
  let ⟨b, pb, _, pc, le⟩ := h.deep; let ⟨θ, pθ, _, keep⟩ := S.exists_eventually_kills_and_firm h.tame h.nonneg pc
  ⟨b, pb, θ, pθ, (keep.and le).mono fun _ k _ _ t _ on => k.2 t ⟨(k.1 on.1 fun _ _ _ => id).1, on.2⟩,
    fun q a p => (keep.and (h.infinity q a p)).mono fun _ k _ _ t _ on => k.2 t ⟨⟨on.1.1, (k.1 on.1.2 fun _ _ _ => id).2⟩, on.2⟩⟩

variable (S u) in
structure Part : Prop where
  tame : u ∈ S.F.Tame
  nonneg : 0 ≤ u
  le : u ≤ S.D

theorem Part.div (h : S.Part u) : u ∈ Y.Div := Setup.tame_div h.tame

theorem Part.both (h : S.Part u) (k : S.Part v) (le : u ⊓ v ≤ E) (p : 0 < c) :
    ∀ᶠ x in S.late, ∀ M, x.T.Kills ((c / 2) • u) M → x.T.Kills ((c / 2) • v) M → x.T.Kills (c • E) M := by
  have a := Y.Div.smul_mem (c / 2) h.div; have b := Y.Div.smul_mem (c / 2) k.div
  filter_upwards [S.rich (eventually_div a), S.rich (eventually_div b), S.rich (eventually_div (inf_div a b))] with x a b d M i j
  exact x.T.kills_mono (x.T.kills_inf ⟨a, smul_nonneg (half_pos p).le h.2⟩ ⟨b, smul_nonneg (half_pos p).le k.2⟩ d i j) fun q _ => by
    dsimp; grw [← mul_min_of_nonneg _ _ (half_pos p).le, ← le q]; dsimp; linarith

theorem IsEdge.cross (e : S.IsEdge E Θ) (h : S.Part u) (k : S.Part v) (le : u ⊓ v ≤ E) : ∃ b > 0, ∃ c > (0 : ℝ), S.Deep (fun T => T.Kills (c • u)) (X v * Θ) b := by
  obtain ⟨b, pb, c, pc, deep⟩ := e.deep
  obtain ⟨κ, ⟨A, pA, cone⟩, pκ, small⟩ := ((S.eventually_cone k.1 k.2).and (eventually_mul 2 (half_pos pc))).exists
  refine ⟨A * b, by positivity, κ, pκ, ?_⟩
  filter_upwards [S.isLong, deep, cone, h.both k le pc] with x long deep cone both a χ t M on
  exact mul_assoc A b _ ▸ cone.2 deep (mul_pos pb long.pos).le t ⟨both _ (kills_smul (smul_smul 2 κ u ▸ kills_cone on.1 (smul_nonneg pκ.le h.2) cone.1) h.2 small)
    (kills_smul (smul_smul 2 κ v ▸ x.T.kills_cone cone.1 M) k.2 small), (thick_liesOn _).cone cone.1 on.2⟩

theorem IsEdge.inside (e : S.IsEdge E Θ) (k : S.Part v) (le : v ≤ E) : (∃ b > 0, S.Deep (fun _ _ => True) (X v * Θ) b) ∧ S.Tiny (·.LiesOn G) (X v * Θ) := by
  obtain ⟨b, pb, c, pc, deep, tiny⟩ := e.kills
  obtain ⟨κ, ⟨A, pA, cone⟩, pκ, small⟩ := ((S.eventually_cone k.1 k.2).and (eventually_mul 2 pc)).exists
  have kills {T : Sheaves P} (eff : T.Eff (κ • v)) (M) : T.Kills (c • E) (T.cone (κ • v) M) :=
    T.kills_mono (kills_smul (smul_smul 2 κ v ▸ T.kills_cone eff M) k.2 small) fun p _ => mul_le_mul_of_nonneg_left (le p) pc.le
  refine ⟨⟨A * b, by positivity, ?_⟩, fun q a pa => ?_⟩
  · filter_upwards [S.isLong, deep, cone] with x long deep cone a χ t M on
    exact mul_assoc A b _ ▸ cone.2 deep (mul_pos pb long.pos).le t ⟨kills cone.1 M, (thick_liesOn _).cone cone.1 on.2⟩
  filter_upwards [S.isLong, tiny q (a / A) (by positivity), cone] with x long deep cone _ χ t M on
  have := long.pos
  exact (cone.2 deep (by positivity)).mono (le_of_eq (by field_simp)) t ⟨⟨(thick_liesOn _).cone cone.1 on.1.1, kills cone.1 M⟩, (thick_liesOn _).cone cone.1 on.2⟩

abbrev Fun (P : Type) := ∀ T : Sheaves P, (T.Ob → ℝ) → ((P → ℝ) → T.Ob) → ℝ

variable (S G) in
def Small (Φ : Fun P) (a : ℝ) : Prop := ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ κ ≥ 0, ∀ q : ℕ, ∀ᶠ x in S.late, ∀ χ, x.T.IsTest (fun _ => True) 1 χ → ∀ B, ∀ m ≥ 0, ∀ c ≥ 0,
  Layer x.T S.L S.F.z (G ⊓ S.deep x.l) (θ • S.D) B m c ((x.l + 2) ^ q * m) → |Φ x.T χ fun u => B (θ • u)| ≤ x.s * (a * m + κ * c)

variable {Φ Ψ : Fun P}

theorem small_zero : S.Small G 0 0 := .of_forall fun _ => ⟨0, le_rfl, by simp⟩

theorem Small.add (h : S.Small G Φ a) (k : S.Small G Ψ b) : S.Small G (Φ + Ψ) (a + b) :=
  (Eventually.and h k).mono fun _ ⟨⟨_, p, h⟩, _, r, k⟩ => ⟨_, add_nonneg p r, fun q => ((h q).and (k q)).mono fun _ h χ t B m i c j l =>
    (norm_add_le_of_le (E := ℝ) (h.1 χ t B m i c j l) (h.2 χ t B m i c j l)).trans_eq (by ring)⟩

theorem Small.smul (h : S.Small G Φ a) (r : ℝ) : S.Small G (r • Φ) (|r| * a) :=
  Eventually.mono h fun _ ⟨_, p, h⟩ => ⟨_, mul_nonneg (abs_nonneg r) p, fun q => (h q).mono fun _ h χ t B m i c j l =>
    (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (h χ t B m i c j l) (abs_nonneg r)).trans_eq (by ring))⟩

theorem Small.mono (h : S.Small G Φ a) (le : a ≤ b) : S.Small G Φ b :=
  Eventually.mono h fun _ => .imp fun _ => .imp_right fun h q => ((h q).and S.isLong).mono fun _ h χ t B m i c j l => (h.1 χ t B m i c j l).trans (by have := h.2.pos; gcongr)

variable (S G) in
def negligible : Submodule ℝ (Fun P) where
  carrier := {Φ | ∀ a > 0, S.Small G Φ a}
  zero_mem' _ p := small_zero.mono p.le
  add_mem' h k a p := add_halves a ▸ (h _ (half_pos p)).add (k _ (half_pos p))
  smul_mem' r _ h _ p := let ⟨b, q, l⟩ := exists_pos_mul_lt p |r|; ((h b q).smul r).mono l.le

theorem Part.piece (h : S.Part u) (p : 0 < c) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ x in S.late, x.T.Dom S.L⁻¹ (θ • u) ∧ (∀ M, x.T.Kills (S.L • θ • u) M → x.T.Kills (c • u) M) ∧
    ∀ {G B m e d}, Layer x.T S.L S.F.z (G ⊓ S.deep x.l) (θ • S.D) B m e d →
      ((x.T.Kills (c • u) (B (θ • u)) ∧ x.T.LiesOn G (B (θ • u))) ∧ x.T.LiesOn (S.deep x.l) (B (θ • u))) ∧ x.T.mass (B (θ • u)) ≤ m := by
  filter_upwards [S.eventually_dom h.1 (inv_pos.2 S.L_pos), eventually_mul S.L p] with θ dom small
  filter_upwards [dom] with x dom
  have kills (M) (k : x.T.Kills (S.L • θ • u) M) := kills_smul (smul_smul S.L θ u ▸ k) h.2 small.2
  exact ⟨dom, kills, fun l => have ⟨on, k, le⟩ := l.piece (smul_nonneg small.1.le h.2) (smul_le_smul_of_nonneg_left h.3 small.1.le) dom
    ⟨⟨⟨kills _ k, on.mono fun _ _ => min_le_left ..⟩, on.mono fun _ _ => min_le_right ..⟩, le⟩⟩

noncomputable def degree (u : P → ℝ) : Tests.Poly P →ₗ[ℝ] Fun P := ⟨⟨fun ζ T χ B => T.op ζ χ (B u), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

theorem Part.small (h : S.Part u) (p : 0 < c) (pa : 0 ≤ a) (k : S.Deep (fun T M => T.Kills (c • u) M ∧ T.LiesOn G M) ζ a) : S.Small G (degree u ζ) a :=
  (h.piece p).mono fun _ h => ⟨0, le_rfl, fun _ => (h.and (S.isLong.and k)).mono fun _ ⟨h, long, k⟩ _ t _ _ _ _ _ l => (k t (h.2.2 l).1).trans (by
    have := long.pos; grw [(h.2.2 l).2]; linarith)⟩

theorem Deep.mono {Q Q'} (h : S.Deep Q ζ a) (l : ∀ T M, Q' T M → Q T M) : S.Deep Q' ζ a := Eventually.mono h fun _ h _ _ t _ on => h t (on.imp_left (l _ _))

variable (S G u) in
noncomputable def ev : Tests.Poly P →ₗ[ℝ] Fun P ⧸ S.negligible G := (S.negligible G).mkQ ∘ₗ degree u

theorem Part.ev_congr (h : S.Part u) (dG : G ∈ Y.Div) (e : Y.toChow (u ⊓ G) ζ = Y.toChow (u ⊓ G) ξ) : S.ev G u ζ = S.ev G u ξ := by
  refine (Submodule.Quotient.eq _).2 fun a p => map_sub (degree u) ζ ξ ▸ (h.small one_pos le_rfl ?_).mono p.le
  filter_upwards [S.rich (eventually_null (toChow_eq.1 e) (inf_div h.div dG)), S.rich (eventually_inf h.div dG)] with x null inf c χ t M on
  rw [null (t.mono (by simp)) (inf M on.1.1.liesOn.of_smul on.1.2)]; simp

theorem IsEdge.swap (e : S.IsEdge E Θ) (h : S.Part u) (k : S.Part v) (sum : u + v ≤ S.D) (le : u ⊓ v ≤ E) : S.ev G u (X v * Θ) = S.ev G v (X u * Θ) := by
  obtain ⟨b, pb, c, pc, deep, tiny⟩ := e.kills
  obtain ⟨b₁, p₁, c₁, q₁, cross₁⟩ := e.cross h k le
  obtain ⟨b₂, p₂, c₂, q₂, cross₂⟩ := e.cross k h (inf_comm u v ▸ le)
  obtain ⟨A₁, r₁, expand₁⟩ := S.exists_expand k.1
  obtain ⟨A₂, r₂, expand₂⟩ := S.exists_expand h.1
  refine (Submodule.Quotient.eq _).2 fun a pa => ?_
  filter_upwards [h.piece q₁, k.piece q₂, h.piece (half_pos pc), k.piece (half_pos pc), expand₁, expand₂, eventually_mul (b₁ * A₁ + b₂ * A₂) (half_pos pa)]
    with θ h₁ h₂ k₁ k₂ e₁ e₂ ⟨pθ, small⟩
  refine ⟨b / θ, by positivity, fun q => ?_⟩
  filter_upwards [S.isLong, h₁, h₂, k₁, k₂, e₁, e₂, cross₁, cross₂, deep, tiny q (θ * a / 2) (by positivity), h.both k le pc]
    with x long h₁ h₂ k₁ k₂ e₁ e₂ cross₁ cross₂ deep tiny both χ t B m pm r pr l
  have := long.pos
  obtain ⟨ψ₁, t₁, e₁⟩ := e₁ χ t
  obtain ⟨ψ₂, t₂, e₂⟩ := e₂ χ t
  have main := l.swap (b := b * x.s) (δ := θ * a / 2 * x.s / (x.l + 2) ^ q) (smul_nonneg pθ.le h.2) (smul_nonneg pθ.le k.2)
    (smul_add θ u v ▸ smul_le_smul_of_nonneg_left sum pθ.le) h₁.1 h₂.1 ⟨thick_top.additive_op t.1 Θ, ⟨by positivity, by positivity⟩,
      fun {N} on => by simpa using deep t ⟨both N (k₁.2.1 N on.2.1) (k₂.2.1 N on.2.2), on.1.mono fun _ _ => min_le_right ..⟩,
      fun {N} on z => by simpa using tiny t ⟨⟨z, both N (k₁.2.1 N on.2.1) (k₂.2.1 N on.2.2)⟩, on.1.mono fun _ _ => min_le_right ..⟩⟩
  replace cross₁ := cross₁ t₁ ((h₁.2.2 l).1.imp_left And.left); replace cross₂ := cross₂ t₂ ((h₂.2.2 l).1.imp_left And.left)
  grw [(h₁.2.2 l).2] at cross₁; grw [(h₂.2.2 l).2] at cross₂
  rw [e₁, e₂, add_sub_cancel_left, add_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos pθ, ← le_div_iff₀' pθ, add_sub_add_comm, ← mul_sub] at main
  have := norm_sub_le_of_le (E := ℝ) main (norm_mul_le_of_le (Real.norm_of_nonneg pθ.le).le (norm_sub_le_of_le (E := ℝ) cross₁ cross₂))
  rw [add_sub_cancel_right] at this
  refine this.trans (le_trans (b := x.s * ((a / 2 + (b₁ * A₁ + b₂ * A₂) * θ) * m + b / θ * r)) (le_of_eq (by field_simp; ring)) (by grw [small, add_halves]))

theorem Part.split (h : S.Part u) (k : S.Part v) (sum : u + v = S.D) (deep : ∃ b > 0, S.Deep (fun _ _ => True) ζ b) (tiny : S.Tiny (·.LiesOn G) ζ) :
    S.ev G S.D ζ = S.ev G u ζ + S.ev G v ζ := by
  obtain ⟨b, pb, deep⟩ := deep
  obtain ⟨A, pA, expand⟩ := S.exists_expand h.1
  obtain ⟨R, bdd⟩ := bounded_of_mem (Setup.X_mem h.1)
  have := bdd.nonneg
  refine (Submodule.Quotient.eq (y := degree u ζ + degree v ζ) _).2 fun a pa => ?_
  filter_upwards [h.piece one_pos, k.piece one_pos, expand, eventually_mul (b * (R + R * A)) (half_pos pa), Ioc_mem_nhdsGT one_pos] with θ h₁ h₂ e ⟨pθ, small⟩ one
  refine ⟨b, pb.le, fun q => ?_⟩
  filter_upwards [S.isLong, h₁, h₂, e, deep, tiny q _ (half_pos pa), S.theories bdd.norm] with x long h₁ h₂ e deep tiny norm χ t B m pm r pr l
  have := long.pos
  obtain ⟨ψ, t', e⟩ := e χ t
  have main := l.split (b := b * x.s) (δ := a / 2 * x.s / (x.l + 2) ^ q) (smul_nonneg pθ.le h.2) (smul_nonneg pθ.le k.2) (by rw [← smul_add, sum]) h₁.1 h₂.1
    ⟨thick_top.additive_op t.1 ζ, ⟨by positivity, by positivity⟩, fun {N} on => by simpa using deep t ⟨trivial, on.mono fun _ _ => min_le_right ..⟩,
      fun {N} on z => by simpa using tiny t ⟨⟨z, on.mono fun _ _ => min_le_left ..⟩, on.mono fun _ _ => min_le_right ..⟩⟩
  rw [e, ← add_assoc, ← sub_sub, mul_comm (X u), op_mul, op_mul, op_apply (ζ := X u)] at main
  have := norm_add_le_of_le (E := ℝ) main (norm_mul_le_of_le (Real.norm_of_nonneg pθ.le).le (norm_add_le_of_le (E := ℝ) (deep (norm thick_top t) ⟨trivial, (h₂.2.2 l).1.2⟩)
    (norm_mul_le_of_le ((Real.norm_of_nonneg pθ.le).trans_le one.2) (deep (norm thick_top t') ⟨trivial, (h₂.2.2 l).1.2⟩))))
  grw [sub_add_cancel, (h₂.2.2 l).2] at this
  exact this.trans (le_trans (b := x.s * ((a / 2 + b * (R + R * A) * θ) * m + b * r)) (le_of_eq (by field_simp; ring)) (by grw [small, add_halves]))

end Data

end FormsAsCovers.Infinity.True.Wall
