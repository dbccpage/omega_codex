import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.ModerateCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
open FormsAsCovers.Near FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
variable {P I J : Type} {κ : TheoryConstantsCost} {z W H F u D : P → ℝ} {a b c R : ℝ} {T : Sheaves P}

theorem tame_of_smul {x} (pc : 0 < c) (le : c ≤ 1) (n : 0 ≤ z) (h : Tame T (c • z) W F x a b) : Tame T z W F x a (b * c) := Eventually.mono h fun l h => by
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨by simpa using ((continuous_id.div_const c).tendsto 0).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ p => div_pos p pc⟩ : Tendsto (· / c) (𝓝[>] 0) (𝓝[>] 0)).eventually h] with δ h d χ M t on
  refine (h d χ M t (on.mono fun p _ => min_le_min_left _ (by dsimp; grw [mul_le_of_le_one_left (n p) le]))).trans_eq ?_
  simp only [Near.slope, smul_smul, div_mul_cancel₀ _ pc.ne', abs_div, abs_of_pos pc, div_div_eq_mul_div]; ring

theorem within_smul {Z} (pc : 0 < c) (n : 0 ≤ z) (h : Within z W Z (a * c) u) : Within (c • z) W Z a u :=
  h.exists.elim fun k h => ((tendsto_natCast_atTop_atTop.atTop_mul_const pc).eventually_ge_atTop k).mono fun _ le p m deep =>
    (h p m (deep.trans_le' ((mul_le_mul_of_nonneg_right le (n p)).trans_eq (mul_assoc ..)))).trans_eq (mul_assoc ..)

theorem exists_dom_inv (d : z ∈ T.Div) : ∃ n : ℕ, T.Dom 1 ((n + 2 : ℝ)⁻¹ • z) :=
  (((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2))).eventually (eventually_dom d)).exists).imp fun n h =>
    have p : (0 : ℝ) < n + 2 := by positivity
    (h.smul (abs_of_pos (inv_pos.2 p)).le).mono (by field_simp; rfl)

theorem op_cone {Θ χ δ} {E : P → ℝ} (e : T.Eff E) (p : 0 < δ) (d : T.Dom 1 ((δ : ℝ) • E)) (t : T.IsTest (fun _ => True) c χ) (M) :
    δ * |T.op (X E * Θ) χ M| = |T.op Θ (T.act (T.todd (δ • E)) χ) (T.cone (δ • E) M)| := by
  have t' := (normLE_todd_log le_rfl d).1 thick_top t
  have x : T.op (X (δ • E)) (T.op Θ χ) = T.act (1 - T.shift (-(δ • E))) (T.op Θ (T.act (T.todd (δ • E)) χ)) := by
    rw [op_X, op_apply]; simp only [← Module.End.mul_apply, ← map_mul, Sheaves.log]; congr 2; ring
  conv_lhs => rw [← abs_of_pos p, ← abs_mul, op_mul, ← thick_top.op_X_smul (thick_top.exists_op t Θ).choose_spec trivial e.1, x]
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, act_shift (neg_mem d.div), Module.End.one_apply,
    thick_top.additive_op t'.additive Θ (T.ext_cone ⟨d.div, smul_nonneg p.le e.2⟩ M) trivial trivial trivial, add_sub_cancel_left]

variable [Divisors P]

theorem exists_within (κ : TheoryConstantsCost) : ∃ B > 0, ∀ {z W F u : P → ℝ} {a : ℝ}, IsBand (whole P) z W → F ∈ (whole P).Div → u ∈ (whole P).Div → 0 < a →
    Within z W {p | 0 < F p} a u → ∀ᶠ T in (whole P).rich, Fit κ T → Tame T z W F (T.log u) 0 (B * a) :=
  (exists_tame_within κ.C).imp fun B => .imp_right fun h z W F u a band dF du pa w => by
    have p (n : ℕ) : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
    filter_upwards [eventually_div band.dz, eventually_countable_forall.2 fun n => h ⟨PointedCone.smul_mem _ (p n).le band.convex, smul_nonneg (p n).le band.nonneg, band.concave⟩ dF du
      (div_pos pa (p n)) (within_smul (p n) band.nonneg (by rwa [div_mul_cancel₀ _ (p n).ne']))] with T dz h fit
    obtain ⟨n, dom⟩ := exists_dom_inv dz
    exact (tame_of_smul (p n) (inv_le_one_of_one_le₀ (one_le_size n)) band.nonneg (h n _ fit.rules dom)).mono le_rfl (by field_simp; rfl)

theorem eventually_flat (band : IsBand (whole P) z W) (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (du : u ∈ (whole P).Div) (h : NearConvex (whole P) z W {p | 0 < D p} u)
    (k : NearConvex (whole P) z W {p | 0 < D p} (-u)) (pa : 0 < a) : ∀ᶠ T in (whole P).rich, Fit κ T → Tame T z W F (aeval T.log (X D * X u : Tests.Poly P)) a a := by
  obtain ⟨A, -, flat⟩ := exists_tame κ.C κ.K
  have p (n : ℕ) : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
  have near {Z u} (h : NearConvex (whole P) z W Z u) (n m : ℕ) : NearConvex (whole P) ((n + 2 : ℝ)⁻¹ • z) W Z ((m : ℝ) • u) :=
    (h.smul band.nonneg m.cast_nonneg).imp fun _ => .imp_right fun h _ q => within_smul (p n) band.nonneg (h _ (mul_pos q (p n)))
  have deep := band.deep
  filter_upwards [eventually_div band.dz, eventually_div dD, eventually_div du, eventually_countable_forall.2 fun l : ℕ =>
    (eventually_div (Y := whole P) (u := (W - (l : ℝ) • z) ⊔ 0) (sup_div (deep l) (zero_mem _))).and (eventually_div (inf_div dD (sup_div (deep l) (zero_mem _)))),
    eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m : ℕ => flat ⟨PointedCone.smul_mem _ (p n).le band.convex, smul_nonneg (p n).le band.nonneg, band.concave⟩
      dD (zero_mem _) (Submodule.smul_mem _ (m : ℝ) du) (by simpa using near h n m) (by simpa using near k n m)] with T dz dD du deep flat fit
  obtain ⟨⟨n, dom⟩, j, small⟩ := And.intro (exists_dom_inv dz) (exists_dom_inv dD)
  have price := T.price_degreeNormBound_pos le_rfl; have e := eff_smul ⟨dD, pD⟩ (p j).le
  obtain ⟨ε, pε, less⟩ := exists_pos_mul_lt (mul_pos (p j) pa) (T.price 1 ^ 2)
  obtain ⟨m, pm, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat A).eventually_le_const pε)).exists
  have le := inv_le_one_of_one_le₀ (one_le_size n)
  replace flat := ((tame_of_smul (p n) le band.nonneg (flat n m fit.rules dom (dom_nef (zero_mem _) (by simpa using T.nef)) ε pε)).log_smul (Submodule.smul_mem _ _ du) (m : ℝ)⁻¹).mono
    (by rwa [abs_of_pos (by positivity), inv_mul_eq_div] : _ ≤ ε) (b' := ε) ((mul_le_of_le_one_left (by positivity) (by simpa using m.cast_inv_le_one)).trans (mul_le_of_le_one_right pε.le le))
  rw [inv_smul_smul₀ (by positivity)] at flat
  refine Eventually.mono flat fun l flat => (flat.and self_mem_nhdsWithin).mono fun δ ⟨flat, (pδ : 0 < δ)⟩ c χ M t on => le_of_mul_le_mul_left ?_ (p j)
  rw [← op_apply, op_cone ⟨dD, pD⟩ (p j) small t, op_X]
  refine (flat _ _ _ ((normLE_todd_log le_rfl small).1 thick_top t) (((liesOn_cone e M).of_smul.inf ((thick_liesOn _).cone e (on.mono fun _ _ => le_max_of_le_left (min_le_right ..)))
    ⟨dD, pD⟩ ⟨(deep l).1, le_sup_right⟩ (deep l).2).mono fun _ q => min_le_min_left _ (max_le le_rfl (by simpa using (lt_min_iff.1 q).2 : (0 : ℝ) < _).le))).trans ?_
  have := t.2; have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (δ • z) M)
  unfold Near.slope
  grw [T.cone_comm (eff_smul ⟨dz, band.nonneg⟩ pδ.le) e, Sheaves.mass_cone_le e le_rfl small, Sheaves.mass_cone_le e le_rfl small]
  linear_combination c * (T.mass M + T.mass (T.cone (δ • z) M) / |δ|) * less.le

def theories (κ : TheoryConstantsCost) (H : P → ℝ) (R : ℝ) : Filter (Sheaves P) := (whole P).rich ⊓ 𝓟 {T | Fit κ T ∧ R • T.H - H ∈ T.Nef}

theorem theories_of {q : Sheaves P → Prop} (h : ∀ᶠ T in (whole P).rich, Fit κ T → q T) : ∀ᶠ T in theories κ H R, q T := eventually_inf_principal.2 (h.mono fun _ h m => h m.1)

theorem theories_le {G R'} (pc : 0 ≤ c) (h : IsConvex (c • H - G)) (le : c * R ≤ R') : theories κ H R ≤ theories κ G R' :=
  le_inf inf_le_left <| le_principal_iff.2 <| mem_inf_principal.2 <| (eventually_nef (Y := whole P) h).mono fun T n m =>
    ⟨m.1, by convert add_mem (add_mem n (PointedCone.smul_mem _ pc m.2)) (PointedCone.smul_mem _ (sub_nonneg.2 le) T.nef) using 1; module⟩

namespace Scope
variable (S : Scope P I) {θ ξ : I → Tests.Poly P} {𝓣 : Filter (Sheaves P)} {i : I}

def Normed (θ : I → Tests.Poly P) : Prop := ∀ᶠ H in Polar.large P, ∀ R, ∃ c, Slow S.l c ∧ ∀ i, ∀ᶠ T : Sheaves P in theories S.κ H R, T.NormLE (aeval T.log (θ i)) (c i)

def normed : Subalgebra ℝ (I → Tests.Poly P) where
  carrier := {θ | (∀ i, θ i ∈ MvPolynomial.supported ℝ ((whole P).Div : Set (P → ℝ))) ∧ S.Normed θ}
  add_mem' h k := by
    refine ⟨fun i => add_mem (h.1 i) (k.1 i), (Eventually.and h.2 k.2).mono fun _ x R => ?_⟩
    obtain ⟨⟨_, s, h⟩, _, t, k⟩ := And.intro (x.1 R) (x.2 R)
    exact ⟨_, s.add t, fun i => ((h i).and (k i)).mono fun _ x => by simpa using x.1.add x.2⟩
  mul_mem' h k := by
    refine ⟨fun i => mul_mem (h.1 i) (k.1 i), (Eventually.and h.2 k.2).mono fun _ x R => ?_⟩
    obtain ⟨⟨_, s, h⟩, _, t, k⟩ := And.intro (x.1 R) (x.2 R)
    exact ⟨_, s.mul t, fun i => ((h i).and (k i)).mono fun _ x => by simpa using x.1.mul x.2⟩
  algebraMap_mem' c := ⟨fun _ => Subalgebra.algebraMap_mem _ c, .of_forall fun _ _ => ⟨_, .const |c|, fun _ => .of_forall fun T => by simpa using normLE_const (T := T) c⟩⟩

def Holds (𝓣 : Filter (Sheaves P)) (i : I) (θ : Tests.Poly P) (a : ℝ) : Prop := ∀ᶠ T in 𝓣, Tame T S.z S.W (S.piece i) (aeval T.log θ) a a

def Nil (θ : I → Tests.Poly P) : Prop := ∀ᶠ H in Polar.large P, ∀ R (k : ℕ), ∀ᶠ i in Filter.comap S.l atTop, S.Holds (theories S.κ H R) i (θ i) (1 / (S.l i + 2) ^ k)

variable {S}
theorem normed_slow {c : I → ℝ} (s : Slow S.l c) : (fun i => .C (c i)) ∈ S.normed :=
  ⟨fun _ => Subalgebra.algebraMap_mem .., .of_forall fun _ _ => ⟨_, s.abs, fun i => .of_forall fun T => by simpa using normLE_const (T := T) (c i)⟩⟩

theorem normed_X {u} (h : u ∈ moderate P S.l) : (fun i => X (u i)) ∈ S.normed := by
  obtain ⟨B, -, price⟩ := exists_bound S.κ.C
  refine ⟨fun i => MvPolynomial.X_mem_supported.2 (moderate_div h i), ((semi_of_mem h).both (semi_of_mem (neg_mem h))).mono fun H k R => k.exists.elim fun j k =>
    ⟨_, (((Slow.const (|R| + 1)).mul (.power j)).abs).mul (.const B), fun i => theories_le zero_le_one (G := H) (R' := |R| + 1) (by simpa using .zero) (by linarith [le_abs_self R]) ?_⟩⟩
  refine eventually_inf_principal.2 ?_
  filter_upwards [eventually_nef (Y := whole P) (u := (S.l i + 2 : ℝ) ^ j • H + u i) ((k i 1 1 (by simp)).congr (by simp)),
    eventually_nef (Y := whole P) (u := (S.l i + 2 : ℝ) ^ j • H - u i) ((k i (-1) 1 (by simp)).congr (by simp [sub_eq_add_neg]))] with T up down ⟨fit, nef⟩ Q c χ q t
  replace nef := PointedCone.smul_mem _ (show 0 ≤ (S.l i + 2 : ℝ) ^ j by positivity) nef
  have dom : T.Dom ((|R| + 1) * (S.l i + 2) ^ j) (u i) := ⟨by convert add_mem nef up using 1; module, by convert add_mem nef down using 1; module⟩
  have p : 0 < (|R| + 1) * (S.l i + 2) ^ j := by positivity
  generalize (|R| + 1) * (S.l i + 2) ^ j = r at dom p
  replace dom : T.Dom 1 (r⁻¹ • u i) := (dom.smul (abs_of_pos (inv_pos.2 p)).le).mono (by field_simp; rfl)
  have k := ((normLE_todd_log le_rfl dom).2 q t).smul r
  rw [price T fit.rules.const, ← mul_assoc] at k
  exact ⟨q.additive_act t.additive _, k.2, fun m => le_of_eq_of_le (by rw [← op_apply, ← op_X, Pi.smul_apply, smul_eq_mul, ← q.op_X_smul t m dom.div, smul_inv_smul₀ p.ne']) (k.le m)⟩

theorem normed_comap (h : θ ∈ S.normed) (e : J → I) : (fun j => θ (e j)) ∈ (S.comap e).normed :=
  ⟨fun _ => h.1 _, h.2.mono fun _ h R => let ⟨_, s, h⟩ := h R; ⟨_, s.comp e, fun _ => h _⟩⟩

theorem Holds.mono {θ} (h : S.Holds 𝓣 i θ a) (le : a ≤ b) : S.Holds 𝓣 i θ b := Eventually.mono h fun _ h => h.mono le le
theorem Holds.add {θ ξ} (h : S.Holds 𝓣 i θ a) (k : S.Holds 𝓣 i ξ b) : S.Holds 𝓣 i (θ + ξ) (a + b) := (h.and k).mono fun _ x => by simpa using x.1.add x.2
theorem Holds.mul {θ ξ} (h : S.Holds 𝓣 i θ a) (k : ∀ᶠ T in 𝓣, T.NormLE (aeval T.log ξ) b) : S.Holds 𝓣 i (ξ * θ) (b * a) := (h.and k).mono fun _ x => by simpa [mul_comm ξ] using x.1.mul x.2
theorem Holds.smul {θ} (h : S.Holds 𝓣 i θ a) (c : ℝ) : S.Holds 𝓣 i (.C c * θ) (|c| * a) := h.mul (.of_forall fun T => by simpa using normLE_const (T := T) c)
theorem holds_zero (p : 0 ≤ a) : S.Holds 𝓣 i 0 a := .of_forall fun _ => by simpa using (Tame.of_normLE (normLE_const 0)).mono (by simpa) p

theorem nil_of_slow (h : ∀ᶠ H in Polar.large P, ∀ R, ∃ c, Slow S.l c ∧ ∀ k : ℕ, ∀ᶠ i in Filter.comap S.l atTop, S.Holds (theories S.κ H R) i (θ i) (c i * (1 / (S.l i + 2) ^ k))) : S.Nil θ :=
  h.mono fun _ h R k => let ⟨_, ⟨j, s⟩, h⟩ := h R; (h (j + k)).mono fun i h => h.mono (by grw [le_of_abs_le (s i), pow_add]; field_simp; rfl)

theorem Nil.add (h : S.Nil θ) (k : S.Nil ξ) : S.Nil (θ + ξ) :=
  nil_of_slow <| (h.and k).mono fun _ x R => ⟨_, .const 2, fun k => ((x.1 R k).and (x.2 R k)).mono fun _ x => (x.1.add x.2).mono (two_mul _).ge⟩

theorem Nil.mul (h : S.Nil θ) (k : ξ ∈ S.normed) : S.Nil (ξ * θ) :=
  nil_of_slow <| (h.and k.2).mono fun _ x R => (x.2 R).imp fun _ => .imp_right fun n k => (x.1 R k).mono fun i h => h.mul (n i)

theorem nil_of_tame (h : ∀ i, ∀ a > 0, ∀ᶠ T in (whole P).rich, Fit S.κ T → Tame T S.z S.W (S.piece i) (aeval T.log (θ i)) a a) : S.Nil θ :=
  .of_forall fun _ _ _ => .of_forall fun i => theories_of (h i _ (by positivity))

theorem nil_zero : S.Nil 0 := .of_forall fun _ _ _ => .of_forall fun _ => holds_zero (by positivity)

theorem Nil.congr (h : S.Nil θ) (e : ∀ i D, (whole P).toChow D (ξ i) = (whole P).toChow D (θ i)) : S.Nil ξ := by
  simpa using h.add (ξ := ξ - θ) (nil_of_tame fun i _ p => (eventually_tame_null S.isBand_whole (S.div i) (.of_forall fun _ => toChow_eq.1 (e i _))).mono fun _ h _ => h.mono p.le p.le)

theorem nil_small {u : I → P → ℝ} {Z : I → P → Prop} (h : ξ ∈ S.normed) (du : ∀ i, u i ∈ (whole P).Div)
    (kill : ∀ i D, ∀ w ∈ (whole P).Div, (∀ p, 0 < D p → Z i p → w p = 0) → ξ i * X w ∈ (whole P).null D)
    (small : ∀ k : ℕ, ∀ᶠ i in Filter.comap S.l atTop, Within S.z S.W {p | 0 < S.piece i p ∧ Z i p} (1 / (S.l i + 2) ^ k) (u i)) : S.Nil fun i => ξ i * X (u i) := by
  obtain ⟨B, pB, tame⟩ := exists_within (P := P) S.κ
  refine nil_of_slow (h.2.mono fun H h R => (h R).elim fun c ⟨s, norm⟩ => ⟨_, s.mul (.const B), fun k => (small k).mono fun i small => ?_⟩)
  have pa : 0 < 1 / (S.l i + 2 : ℝ) ^ k := by positivity
  generalize 1 / (S.l i + 2 : ℝ) ^ k = a at small pa
  have dz := S.isBand_whole.dz; replace du := du i
  set v := u i ⊓ a • S.z ⊔ -(a • S.z) with ev
  have dv : v ∈ (whole P).Div := by rw [ev]; divisor
  have first : S.Holds (theories S.κ H R) i (X v) (B * a) := (theories_of (tame S.isBand_whole (S.div i) dv pa (.of_forall fun _ p _ _ =>
    abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self (mul_nonneg pa.le (S.z_nonneg p)))⟩))).mono fun _ h => by simpa using h.mono (mul_pos pB pa).le le_rfl
  have rest : S.Holds (theories S.κ H R) i (ξ i * X (u i) - ξ i * X v) 0 := (eventually_tame_null S.isBand_whole (S.div i) (Eventually.mono small fun L le => mem_null.2 <|
    (mem_null.1 (kill i _ _ (sub_mem du dv) fun p q m => by
      obtain ⟨x, y⟩ := abs_le.1 (le p ⟨(lt_min_iff.1 q).1, m⟩ (sub_pos.1 (lt_min_iff.1 q).2)); simp [v, x, y])).symm.trans (by
      have e := cls_add (D := S.piece i ⊓ (S.W - (L : ℝ) • S.z)) (sub_mem du dv) dv
      simp only [sub_add_cancel, Space.cls] at e; simp only [map_sub, map_mul, e]; ring) |>.symm)).filter_mono inf_le_left
  simpa [mul_assoc] using (first.mul (norm i)).add rest

theorem exists_diagonal {θ : ℕ → I → Tests.Poly P} (h : ∀ K, S.Nil (θ K)) : ∃ K₀ : ℕ → ℕ, Tendsto K₀ atTop atTop ∧ ∀ K ≤ K₀, S.Nil fun i => θ (K (S.l i)) i := by
  choose G cG h using fun K => (eventually_convex.and (h K)).exists
  choose M size using fun K => (cG K).exists_size
  have pM K : 0 < M K + 1 := by linarith [(size K).nonneg]
  obtain ⟨H, dom⟩ := (semi_of_mem (neg_mem (growing_of_semi (u := fun K p => (M K + 1)⁻¹ * G K p) ((Slow.const 1).of_le fun ⟨K, p⟩ => by
    have pos := Grand.Limit.majorant_pos p
    rw [abs_div, abs_mul, abs_of_pos pos, div_le_one pos, abs_of_pos (inv_pos.2 (pM K)), inv_mul_le_iff₀ (pM K)]; exact (size K p).trans (by linarith))
    (.of fun K => (cG K).const_mul (inv_pos.2 (pM K)).le)))).eventually.and eventually_convex |>.exists
  obtain ⟨j, above⟩ := dom.1.exists
  let q (m n : ℕ) := ∀ K ≤ m, ∀ i, S.l i = n → S.Holds (theories S.κ H m) i (θ K i) (1 / (S.l i + 2) ^ m)
  have late m : ∀ᶠ n in atTop, q m n := (Set.finite_le_nat m).eventually_all.2 fun K _ => eventually_comap.1 <| (h K _ m).mono fun _ h =>
    h.filter_mono (theories_le (c := (M K + 1) * (K + 2) ^ j) (by have := pM K; positivity) (((above K).const_mul (pM K).le).congr fun _ => by have := pM K; dsimp; field_simp; ring) le_rfl)
  classical
  have lim : Tendsto (fun n => Nat.findGreatest (q · n) n) atTop atTop := tendsto_atTop.2 fun m => ((eventually_ge_atTop m).and (late m)).mono fun _ h => Nat.le_findGreatest h.1 h.2
  refine ⟨_, lim, fun K le => (Polar.eventually_above dom.2).mono fun H' more R k => eventually_comap.2 ?_⟩
  filter_upwards [late 0, lim.eventually_ge_atTop k, lim.eventually_ge_atTop ⌈R⌉₊] with n zero lk lR i e
  subst e
  exact ((Nat.findGreatest_spec (P := (q · _)) (Nat.zero_le _) zero _ (le _) i rfl).mono (by gcongr; exact one_le_size _)).filter_mono
    (theories_le zero_le_one (more.congr (by simp)) (by simpa using lR))

end Scope
end FormsAsCovers.Summit.Height
