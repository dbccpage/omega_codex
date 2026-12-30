import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.ProductRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.GroundFieldShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open Robustness.Link (PolarisedCircleProduct breadth)
open Far.Line (IsNear)
open Grand (PolyFun)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

variable [NeZero d]

omit [NeZero d] in
theorem ample_mid {H'} (T : PolarisedCircleProduct Y H H') {q} : IsAmple (Y.line.all.rich H') q → IsAmple (Y.all.rich H) (T.mid q)
  | ⟨c, pos, k⟩ => ⟨c, pos, IsConvex.congr (Summit.Line.isConvex_middle k) fun x => congrArg (_ - c * ·) (congrFun T.polar x)⟩

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_line (K : ℕ) : ∃ W ≥ (d + 1 : ℝ), ∃ Λ > (0 : ℕ), ∃ C : ℝ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {q n δ ω 𝒵 θ η}
    (χ : PolyFun (Deg H)), IsAmple (Y.line.all.rich H') q → X.IsBig H → 0 ≤ q.1 → IsLong q.1 n δ → (T.L : ℝ) = 2 * n * Λ → Tendsto ω (𝓝[>] 0) (𝓝 0) →
    Covers.IsDeep (T.mid q) (26 * W) ω 𝒵 M 1 → (∀ a, In W (T.mid q) a → dim M a = χ a) → θ ∈ Set.Ioc 0 1 → Covers.deepModuleThinness d W ω 1 θ + 2 * cost d W * θ ≤ η → C * δ ≤ η →
      ∃ (N : Y.line.Mod H') (E : Y.line.Cx H'), IsThick E ∧ IsRough q K θ (cost d W) η N E.obj.chi ∧
        (∀ z a, 0 ≤ z.1 → (T.mid z).1 ∈ 𝒵 → In 1 q z → In K q a → Summit.Model.reach N a (a + z) 1 = 0) ∧
        ∀ {t b} (dom : H.1 ∘ Prod.fst ∈ Deg H'), IsFull X (T.mid q) t b → ∃ v : Deg H', v.1 = (n : ℝ) • (Prod.snd ⊔ 0) ∧
          |t (fun a => E.obj.chi ((old Y dom).deg a + v)) - t (fun a => E.obj.chi ((old Y dom).deg a)) - t χ / (2 * Λ)| ≤ b * η := by
  obtain ⟨J, ext, J0⟩ := ((exists_extends d).and (eventually_gt_atTop 0)).exists
  obtain ⟨⟨K₁, -, slice⟩, K₂, wide, round⟩ := And.intro (exists_slice d J0) (exists_rounding (d + 1) (K + (2 * J + 2)))
  obtain ⟨Λ, long, C, C0, product⟩ := exists_product d (K₁ + K₂)
  obtain ⟨W, eW⟩ : ∃ W : ℝ, W = Λ + (d + 1) := ⟨_, rfl⟩
  have large : d + 1 ≤ W := by simp [eW]
  have c0 := cost_twist_constant_pos d W; have d0 := d.cast_nonneg (α := ℝ); have Λ1 : (1 : ℝ) ≤ Λ := mod_cast (by omega)
  refine ⟨W, large, Λ, by omega, (1 + 6 * J) * K₂ * C * cost d W, fun {P _ X Y H H'} T M q n δ ω 𝒵 θ η χ am big pos shape eL lim deep same mθ thin tiny => ?_⟩
  have om := ample_mid T am; have cq : Cvx q := am.nef; have cp : Cvx (T.mid q) := om.nef
  have δ0 := shape.small.1; have n0 : (0 : ℝ) < n := mod_cast shape.pos
  have half : Covers.IsDeep (T.mid q) (2 * W) ω 𝒵 M 1 := deep.mono om (by linarith)
  have sub {a} {k : ℕ} (i : In k (T.mid q) a) (l : k ≤ Λ := by omega) : In W (T.mid q) a := i.mono cp (by rify at l; linarith)
  have good (a) (i : In Λ (T.mid q) a) : dim M a ≤ cost d W ∧ Link.rowKoszulLength M (scalars om.axes) (T.mid q) a ≤ 0 := ⟨(half.dim_le om large (sub i)).trans_eq (mul_one _),
    defect_nonpos_of_isExactAt om (deep.exactAt om (by linarith) (sub i) (eW ▸ i.add (in_of (x := d + 1) (a := (d + 1) • T.mid q) cp (abs_of_nonneg (by positivity)).le)))⟩
  obtain ⟨N, _, h, flaws⟩ := product T am om big shape eL deep c0.le good
  replace good {a} {k : ℕ} (i : In k (T.mid q) a) (l : k ≤ Λ := by omega) := good a (i.mono cp (Nat.cast_le.2 l))
  have few {a} {k : ℕ} (i : In k q a) (l : k ≤ Λ := by omega) : dim N a ≤ cost d W := (h.dim_le a).trans (good (in_mid T i) l).1
  have step {a v x} {k : ℕ} (i : In k q a) (m : x ∈ Set.Ioc 0 1) (c : Cvx v) (le : Cvx (x • q - v)) (l : k + 1 ≤ Λ := by omega) :
      letI r := Covers.deepModuleThinness d W ω 1 x + 2 * cost d W * x; Kernels N a v r ∧ |dim N (a + v) - dim N a| ≤ r := by
    have x0 := m.1
    obtain ⟨first, second⟩ := half.thin om large (v := T.mid v) (sub (in_mid T i)) (sub (k := k + 1) (((in_mid T i).add (in_mid T (.of c le))).mono cp (by simp [m.2]))) m
      (Summit.Line.isConvex_middle c) (Summit.Line.isConvex_middle le)
    refine ⟨(h.kernels c first).mono (le_add_of_nonneg_right (by positivity)), ?_⟩
    have : 0 ≤ dim M (T.mid a) := ENNReal.toReal_nonneg
    grw [h.dim_sub, second, shape.breadth_le cq x0.le (.of c le), (good (in_mid T i)).1, eL, ← Λ1]; exact le_of_eq (by field_simp; ring)
  have slow {ε : ℝ} (z : 0 < ε) : ∀ᶠ x in 𝓝[>] 0, x ∈ Set.Ioc 0 1 ∧ Covers.deepModuleThinness d W ω 1 x + 2 * cost d W * x ≤ ε := Eventually.and (Ioc_mem_nhdsGT one_pos) <|
    ((Covers.tendsto_deepModuleThinness lim d W 1).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)).eventually_le_const (by simpa)
  have tight : IsTight N q K₂ := fun ε z => (slow z).mono fun x ⟨m, l⟩ c i => (step i m (cq.smul m.1.le) Cvx.zero.congr).1.mono l
  obtain ⟨E, near, thick⟩ := round N (m := cost d W) (η := C * (δ * cost d W)) am (by positivity) (fun c i => ⟨few i, flaws c (i.mono cq (by simp))⟩) tight
  have r0 : 0 ≤ K₂ * (C * (δ * cost d W)) := by positivity
  refine ⟨N, E, thick, ⟨h.plain, h.thick, ⟨q, Cvx.zero.congr, (cq.smul zero_le_two).congr, h.plain, fun a ε z => ?_, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => ?_⟩,
    fun a i => few i, fun a i => (step i mθ (cq.smul mθ.1.le) Cvx.zero.congr).imp (·.mono thin) fun k => sub_le_iff_le_add'.1 (le_of_abs_le (k.trans thin)),
    ⟨_, E, near.mono (fun c i => In.mono (K := K) (p := q) (a := c) i cq (Nat.cast_le.2 le_self_add)) (by linarith only [tiny, mul_nonneg J.cast_nonneg r0]), isSoft_of_thin pos ((isThick_iff am).1 thick), rfl⟩,
    fun ε z => ?_⟩, fun z a z0 m x y => ?_, fun {t b} dom full => ?_⟩
  · filter_upwards [deep.firm (T.mid a) ε z, self_mem_nhdsWithin] with x k (x0 : 0 < x) using h.kernels (Cvx.polar.smul x0.le) (by rwa [map_smul, T.mid_polar])
  · obtain ⟨x, m, l⟩ := (slow z).exists
    exact (Covers.eventually_narrow am m.1).mono fun y ⟨y0, k⟩ => (step (k := 1) (a := -q) (in_of (x := -1) cq (by simp)) m (Cvx.polar.smul y0.le) k).2.trans l
  · filter_upwards [tight ε z, self_mem_nhdsWithin] with x k (x0 : 0 < x) c i
    rw [← RegularPairs.rank_act_eq_toReal_erank (hasRows N), rank_act _ rfl]
    exact k c (In.mono i cq (Nat.cast_le.2 (by omega))) 1 (Y.line.all.one (smul_nonneg x0.le pos)) isUnit_one
  · have sub {a} (i : In (K + 1 : ℕ) q a) : In (26 * W) (T.mid q) (T.mid a) := (sub (in_mid T i)).mono cp (by linarith)
    exact h.kills (le_add_of_nonneg_right z0) (deep.kills _ m (z0 ⟨·, 0⟩) _ _ (sub (y.mono cq (by simp))) (sub ((y.add x).mono cq (by simp))) rfl)
  obtain ⟨v, ev, iv⟩ := exists_deg (u := (n : ℝ) • (Prod.snd ⊔ 0)) q (((convex_abs.add (Summit.Line.isConvex_snd 1)).const_mul (half_pos n0).le).congr fun x => by dsimp; clear * -; grind)
    ((shape.ends.add ((convex_abs.add (Summit.Line.isConvex_snd (-1))).const_mul (half_pos n0).le)).congr fun x => by dsimp; clear * -; grind)
  have bv : breadth v = n := show (Link.slopes v).1 + (Link.slopes v).2 = _ by
    rw [(Link.HasSlopes.of_eq (w := (0, n)) 0 fun _ _ z => by simp [ev, z.le, mul_comm] : Link.HasSlopes v.1 _).eq, zero_add]
  have key (x : ℝ) (m : x ∈ Set.Icc 0 1) :
      |t (fun a => E.obj.chi ((old Y dom).deg a + x • v)) - (x + 4 * (K₁ + K₂)) / (2 * Λ) * t χ| ≤ 3 * (b * J * (K₂ * (C * (δ * cost d W)))) := by
    have x0 := m.1
    have mid (a) : T.mid ((old Y dom).deg a + x • v) = a := Subtype.ext (funext fun p => show a.1 p + x * v.1 (p, 0) = _ by simp [ev])
    have first := slice dom N (x • v) (m := cost d W) om (((x + 4 * (K₁ + K₂)) / (2 * Λ)) • χ) full.nonneg (fun a i => by
      have zero : breadth ((old Y dom).deg a) = 0 := (Link.breadth_nonneg fun _ => le_rfl).antisymm' (by simpa using Link.breadth_nonneg (a := -(old Y dom).deg a) fun _ => le_rfl)
      refine ⟨?_, (h.dim_le _).trans (by rw [mid]; exact (good i).1), (h.flaw (x := scalars om.axes) (Q := (old Y dom).deg (T.mid q)) (fun i => value_mem (om.axes.mem i)) fun _ => rfl).trans (by rw [mid]; exact (good i).2)⟩
      rw [h.dim, mid, same a (sub i), map_add, map_smul, zero, bv, eL, show (0 + x • (n : ℝ) + (K₁ + K₂ : ℕ) * (4 * n)) / (2 * n * Λ) = (x + 4 * (K₁ + K₂)) / (2 * Λ) by simp; field_simp,
        min_eq_right (div_le_one_of_le₀ (by rify at long; linarith only [long, m.2, Λ1]) (by positivity)), max_eq_right (by positivity)]; rfl)
      fun ε z => (slow z).mono fun y ⟨k, l⟩ a i => h.kernels (Exact.Pulls.fst (cp.smul k.1.le)) <| by
        rw [mid]
        exact (half.thin om large (sub i) (sub (k := K₁ + 1) ((i.add (.of (K := y) (cp.smul k.1.le) Cvx.zero.congr)).mono cp (by simp [k.2]))) k (cp.smul k.1.le) Cvx.zero.congr).1.mono
          (by linarith only [l, mul_pos c0 k.1])
    have shift : In 2 q (x • v) := (iv.smul x0).mono cq (by linarith only [m.2])
    have second := value_directImage_of_isNear (dom := dom) (N := N.twist (x • v)) (f := fun _ => hasRows N _) (J := J) (K := 2 * J)
      (RegularPairs.near_twist _ near (k' := (2 * J : ℝ) • q) fun c i => (In.add (K := 2 * J) (a := c) i shift).mono cq (by simp))
      ((isThick_iff am).2 (squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw am.nef shift _ _ E)
        (by simpa only [mul_zero] using ((isThick_iff am).1 thick).const_mul (cost (d + 1) 2)))) am full.nonneg fun a i =>
        ⟨(IsConvex.add (Exact.Pulls.fst i.1) (shape.middle.const_mul J.cast_nonneg)).congr fun z => show J * q.1 (z.1, 0) + a.1 z.1 + _ = 2 * J * q.1 z + a.1 z.1 by ring,
          (IsConvex.add (Exact.Pulls.fst i.2) (shape.middle.const_mul J.cast_nonneg)).congr fun z => show J * q.1 (z.1, 0) - a.1 z.1 + _ = 2 * J * q.1 z - a.1 z.1 by ring⟩
    obtain ⟨σ, k⟩ := ext full Y Y.Cᵐᵒᵖ
    have y := k.value_comparison_of_near cp le_rfl first.1 second
    rw [eq_of_abs_sub_nonpos ((k.value_comparison_of_near cp le_rfl first.1 first).trans (by simp)), abs_sub_comm] at y
    exact le_of_eq_of_le (congrArg abs (congrArg₂ _ (congrArg t (funext fun _ => by simp [Large.chi])) (t.map_smul _ χ).symm)) y
  have x := abs_le.1 (key 0 (by simp)); have y := abs_le.1 (key 1 (by simp))
  simp only [zero_smul, add_zero, one_smul, div_eq_mul_inv] at x y ⊢
  have z := mul_le_mul_of_nonneg_left (show 6 * J * (K₂ * (C * (δ * cost d W))) ≤ η by linarith only [tiny, r0]) full.pos.le
  exact ⟨v, ev, abs_le.2 ⟨by linarith only [x, y, z], by linarith only [x, y, z]⟩⟩

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_descent : ∃ K ≥ (1 : ℝ), ∃ W : ℝ, ∃ A > (0 : ℝ), ∀ a > 0, ∀ b, ∀ᶠ δ : ℝ in 𝓝 0, ∀ {I : Type} {l : Filter I} {H : (convex P).Convex} {H'} {t' : I → Test H'} {D'} {q : I → Deg H'}
    (dom : H.1 ∘ Prod.fst ∈ Deg H'), (H'.1 ⟨·, 0⟩) = H.1 → X.IsBig H → X.line.IsBig H' → Deep X.line l t' D' q a → ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in l,
      ∀ {p : Deg H} {t n D}, ((q i).1 ⟨·, 0⟩) = p.1 → IsLong (q i).1 n δ → IsFull X p t b → IsFull X.line (q i) (t' i) b → AreSmall X.line.self (D' i) (K⁻¹ • q i) → (∀ z ∈ D' i, (z ⟨·, 0⟩) ∈ D) →
        (∀ v : Deg H', v.1 = (n : ℝ) • (Prod.snd ⊔ 0) → ∀ ⦃Y : X.Over⦄ ⦃F : Y.line.Cx H'⦄, IsThick F →
          |t (fun a => F.obj.chi ((old Y dom).deg a + v)) - t fun a => F.obj.chi ((old Y dom).deg a)| ≤ |value (t' i) F|) →
        ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsFine D (W • p) E → HasModulus p ω 1 E → |value t E| ≤ A * a := by
  obtain ⟨K, K3, A, A0, C, C0, rough⟩ := exists_rough (d + 1)
  obtain ⟨W, large, Λ, Λ0, B, line⟩ := exists_line d ⌈K⌉₊
  have W0 : 0 < W := lt_of_lt_of_le (Nat.cast_add_one_pos d) large
  obtain ⟨J, deep⟩ := (Covers.exists_deep X (K := 676 * (26 * W)) (by positivity)).exists
  have := cost_twist_constant_pos d W
  refine ⟨K, by linarith, J, 2 * Λ * (A * cost d W + 1), by positivity, fun a a0 b => ?_⟩
  have lim (c : ℝ) := (continuous_const_mul c).tendsto' 0 0 (mul_zero c)
  obtain ⟨η, η0, (cheap : _ * η ≤ a)⟩ := ((lim (C * (a + b + 1) + b)).eventually_le_const a0).exists_gt
  refine ((lim B).eventually_le_const η0).mono fun δ tiny I l H H' t' D' q dom mid big big' bound ω slow => ?_
  have slower := Covers.tendsto_slower slow 1
  obtain ⟨θ, mθ, thin⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) <|
    ((Covers.tendsto_deepModuleThinness slower d W 1).add ((lim (2 * cost d W)).mono_left nhdsWithin_le_nhds)).eventually_le_const (u := η) (by simpa)).exists
  obtain ⟨ν, (ν0 : 0 < ν), rough⟩ := (eventually_mem_nhdsWithin.and (rough θ mθ (cost d W) η η0)).exists
  refine (rough (X := X.line) (l := l) (H := fun _ => H') (t := t') (D := D') (p := q) (e := 0) (by rwa [add_zero]) a0.le).mono
    fun i rough p t n D ep long full full' small sub slope Y E fine mod => ?_
  have am : IsAmple (Y.all.rich H) p := full.ample
  have cq : Cvx (q i) := full'.ample.nef
  obtain ⟨M, h, same, -⟩ := deep big am fine mod slow
  simp only [one_mul] at h
  obtain ⟨⟨L⟩, R, -⟩ := And.intro (h.nonempty_flat big) (Link.exists_exists_shift_rep Y.full)
  have n0 := long.pos
  let T : PolarisedCircleProduct Y.flat H H' := ⟨R, ⟨2 * n * Λ, by positivity⟩, mid⟩
  obtain rfl : T.mid (q i) = p := Subtype.ext ep
  obtain ⟨N, F, thick, k, kills, near⟩ := line T (Grand.GradedComplexes.hilbert E) full'.ample big full'.nonneg long (by simp [T]) slower (h.next am big (by positivity) L)
    (fun a i => (Covers.dim_next L a).trans (same a (i.mono am.nef (by linarith)))) mθ thin tiny
  have more {a} (i : In K (q i) a) := i.mono cq (Nat.le_ceil K)
  obtain ⟨v, ev, near⟩ := near dom full
  have key := rough (M := N) big' full' small ⟨k.plain, k.thick, k.steady, fun _ i => k.size (more i), fun _ i => k.thin (more i), k.worth.mono cq (Nat.le_ceil K) le_rfl,
    fun ε z => (k.isFirmModule ε z).mono fun _ h c i => h c (more i)⟩
    (fun g m j l => kills g _ (small _ m).1 (sub _ m) (In.mono (small.dom m) cq (inv_le_one_of_one_le₀ (by linarith))) (more (in_of (x := j) cq (by rwa [Nat.abs_cast]) (by simp; module))))
    Cvx.zero le_rfl (.of_nonneg (by simpa using smul_nonneg ν0.le full'.nonneg)) fun a j _ _ => by
      rw [Pi.zero_apply, smul_zero, add_zero, Summit.Model.reach, sub_self, of_one, N.act_one, ModuleCat.hom_id, LinearMap.range_id]; exact le_add_of_nonneg_right η0.le
  replace near := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le near)
  rw [abs_div, abs_of_pos (a := (2 * Λ : ℝ)) (by positivity), sub_le_iff_le_add, div_le_iff₀' (by positivity)] at near
  rw [mul_assoc]
  exact near.trans (mul_le_mul_of_nonneg_left (by linarith only [(slope v ev thick).trans key, cheap]) (by positivity))

end FormsAsCovers.Summit.Far.Spare
