import Gln.GaussianModel.AllRanks.ShtukaLowerBound.UnitPowerSpans
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Maass.Yomdin
open Fintype (card)
variable {Φ : Lin} [Tensor Φ] {k : SubField Φ} {ι I β : Type} [Fintype ι] [Fintype β] {Λ ε s T : ℝ}

def Cost.Lip (h : Cost k) (Λ : ℝ) : Prop := ∀ ⦃κ : Type⦄ [Finite κ] (A B : Φ.Sub κ), h A ≤ h B + Λ * dist A B

theorem Cost.Lip.div {h : Cost k} {u : ℝ} (l : h.Lip (Λ * u)) (p : 0 < u) : (h.div u).Lip Λ := fun _ _ A B => by
  simp only [Cost.div_toFun, abs_of_pos p]; grw [l A B]; exact le_of_eq (by field_simp)

theorem Cost.Lip.dist_le {h : Cost k} (l : h.Lip Λ) {κ : Type} [Finite κ] (A B : Φ.Sub κ) : dist (h A) (h B) ≤ Λ * dist A B :=
  abs_sub_le_iff.2 ⟨by linarith [l A B], by linarith [dist_comm A B ▸ l B A]⟩

theorem cost_tendsto_limUnder_of_lip {J : Type*} (𝒰 : Ultrafilter J) {c : J → Cost k} (l : ∀ j, (c j).Lip Λ) {κ : Type} [Finite κ] (A : J → Φ.Sub κ) :
    Tendsto (fun j => c j (A j)) 𝒰 (𝓝 (limUnder (𝒰 : Filter J) fun j => c j (A j))) := by
  obtain ⟨x, -, h⟩ := (isCompact_Icc (a := 0) (b := |Λ| * Nat.card κ)).ultrafilter_le_nhds' (𝒰.map fun j => c j (A j)) <| univ_mem' (f := (𝒰 : Filter J)) fun j =>
    ⟨(c j).nonneg _, by beta_reduce; grw [l j (A j) ⊥, (c j).const k.bot, zero_add, dist_comm, dist_of_le bot_le, rk_bot, sub_zero]; gcongr; exacts [rk_nonneg _, le_abs_self Λ, rk_le_card _]⟩
  exact tendsto_nhds_limUnder ⟨x, h⟩

theorem lip_tiltedCostHeight {F : SubField Φ} (H : Height k F) (l : 0 ≤ Λ) (e) : (tiltedCostHeight H Λ e).Lip Λ := fun _ _ A B => by
  subst e; simpa [abs_of_nonneg l] using tiltHt_le_add l (H.emb A) (H.emb B)

theorem tilt_scale {F : SubField Φ} (H : Height k F) (X : Sys Φ) (l : 0 ≤ Λ) (t : 0 ≤ T) : H.tilt X (Λ * T) ≤ (Λ + 1) * H.tilt X T := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' t (H.emb (X.source ⊓ X.kernel))
  rw [Height.tilt, Height.tilt, ← mul_div_assoc, ← e]
  exact div_le_div_of_nonneg_right ((tiltHt_le (by positivity) b _).trans (by
    nlinarith [mul_nonneg l (ht_nonneg b), mul_nonneg t (dist_nonneg (x := B) (y := H.emb (X.source ⊓ X.kernel)))])) X.rank_nonneg

@[reducible] def inUnits (V : Variety Φ ι) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (u : I → ℝ) (p : ∀ n, 0 < u n) : Varieties (fun _ : I => Φ) ι :=
  { 𝒰, term _ := V, unit := u, unit_pos := p }

def sizeCostPlusError (V : Variety Φ ι) (top : V.field = ⊤) (u : ℝ) : Cost V.const := (Cost.sum univ fun i => tiltedCostHeight (V.height i) u top).div u

theorem tiltedCostHeight_le_size_mul (V : Variety Φ ι) (top) {u : ℝ} (p : 0 < u) (i) {κ : Type} [Finite κ] (A : Φ.Sub κ) :
    tiltedCostHeight (V.height i) u top A ≤ sizeCostPlusError V top u A * u := by
  rw [sizeCostPlusError, Cost.div_toFun, abs_of_pos p, div_mul_cancel₀ _ p.ne']
  exact single_le_sum (fun i _ => (tiltedCostHeight (V.height i) u top).nonneg A) (mem_univ i)

variable [Complete Φ] (V : Variety Φ ι)

omit [Complete Φ] in
theorem tilt_box_mul {𝓕 : Varieties (fun _ : I => Φ) ι} {P X} (b : 𝓕.Box P fun _ => s) (x : 𝓕.Over X) (i) (l : 0 ≤ T) : 𝓕.tilt (P * X) i T ≤ 𝓕.tilt X i T + 2 * s := by
  have o := b.even.over
  grw [← o.tilt_le_of_nat (b.even.tilt_le i) l]
  refine le_of_tendsto_of_tendsto ((o.mul x).tendsto_tilt i l) ((x.tendsto_tilt i l).add ((o.tendsto_tilt i l).const_mul 2)) ?_
  filter_upwards [x, o] with n x y
  have := 𝓕.unit_pos n
  grw [Pi.mul_apply, mul_comm (P n), Height.tilt_mul_le_two _ x y (by positivity), add_div, mul_div_assoc]

variable (ι) in
theorem hullAt_le : ∃ C > 0, ∀ (𝓕 : Varieties (fun _ : I => Φ) ι) X (s T Λ : ℝ), 𝓕.Over X → 0 < s → 0 < T → 0 ≤ Λ →
    𝓕.hullAt X (fun _ => s) Λ ≤ C * (T ^ card ι + (∑ i, (𝓕.tilt X i T + 3 * s)) / T * Λ) := by
  obtain ⟨ε, ε0, e⟩ := Degree.exists_small (fun ε => max ε (card ι * (card ι + 3) * ε)) (b := 1 / 4) (by simp)
  rw [max_lt_iff] at e
  have ε1 : 0 < 1 - ε := by linarith
  obtain ⟨L, L0, large⟩ : ∃ L > 0, (card ι + 2) / ε + ε ≤ L := ⟨_, by positivity, le_rfl⟩
  obtain ⟨η, η0, small⟩ := Degree.exists_small (fun η => max (η + (card ι + 2) / ε * (η + η / ε)) (2 * (1 + L) * η)) (b := ε) (by simpa)
  rw [max_lt_iff] at small
  have fine : Fine (#(univ : Finset ι) + 2) ε η L := ⟨by positivity, ε0, ε1, η0, small.1.le, large⟩
  refine ⟨4 / ((1 - ε) * L) ^ card ι + 4 * L, by positivity, fun 𝓕 X s T Λ x s0 T0 l => ?_⟩
  obtain ⟨P, κ, pad, h⟩ := Varieties.exists_isPad (X := fun _ : Unit => X) (fun _ => x) fun _ => s0
  have o := pad.box.even.over.mul x
  have p := pad.unit_pos
  obtain ⟨E, t, box, flat⟩ := (absorbed_iff o p).1 (h ()).1
  have z : 0 ≤ ∑ i, (𝓕.tilt X i T + 3 * s) := sum_nonneg fun i _ => by linarith [x.tilt_nonneg i T0.le]
  generalize sum : ∑ i, (𝓕.tilt X i T + 3 * s) = b at z
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, 4 / ((1 - ε) * L) ^ card ι * T ^ card ι = c := ⟨_, by positivity, rfl⟩
  choose! K sub _ full tangent using fun n (m : 𝓕.const n ((P * X) n).source) => Sys.exists_minimiser m (mul_pos c0 (p n)).le
  have share (σ) (lt : 4 * L * (b / T) < σ) : ∀ᶠ n in 𝓕.𝒰, (K n).rank < σ * ((P * X) n).rank := by
    have σ0 : 0 < σ := lt_of_le_of_lt (by positivity) lt
    by_contra no
    have k := (Filter.Eventually.and o (Ultrafilter.eventually_not.2 no)).mono fun n h => And.intro (sub n h.1.source) (not_lt.1 h.2)
    have ok := o.of_share σ0 k
    have ax := box.axes univ
    have one := (flat.sub_mul o ax.prod (ax.unit p) σ0 k).le_one (ax.mul ok) (ax.unit p) (Λ := (card ι + 1) * 4) (by positivity)
    have tilt (i) : ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).tilt (K n) (T * 𝓕.unit n) ≤ (𝓕.tilt X i T + 3 * s) / σ * 𝓕.unit n := by
      exact ok.eventually_tilt_le T0.le (by grw [o.tilt_sub σ0 k i T0.le, tilt_box_mul pad.box x i T0.le]; gcongr; norm_num)
    obtain ⟨n, ⟨⟨⟨two, tilt⟩, box'⟩, ok⟩, o⟩ := (((((Varieties.tendsto_hullIn (ax.mul ok) (ax.unit p) (by positivity)).eventually_le_const (one.trans_lt one_lt_two)).and
      (eventually_all.2 tilt)).and (box.box (min η (η * (T / L))) (by positivity))).and ok |>.and o).exists
    have u0 := 𝓕.unit_pos n
    have t0 := box.pos n
    have μ0 := ax.unit p n
    have box' := box'.mono (t' := η * (T * 𝓕.unit n / L)) (by grw [min_le_right]; exact le_of_eq (by ring)) (min_le_left ..)
    have y := two_hulls (𝓕.term n).rich fine (u := fun _ => T * 𝓕.unit n / L) (μ := 4 * (κ n * ∏ i, t n i))
      (fun i _ => ⟨box'.over i, box'.same i, by positivity, mul_pos (t0 i) u0⟩) (fun i _ j _ ne => box'.other ne) small.2.le ok (mul_pos c0 (p n)) le_rfl
      (by simp only [← ec, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, mul_pow]; field_simp) (by positivity)
    have κ0 := p n
    rw [Sys.hull_eq_div, full n o.source _ (by positivity) le_rfl, mul_div_cancel_right₀ _ ok.pos.ne', div_self (by positivity), mul_div_cancel₀ _ L0.ne'] at y
    grw [sum_le_sum fun i _ => div_le_div_of_nonneg_right (tilt i) (by positivity)] at y
    rw [← sum_div, ← sum_mul, ← sum_div, sum, zero_mul, zero_add, card_univ, ← mul_assoc _ 4, div_mul_eq_div_div_swap] at y
    have : b / σ * 𝓕.unit n / (T * 𝓕.unit n / L) < 1 / 4 := by field_simp at lt ⊢; linarith
    linarith [e.2, (Nat.cast_nonneg _ : (0 : ℝ) ≤ card ι)]
  have : 𝓕.hullAt X (fun _ => s) Λ ≤ c + 4 * L * (b / T) * Λ := Degree.le_of_small (fun δ => c + (4 * L * (b / T) + δ) * Λ) fun δ d => by
    refine (h ()).2 Λ l ▸ le_of_tendsto (Varieties.tendsto_hullIn o p l) ?_
    filter_upwards [share _ (lt_add_of_pos_right _ d), o] with n share o
    have κ0 := p n
    have u := tangent n o.source (Λ * κ n) (by positivity)
    grw [Sys.raw_le_mul_rank (Λ := c * κ n) o.source (by positivity), o.raw_eq_rank_mul_hull] at u
    refine (div_le_iff₀ κ0).2 (le_of_mul_le_mul_left ?_ o.pos)
    linarith [mul_le_mul_of_nonneg_left share.le (mul_nonneg l κ0.le), mul_nonneg (mul_pos c0 κ0).le (K n).rank_nonneg]
  grw [this, ← ec, mul_assoc (4 * L), mul_add]
  gcongr <;> simp <;> positivity

theorem absorbs_small (l : 1 ≤ Λ) (e : 0 < ε) : ∃ δ > 0, ∀ u > 0, ∀ X : Sys Φ, X.Over V.const V.field → (∀ i, (V.height i).tilt X u ≤ δ * u) →
    V.hull X (fun _ => u) (Λ * u ^ card ι) / u ^ card ι ≤ 1 + ε := by
  by_contra! no
  choose u p X o small big using fun n : ℕ => no _ (Nat.one_div_pos_of_nat (n := n))
  let 𝓕 := inUnits V (hyperfilter ℕ) u p
  have x : 𝓕.Over X := .of_forall o
  have r := x.rational (a := 0) fun i T => le_of_tendsto_of_tendsto' (x.tendsto_tilt i T.cast_nonneg)
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).const_mul (T + 1 : ℝ)) fun n =>
    (div_le_iff₀ (p n)).2 (by grw [tilt_scale _ _ T.cast_nonneg (p n).le, small, mul_assoc, one_div])
  obtain ⟨P, κ, pad, h⟩ := Varieties.exists_isPad (X := fun _ : Unit => X) (a := fun _ => 1) (fun _ => x) fun _ => one_pos
  have ev := pad.box.even.mul (r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..))
  have le : 𝓕.hullAt X (fun _ => 1) Λ ≤ 1 := by
    rw [← (h ()).2 Λ (by linarith), (h ()).1.even pad.unit_pos ev (by simpa)]
    simpa using Varieties.hullIn_le ev.over pad.unit_pos zero_le_one
  linarith [ge_of_tendsto' (b := 1 + ε) (Varieties.Volume.tendsto_term_hull x (a := fun _ => 1) (Λ := Λ) (fun _ => one_pos) (by linarith)) fun n => by
    simpa [𝓕] using (big n).le]

theorem cost_nonincreasing_le_of_near (top : V.field = ⊤) : ∃ δ > 0, ∀ u > 0, ∀ η > 0, ∀ (x : InvertibleMatrixClass Φ) (a : Auto Φ) A, dist A a.1.graph ≤ 1 / 4 →
    (∀ i, tiltedCostHeight (V.height i) u top (matrixClass a / x).graph ≤ δ * u) → ∃ E, Height.IsBox V.height E (fun _ => u) η η ∧ ∀ (M) {Λ : ℝ} (l : 0 ≤ Λ),
      let h := excess M V.rich l; h x.graph ≤ 2 * h A + 68 * h.sys (∏ i, E i) + 4 * h (x / x).graph := by
  classical
  obtain ⟨δ, d, abs⟩ := absorbs_small V (Λ := 2448) (ε := 1 / 4896) (by norm_num) (by norm_num)
  refine ⟨δ, d, fun u u0 η η0 x a A near small => ?_⟩
  have o : (pairSys V.const (matrixClass a / x)).Over V.const V.field := top ▸ over_pairSys V.rich _
  have sw : V.const.Swaps ⊤ := top ▸ V.swaps
  have abs := abs u u0 _ o fun i => by rw [← sys_tiltedCostHeight _ u0.le top, cost_sys_pairSys_eq_graph V.rich]; exact small i
  have one := V.hull_one (a := fun _ => u) (fun _ => u0) (pow_pos u0 (card ι)).le
  have μ0 := pow_pos u0 (card ι)
  rw [prod_const, card_univ, min_self] at one
  generalize u ^ card ι = μ at abs one μ0
  obtain ⟨E, κ, box, κ0, h⟩ := V.exists_pad (a := fun _ => u) (ε := min η (μ / 4896)) {(1, μ), (pairSys V.const (matrixClass a / x), 2448 * μ)} (fun _ => u0) (by positivity)
  have e := Sys.Over.prod (s := univ) fun i _ => box.over i
  have lo := (abs_le.1 ((h (1, μ) (by simp) .one μ0.le).trans (min_le_right ..))).1
  have hi := (abs_le.1 ((h (_, 2448 * μ) (by simp) o (by positivity)).trans (min_le_right ..))).2
  simp only [mul_one, one, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ κ0, div_le_iff₀ κ0, div_le_iff₀ μ0] at lo hi abs
  obtain ⟨R, near', cheap⟩ := exists_near_le_mul_sys (A := (matrixClass a / x).graph) (t := 16) (ε := 1 / 2448) V.rich sw e (mul_pos μ0 κ0) (by norm_num) (by norm_num)
    (by linarith [mul_pos μ0 κ0]) (by
      grw [← cost_sys_pairSys_eq_graph V.rich, ← hull_mul_eq _ _ o e, mul_comm _ (∏ i, E i), show μ * κ / (1 / 2448) = 2448 * μ * κ by ring, hi, abs]; linarith) (by norm_num)
  refine ⟨E, box.mono (min_le_left ..) (min_le_left ..), fun M Λ l => ?_⟩
  obtain ⟨y, i, -, rfl⟩ := x.exists_indep a a
  obtain ⟨g, eq⟩ := InvertibleMatrixClass.exists_perm (a * y⁻¹)
  rw [matrixClass_mul_of_indep (Auto.indep_inv i.symm).symm, matrixClass_inv, ← div_eq_mul_inv (matrixClass a)] at eq
  have u := (excess M V.rich l).le_of_near V.rich sw y (A := (perm g⁻¹ R).relSymm.relComp A) (excess_submodular ..)
  have v : dist ((perm g⁻¹ R).relSymm.relComp A) y.1.graph ≤ 1 / 2 := by
    rw [← eq, ← (perm g⁻¹).dist_eq, perm_inv_perm] at near'
    rw [show y.1.graph = ((a * y⁻¹)⁻¹ * a).1.graph by simp, Auto.graph_mul, Auto.graph_inv, relComp, relComp, relSymm_relSymm, relSymm_relSymm]
    grw [dist_map_le, dist_inf_inf, dist_comap_le, dist_comap_le, near, near']; norm_num
  have z := (excess M V.rich l).nonneg y.1.graph
  grw [v, Cost.relComp_le, Cost.relSymm, Cost.perm_eq, cheap] at u
  norm_num [Cost.apply_graph_matrixClass] at u ⊢; linarith

variable {V} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : I → ℝ} (p : ∀ n, 0 < u n) {top : V.field = ⊤}

include top in
theorem over_pairs (x : I → InvertibleMatrixClass Φ) : (inUnits V 𝒰 u p).Over fun n => pairSys V.const (x n) :=
  .of_forall fun _ => (over_pairSys V.rich _).mono le_rfl top.ge

omit [Complete Φ] [Unbounded (𝒰 : Filter I)] in
include p in
theorem Agree.of_tilt {x y : I → InvertibleMatrixClass Φ} (h : ∀ i, ∀ ε > 0, ∀ᶠ n in 𝒰, tiltedCostHeight (V.height i) (u n) top (x n / y n).graph ≤ ε * u n) :
    Agree (fun n => sizeCostPlusError V top (u n)) 𝒰 x y := by
  have this (i) : Tendsto (fun n => tiltedCostHeight (V.height i) (u n) top (x n / y n).graph / u n) 𝒰 (𝓝 0) := tendsto_order.2
    ⟨fun _ l => .of_forall fun n => l.trans_le (div_nonneg (Cost.nonneg ..) (p n).le),
      fun _ e => (h i _ (half_pos e)).mono fun n h => ((div_le_iff₀ (p n)).2 h).trans_lt (half_lt_self e)⟩
  simpa only [Agree, sizeCostPlusError, Cost.div_toFun, Cost.sum_toFun, abs_of_pos (p _), sum_div, sum_const_zero] using tendsto_finsetSum univ fun i _ => this i

theorem Agree.deg_eq {x y : I → InvertibleMatrixClass Φ} (a : Agree (fun n => sizeCostPlusError V top (u n)) 𝒰 x y) : (inUnits V 𝒰 u p).Rational (fun n => pairSys V.const (x n / y n)) ∧
    ∀ i, (inUnits V 𝒰 u p).deg (fun n => pairSys V.const (x n / y n)) i = 0 := by
  have o := over_pairs (𝒰 := 𝒰) (top := top) p fun n => x n / y n
  refine (o.rational (a := 0) fun i T => le_of_tendsto_of_tendsto' (o.tendsto_tilt i T.cast_nonneg) (by simpa using Tendsto.const_mul (T + 1 : ℝ) a) fun n =>
    (div_le_iff₀ (p n)).2 ?_).imp_right fun h i => (h i).antisymm (Varieties.deg_nonneg ..)
  grw [tilt_scale _ _ T.cast_nonneg (p n).le, ← sys_tiltedCostHeight _ (p n).le top, cost_sys_pairSys_eq_graph V.rich, tiltedCostHeight_le_size_mul V top (p n), mul_assoc]

theorem cost_hull_le_of_sys_le_add_negligible {X Y M : I → Sys Φ} {z : β → I → InvertibleMatrixClass Φ} (x : (inUnits V 𝒰 u p).Over X) (y : (inUnits V 𝒰 u p).Over Y) (m : (inUnits V 𝒰 u p).Over M)
    (a : ∀ b, Agree (fun n => sizeCostPlusError V top (u n)) 𝒰 (z b) 1) (le : ∀ (n) (h : Cost V.const), h.sys (X n) ≤ h.sys (Y n) + ∑ b, h (z b n).graph) (l : 0 ≤ Λ) :
    (inUnits V 𝒰 u p).hull (X * M) Λ ≤ (inUnits V 𝒰 u p).hull (Y * M) Λ := by
  classical
  have t {X} (x : (inUnits V 𝒰 u p).Over X) := Varieties.tendsto_curry_hullOver univ x (.of_forall fun _ => l) tendsto_const_nhds
  have r (b) := (a b).deg_eq p
  simp only [Pi.one_apply, div_one] at r
  have s := (t (y.mul m)).add (tendsto_finsetSum univ fun b _ => (t (m.mul (r b).1.over)).sub (t m))
  simp only [fun b => Varieties.hullOver_mul_eq (s := univ) m (r b).1 (fun i _ => (r b).2 i) l, sub_self, sum_const_zero, add_zero] at s
  rw [← Varieties.hullOver_univ (x.mul m) l, ← Varieties.hullOver_univ (y.mul m) l]
  refine le_of_tendsto_of_tendsto_of_frequently (t (x.mul m)) s ((frequently_curry_iff _).2 (.of_forall fun P => Filter.Eventually.frequently ?_))
  filter_upwards [x, y, P.over.mul m] with n x y o
  have κ0 := P.unit_pos univ n
  have e {X : Sys Φ} {F} (x : X.Over V.const F) := hull_mul_eq (M := P.sys n * M n) V.rich (mul_nonneg l κ0.le) x o
  simp only [Pi.mul_apply, mul_comm (M n), mul_left_comm (P.sys n), ← sub_div, ← sum_div, ← add_div, e x, e y, e (over_pairSys V.rich _), cost_sys_pairSys_eq_graph V.rich,
    add_sub_cancel_left]
  grw [le n, add_assoc]

end Grand.Lower
