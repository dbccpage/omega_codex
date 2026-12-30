import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.BoundedFamilies

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
open Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Summit.Exact.Slope
open FormsAsCovers.Infinity.Norm (Setup)
variable {P ι : Type} [Fintype ι] {κ : TheoryConstantsCost} {Y : Space P} {Z τ v : P → ℝ} {C : ℕ} {K a : ℝ}

theorem sum_abs_thin (d : Z ∈ Y.Div) {v : ι → P → ℝ} (dv : ∀ i, v i ∈ Y.Div) (pv : ∀ i, 0 ≤ v i) (le : ∑ i, v i ≤ Z) :
    ∀ᶠ T in Y.rich, Rules T C K → ∀ {Θ : ι → Tests.Poly P} {a}, 0 ≤ a → (∀ i, NormThin T (v i) (Θ i) a) →
      ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → ∑ i, |T.op (X (v i) * Θ i) χ M| ≤ 6 * T.price 1 * (1 + T.cost 1) * T.cost 1 * a * Near.slope T δ M Z := by
  obtain ⟨n, big⟩ := exists_gt (Fintype.card ι)
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have pZ := (sum_nonneg fun i _ => pv i).trans le
  let u (j : ι × Fin n) := (n : ℝ) • v j.1 - (j.2 : ℝ) • Z
  have du j : u j ∈ Y.Div := by simp only [u]; divisor
  have sum i : ∑ k, (u (i, k) ⊔ 0) ⊓ Z = (n : ℝ) • v i := funext fun p => by
    have := sum_layers (mul_nonneg pn.le (pv i p)) (pZ p) n
    rw [sum_range, min_eq_left (mul_le_mul_of_nonneg_left (((single_le_sum (fun i _ => pv i) (mem_univ i)).trans le) p) pn.le)] at this
    simpa [u] using this
  have few p (q : 0 < Z p) : #{j | -Z p < u j p} ≤ (3 * n : ℝ) := by
    have one i : (#{k | -Z p < u (i, k) p} : ℝ) ≤ n / Z p * v i p + 2 := by
      have : 0 ≤ v i p := pv i p
      grw [card_le_card_of_injOn (t := range ⌈n / Z p * v i p + 1⌉₊) Fin.val (fun k m => mem_range.2 (Nat.lt_ceil.2 ?_)) Fin.val_injective.injOn,
        card_range, (Nat.ceil_lt_add_one (by positivity)).le]
      · linarith
      have : -Z p < n * v i p - k * Z p := by simpa [u] using m
      field_simp; linarith
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter, Nat.cast_sum]
    grw [sum_le_sum fun i _ => one i, sum_add_distrib, ← mul_sum, ← Finset.sum_apply, le p, sum_const, card_univ, nsmul_eq_mul, big.le]
    apply le_of_eq; field_simp; ring
  filter_upwards [sum_mass_layers (C := C) (K := K) d pZ du (by positivity) few, eventually_all.2 fun i => eventually_div (dv i),
    eventually_all.2 fun j => eventually_div (Y := Y) (u := (u j ⊔ 0) ⊓ Z) (by divisor)] with T h dv dE r Θ a pa on
  choose c pc on using on
  filter_upwards [h r, self_mem_nhdsWithin, eventually_all.2 fun j => eventually_dom_smul (dE j) 2⁻¹, eventually_all.2 fun i => Ioo_mem_nhdsGT (div_pos (pc i) pn)] with δ h (pδ : 0 < δ) dom small χ M test
  choose _ all using fun i => thick_top.exists_op test (Θ i)
  have pE j : 0 ≤ (u j ⊔ 0) ⊓ Z := le_inf le_sup_right pZ
  have one i : 2⁻¹ * δ * n * |T.op (X (v i) * Θ i) χ M| ≤ T.price 1 * a * ∑ k, T.mass (T.cone ((2⁻¹ * δ) • ((u (i, k) ⊔ 0) ⊓ Z)) M) := by
    rw [op_mul, mul_assoc, ← abs_of_pos pn, ← abs_mul, ← thick_top.op_X_smul (all i) trivial (dv i), ← sum, op_X_sum (all i) _ fun k => dE (i, k)]
    grw [abs_sum_le_sum_abs, mul_sum, mul_sum]
    refine sum_le_sum fun k _ => op_mul (T := T) ▸ (Exact.abs_mul_le_cone (on i) ⟨dE _, pE _⟩ (by positivity) (dom _) test
      (T.kills_mono (T.kills_cone (eff_smul ⟨dE _, pE _⟩ (by positivity)) M) fun p _ => ?_)).trans_eq (by ring)
    have le : ((u (i, k) ⊔ 0) ⊓ Z) p ≤ n * v i p := ((single_le_sum (fun k _ => pE (i, k)) (mem_univ k)).trans_eq (sum i)) p
    have : 0 ≤ v i p := pv i p
    simp only [Pi.smul_apply, smul_eq_mul]; grw [le, (small i).2.le]; apply le_of_eq; field_simp
  have := T.price_degreeNormBound_pos le_rfl
  refine le_of_mul_le_mul_left ?_ (show 0 < 2⁻¹ * δ * n by positivity)
  grw [mul_sum, sum_le_sum fun i _ => one i, ← mul_sum, ← Fintype.sum_prod_type', h M, mass_cone_eq pδ]
  apply le_of_eq; ring

variable [Divisors P] {F : Setup (whole P)}

theorem slants_of_finite {f : ι → F.coords} {Q : ι → Tests.Poly P} (mem : ∀ k, Q k ∈ F.polys) (dτ : τ ∈ (whole P).Div) (dv : v ∈ (whole P).Div) (pv : 0 ≤ v) (le : v ≤ F.z)
    (div : ∀ k, v * (f k).1 ∈ (whole P).Div) (h : ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < v p) → ∑ k, value U (f k) • F.cls (F.near F.z U) (Q k) = 0) (pa : 0 < a) :
    ∀ᶠ T in F.theories, Fit κ T → IsBoundedBySlope T F.z (∑ k, X (v * (f k).1) * Q k) ((1 + 2 * κ.K) * a) := by
  choose A norm using fun k => bounded_of_mem (mem k)
  obtain ⟨⟨ε, pε, small⟩, V, -, cV, eV⟩ := And.intro (exists_pos_mul_lt pa (∑ k, A k)) F.unit
  obtain ⟨J, _, E, good, cover⟩ := exists_points (z := F.z) (S := fun y => 0 < v y)
    (Q := fun E => E ∈ (whole P).Div ∧ ∃ t : ι → ℝ, ∀ y, 0 < F.z y → 0 < E y → ∀ k, |(f k).1 y - t k| ≤ ε) fun U _ =>
      let ⟨E, d, l, near⟩ := eventually_all.2 fun k => (tendsto_value U (f k)).eventually (Metric.closedBall_mem_nhds _ pε); ⟨E, ⟨d, _, fun y p => near y p p⟩, l⟩
  choose dE t close using good
  obtain ⟨w, hw, sum⟩ := exists_parts (F := fun i => E i ⊔ 0) univ (fun _ => by divisor) (fun _ => le_sup_right) dv pv fun y => by
    simp only [Finset.sum_apply, Pi.sup_apply, Pi.zero_apply]
    exact (le_or_gt _ 0).elim (·.trans (by positivity)) fun q => (le y).trans (cover y q)
  choose dw pw lw using hw
  have pos {i y} (q : 0 < w i y) : 0 < v y ∧ 0 < E i y := by simpa using q.trans_le (lw i y)
  replace close {i y} (q : 0 < w i y) := close i y ((pos q).1.trans_le (le y)) (pos q).2
  obtain ⟨x, hx⟩ : ∃ x : ι → P → ℝ, ∀ k, x k = v * (f k).1 - ∑ i, t i k • w i := ⟨_, fun _ => rfl⟩
  have dx k : x k ∈ (whole P).Div := by have := div k; rw [hx]; divisor
  have error k := eventually_slants (κ := κ) (dx k) F.dom.div pε fun y => by
    have e : x k y = ∑ i, ((f k).1 y - t i k) * w i y := by simp only [hx, sub_mul, sum_sub_distrib, ← mul_sum]; rw [← Finset.sum_apply y _ w, sum]; simp; ring
    grw [e, abs_sum_le_sum_abs, ← le y, ← sum, Finset.sum_apply, mul_sum]
    refine sum_le_sum fun i _ => (show 0 ≤ w i y from pw i y).eq_or_lt.elim (fun z => by simp [← z]) fun q => ?_
    grw [abs_mul, close q, abs_of_pos q]
  have bound i := normOn_of_based (K := κ.K) (u := Empty.elim) (sum_mem fun k (_ : k ∈ univ) => F.polys.smul_mem (mem k) (t i k)) nofun cV (dw i) dτ le_rfl pa fun U fin on =>
    based_of_norm le_rfl <| by
      rw [← sub_zero (F.cls _ _), ← h U fin (on.mono fun _ q => (pos q).1), map_sum, ← sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun k _ => ?_).trans (sum_mul _ A ε ▸ small.le)
      have near := le_of_tendsto (((tendsto_value U (f k)).mono_left (le_near fin.1)).sub_const (t i k)).abs (on.mono fun _ q => close q k)
      grw [map_smul, ← sub_smul, norm_smul, (norm k).cls, Real.norm_eq_abs, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_left near (norm k).2
  filter_upwards [F.rich (eventually_all.2 error), eventually_all.2 (norm · |>.3), F.rich (sum_abs_thin (C := κ.C) (K := κ.K) F.dom.div dw pw (sum ▸ le)), eventually_all.2 bound,
    F.rich (eventually_all.2 fun i => eventually_div (dw i)), F.rich (eventually_all.2 fun k => eventually_div (dx k)), F.rich (eventually_div (sup_div dτ (zero_mem _)))]
    with T error top main bound dw dx dτ fit
  have one := κ.one_le
  replace main := main fit.rules (Θ := fun i => ∑ k, t i k • Q k) (a := κ.K * (2 * a)) (by positivity) fun i => (exists_dom_inv (dw i)).elim fun n dom =>
    ⟨(n + 2 : ℝ)⁻¹, by positivity, fun c χ test M kills => by
      have on {N} (k : T.Kills ((n + 2 : ℝ)⁻¹ • w i) N) : T.LiesOn (w i) N := k.liesOn.of_smul
      have low y : w i y ≤ F.z y := (lw i y).trans (min_le_of_left_le (le y))
      simpa only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_add] using bound i (fit.thick ⟨dτ, le_sup_right⟩).2 1 one_pos nofun test
        ⟨(on kills).mono fun y _ => low y, (on kills).mono fun y q => (le_max_iff.1 (eV ▸ low y :)).resolve_right q.not_ge, fun N h _ => on (h (smul_nonneg (by positivity) (pw i)) dom kills)⟩⟩
  filter_upwards [(IsBoundedBySlope.sum (s := univ) fun k _ => error k fit (norm k).2 (normThin_of_top fun _ _ t _ m => (top k thick_top t).le m)).mono (b := a) (by rw [← mul_sum]; linarith), main]
    with δ error main χ M test
  have split k : T.op (X (v * (f k).1) * Q k) χ M = T.op (X (x k) * Q k) χ M + ∑ i, t i k * T.op (X (w i)) (T.op (Q k) χ) M := by
    obtain ⟨c, h⟩ := thick_top.exists_op test (Q k)
    rw [← eq_sub_iff_add_eq.1 (hx k), op_mul, op_mul, thick_top.op_X_add h.additive trivial (dx k) (by divisor), op_X_sum h _ (fun _ => by divisor)]
    simp only [thick_top.op_X_smul h trivial (dw _)]
  rw [show T.op (∑ k, X (v * (f k).1) * Q k) χ M = T.op (∑ k, X (x k) * Q k) χ M + ∑ i, T.op (X (w i) * ∑ k, t i k • Q k) χ M by
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, split, sum_add_distrib]; rw [sum_comm]; simp]
  have := T.cost_cut_constant_pos le_rfl; have := T.price_degreeNormBound_pos le_rfl; have := slope_nonneg (T := T) (δ := δ) (M := M) (z := F.z)
  grw [abs_add_le, error χ M test, abs_sum_le_sum_abs, main χ M test, show (6 : ℝ) ≤ 8 by norm_num]
  apply le_of_eq; unfold slopeBoundConstant; ring

theorem near_eq {U V : Ultrafilter P} (pos : ∀ᶠ p in V, 0 < F.z p) (le : V ≤ F.near F.z U) : F.near F.z V = F.near F.z U := by
  have dz := F.dom.div
  have on {E} (d : E ∈ (whole P).Div) (l : F.z ≤ᶠ[U] E) : ∀ᶠ p in V, 0 < E p := le ⟨E, d, l, fun _ _ _ => id⟩
  refine le_antisymm ?_ ?_ <;> refine fun _ ⟨E, d, l, sub⟩ => ⟨(2 : ℝ) • E, by divisor, ?_, fun p a b c => sub p a b (by simpa using c)⟩
  · exact (on (E := (2 : ℝ) • E - F.z) (by divisor) (l.mono fun _ _ => by dsimp; linarith)).mono fun _ h => (sub_pos.1 h).le
  · refine (U.em _).resolve_right fun k => ?_
    obtain ⟨p, a, b⟩ := ((on (E := (2 : ℝ) • (F.z - E)) (by divisor) (k.mono fun _ h => by dsimp at h ⊢; linarith)).and l).exists
    dsimp at a; linarith

theorem sum_cls_mul {f : ι → F.coords} {Q : ι → Tests.Poly P} {U} {q : P → Prop} (tame : v ∈ F.Tame) (pv : 0 ≤ v) (dτ : τ ∈ (whole P).Div) (fin : IsFinite F τ U) (near : ∀ᶠ p in F.near F.z U, q p)
    (h : ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < v p ∧ q p) → ∀ t : ι → ℝ, (∀ k, Tendsto (f k).1 U (𝓝 (t k))) → ∑ k, t k • F.cls (F.near F.z U) (Q k) = 0) :
    ∑ k, value U (f k) • F.cls (F.near F.z U) (X v * Q k) = 0 := by
  simp only [map_mul, ← mul_smul_comm, ← mul_sum]
  by_cases! off : ∀ᶠ p in F.near F.z U, v p ≤ 0
  · rw [Arch.cls_zero (off.mono fun p h => h.antisymm (pv p)) tame, zero_mul]
  obtain ⟨V, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 off)
  obtain ⟨⟨le, on⟩, l, top⟩ := And.intro (le_inf_iff.1 le) fin.2
  have dz := F.dom.div
  have pos : ∀ᶠ p in V, 0 < F.z p := le ⟨_, dz, .rfl, fun _ _ _ => id⟩
  have := h V ⟨pos, l + 1, le ⟨(l + 1 : ℝ) • F.z - τ, by divisor, top.mono fun _ _ => by dsimp; linarith, fun _ _ _ h => by simpa using h⟩⟩
    (Eventually.and (le_principal_iff.1 on) (le near)) _ fun k => (tendsto_value U (f k)).mono_left le
  rw [near_eq pos le] at this
  rw [this, mul_zero]

namespace Scope
variable {I : Type} {S : Scope P I}

theorem eventually_mem (d : v ∈ (whole P).Div) : ∀ᶠ H in Polar.large P, ∀ F : Setup (whole P), F.H = H → v ∈ F.Tame := by
  simpa using True.Wall.eventually_tame (Y := whole P) (fun _ => .rfl) (Set.singleton_subset_iff.2 d) (Set.countable_singleton v)

theorem eventually_coord {f} (h : f ∈ S.reals) (i) : ∀ᶠ H in Polar.large P, ∀ F : Setup (whole P), F.z = S.z → F.H = H → F.Coord (f i) :=
  ((eventually_mem (moderate_div h.2.1 i)).and (eventually_mem (moderate_div h.2.2 i))).mono fun _ k F ez e =>
    ⟨h.1.elim fun k le => ⟨(S.l i + 2) ^ k, by positivity, fun p => le (i, p)⟩, ez ▸ k.1 F e, ez ▸ k.2 F e⟩

theorem nil_of_points {f : ι → I → P → ℝ} {Q : ι → I → Tests.Poly P} {Δ : I → P → ℝ} (hf : ∀ s, f s ∈ S.reals) (hQ : ∀ s, Q s ∈ S.normed) (dΔ : ∀ i, Δ i ∈ (whole P).Div) (pΔ : 0 ≤ Δ)
    (h : ∀ i, ∃ τ ∈ (whole P).Div, ∃ L : ℝ, ∃ᶠ H in Polar.large P, ∀ F : Setup (whole P), F.z = S.z → F.H = H → ∀ U, IsFinite F τ U →
      (∀ᶠ p in U, 0 < Δ i p ∧ L * S.z p < S.W p) → ∀ t : ι → ℝ, (∀ s, Tendsto (f s i) U (𝓝 (t s))) → ∑ s, t s • F.cls (F.near F.z U) (Q s i) = 0) :
    S.Nil fun i => X (Δ i) * ∑ s, X (S.z * f s i) * Q s i := nil_of_tame fun i a pa => by
  obtain ⟨τ, dτ, L, h⟩ := h i
  obtain ⟨H, h, above, coord, tame, vars⟩ := (h.and_eventually ((Polar.eventually_above S.isBand_whole.convex).and ((eventually_all.2 fun s => eventually_coord (hf s) i).and ((eventually_mem (dΔ i)).and
    (eventually_all.2 fun s => (Q s i).vars.eventually_all.2 fun _ m => eventually_mem (MvPolynomial.mem_supported.1 ((hQ s).1 i) m)))))).exists
  have dz := S.isBand_whole.dz; have dW := S.isBand_whole.dW
  set v := S.z ⊓ ((S.W - (L + 1) • S.z) ⊔ 0) with ev
  have dv : v ∈ (whole P).Div := by rw [ev]; divisor
  have pv : 0 ≤ v := le_inf S.isBand_whole.nonneg le_sup_right
  have div s : v * f s i ∈ (whole P).Div := by
    convert moderate_div (mul_mem (S.reals_growing (moderate_const dv) 1 0 fun _ p => by simp [abs_of_nonneg (pv p)]; exact min_le_left ..) (hf s)).2.1 i using 1
    ext p; simp only [Pi.mul_apply, ← mul_assoc]; rw [mul_div_cancel_of_imp' fun e => by simp [v, e]]
  let F (n : ℕ) : Setup (whole P) := ⟨S.fibre above, S.κ.C, n + 2, one_le_size n⟩
  have main n (m : ℕ) := eventually_inf_principal.1 <| slants_of_finite (F := F n) (κ := S.κ) (f := fun s => ⟨f s i, coord s (F n) rfl rfl⟩) (Q := fun s => X (Δ i) * Q s i) (a := 1 / (m + 1))
    (fun s => mul_mem (Setup.X_mem (tame (F n) rfl)) (MvPolynomial.mem_supported.2 fun u m => vars s u m (F n) rfl)) dτ dv pv inf_le_left div
    (fun U fin on => sum_cls_mul (Q := (Q · i)) (q := fun p => L * S.z p < S.W p) (tame (F n) rfl) (pΔ i)
      dτ fin ⟨_, S.isBand_whole.deep L, on.mono fun p q => by simp [v] at q; dsimp [F, fibre]; linarith, fun _ _ _ => sub_pos.1⟩ (h (F n) rfl rfl))
    m.one_div_pos_of_nat
  have same := eventually_tame_null (ζ := X (Δ i) * ∑ s, X (S.z * f s i) * Q s i - ∑ s, X (v * f s i) * (X (Δ i) * Q s i)) S.isBand_whole (S.div i) <|
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (L + 2)).mono fun l le => toChow_eq.1 <| by
      simp only [mul_sum, map_sum, map_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_left_comm, ← Space.cls, Space.cls_congr (v := v * f s i) (fun p q => ?_) (moderate_div (hf s).2.1 i) (div s), Space.cls]
      refine congrArg (· * f s i p) (min_eq_left (le_max_of_le_left ?_)).symm
      have := (lt_min_iff.1 q).2
      dsimp at this ⊢; linarith [mul_le_mul_of_nonneg_right le (S.z_nonneg p)]
  filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 (main n), same, eventually_div dz, eventually_div (Space.mem_div (S.fibre above).convex)] with T main same dz dH fit
  obtain ⟨n, dom⟩ := ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2))).eventually (eventually_dom dH)).exists
  obtain ⟨m, small⟩ := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + 2 * S.κ.K)).mul_const (slopeBoundConstant T)).eventually_le_const (u := a) (by simpa)).exists
  replace main : IsBoundedBySlope T S.z (∑ s, X (v * f s i) * (X (Δ i) * Q s i)) ((1 + 2 * S.κ.K) * (1 / (m + 1))) := main n m ⟨fit.rules.const, dom.2, (fit.thick ⟨dz, S.isBand_whole.nonneg⟩).1⟩ fit
  generalize (∑ s, X (v * f s i) * (X (Δ i) * Q s i)) = θ at main same
  rw [map_sub] at same
  simpa only [sub_add_cancel, zero_add] using same.add (y := aeval T.log θ) (a' := a) (b' := a) <| .of_forall fun _ => Eventually.mono main fun δ main c χ M t _ => by
    have := slope_nonneg (T := T) (δ := δ) (M := M) (z := S.z); have := t.2
    refine Setup.le_of_eps (f := fun ε => (c + ε) * (a * T.mass M + a * Near.slope T δ M S.z)) fun ε p => ?_
    have pos : 0 < (c + ε)⁻¹ := by positivity
    have k := main _ M ((t.smul (c + ε)⁻¹).of_le (by rw [abs_of_pos pos, inv_mul_le_one₀ (by positivity)]; linarith))
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos, inv_mul_le_iff₀ (by positivity), ← mul_assoc _ (slopeBoundConstant T)] at k
    exact k.trans (by grw [small, ← mul_nonneg pa.le (T.mass_nonneg M), zero_add])

end Scope
end FormsAsCovers.Summit.Height
