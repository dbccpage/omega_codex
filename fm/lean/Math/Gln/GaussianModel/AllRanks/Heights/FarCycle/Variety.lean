import Gln.GaussianModel.AllRanks.Heights.FarCycle.ThinCellProducts

noncomputable section

namespace Grand.FarCycle.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Lower Finset

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Base W 𝔢 ι) {X Y : Sys C.Φ}
  {a l l' : ι → ℝ} {ε Λ : ℝ}

structure Widens (Y : Sys C.Φ) (l : ι → ℝ) : Prop where
  «over» : Y.Over C.k ⊤
  nonneg : 0 ≤ l
  covers {a w : ι → ℝ} : (∀ i, 0 < a i) → a ≤ w → ∀ ε > 0, ∀ᶠ N in atTop, Sys.Covers C.k ε (C.pad a (w + l) N) (Y * C.pad a w N)

namespace Widens
variable {C}
omit [Nonempty ι]

protected theorem one : C.Widens 1 0 := ⟨.one, le_rfl, fun _ _ _ p => .of_forall fun _ => by simpa using (Sys.Covers.refl _ _).mono p.le⟩

protected theorem mul (h : C.Widens X l) (k : C.Widens Y l') : C.Widens (X * Y) (l + l') := ⟨h.1.mul k.1, add_nonneg h.2 k.2, fun p le ε e => by
  filter_upwards [h.3 p (le_add_of_le_of_nonneg le k.2) _ (half_pos e), k.3 p le _ (half_pos e)] with N u v
  simpa [mul_assoc, add_assoc, add_comm l] using u.trans (v.mul_left h.1)⟩

protected theorem prod {α : Type*} {s : Finset α} {X : α → Sys C.Φ} {l : α → ι → ℝ} (h : ∀ a, C.Widens (X a) (l a)) : C.Widens (∏ a ∈ s, X a) (∑ a ∈ s, l a) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons a s _ ih => simpa only [prod_cons, sum_cons] using (h a).mul ih

end Widens

theorem widens_cell (j) {l ψ : ℝ} (p : 0 < ψ) (le : ψ ≤ l) : C.Widens (C.cell j l ψ) (Pi.single j (l + 1)) := by
  refine ⟨C.over_cell j (p.trans_le le) p, by simp; linarith, fun {a w} pos wide ε e => ?_⟩
  have t := (tendsto_const_div_atTop_nhds_zero_nat (a j)).const_mul 2
  filter_upwards [eventually_gt_atTop 0, t.eventually_le_const (u := ψ) (by simpa), (t.div_const ψ).eventually_le_const (u := ε) (by simpa)] with N n u v
  have b i : 0 < a i / N := div_pos (pos i) (mod_cast n)
  rw [pad, pad, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc,
    prod_congr rfl fun i m => by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase m), add_zero], Pi.add_apply, Pi.single_eq_same]
  exact ((C.covers_cell j (b j) u le ((div_le_self (pos j).le (mod_cast n)).trans (wide j))).mono v).mul_right
    (.prod fun i _ => C.over_cell i ((pos i).trans_le (wide i)) (b i))

def cellProductBounded : Class C.Φ where
  Mem A := ∃ Z l, C.Widens Z l ∧ ∃ c ≥ (0 : ℝ), ∀ M : Sys C.Φ, M.Over C.k ⊤ → ∀ Λ (p : 0 ≤ Λ), excess M C.rich p A ≤ c * (excess M C.rich p).sys Z
  top := ⟨_, _, .one, 0, le_rfl, fun _ _ _ _ => by rw [Cost.const _ C.k.top, zero_mul]⟩
  inf := fun ⟨Z, _, z, c, c0, h⟩ ⟨_, _, z', d, d0, k⟩ => ⟨_, _, z.mul z', c + d, by positivity, fun M m Λ p => by
    grw [Cost.inf_le, h M m, k M m, excess_le_mul C.rich z.1 z'.1 m, excess_le_mul C.rich z'.1 z.1 m, add_mul, mul_comm Z]⟩
  map := fun ⟨_, _, z, c, c0, h⟩ => ⟨_, _, z, c, c0, fun M m Λ p => (Cost.map_le ..).trans (h M m Λ p)⟩
  comap := fun ⟨_, _, z, c, c0, h⟩ => ⟨_, _, z, c, c0, fun M m Λ p => (Cost.comap_le ..).trans (h M m Λ p)⟩

theorem varietyClass_of_const {κ : Type} [Finite κ] {A : C.Φ.Sub κ} (h : C.k A) : C.cellProductBounded A := ⟨_, _, .one, 0, le_rfl, fun _ _ _ _ => by rw [Cost.const _ h, zero_mul]⟩

theorem varietyClass_perm_gen (π g) : C.cellProductBounded (perm π (C.gen g)) := by
  obtain ⟨j, ⟨l, p⟩, ε⟩ := g
  rw [gen_eq]
  obtain e | e := le_or_gt ε 0
  · refine C.varietyClass_of_const (C.k.perm_mem π ⟨⊤, trivial, Rep.unique (.const _) ((C.rep_kernel_coord _ p ε).congr fun _ => .of_forall fun _ => ?_)⟩)
    exact eq_of_le_of_rk_le le_top (by rw [← kern_max, rk_kern _ _ _ (le_max_right ..)]; simp [e])
  obtain e1 | e1 := le_total 1 ε
  · exact C.varietyClass_of_const (C.k.perm_mem π (rk_eq_zero.1 ((C.rk_kernel (coord j) p e.le).trans (by simpa)) ▸ C.k.bot))
  refine ⟨_, _, C.widens_cell j (mul_pos e p) (mul_le_of_le_one_left p.le e1), ε, e.le, fun M _ Λ _ => ?_⟩
  rw [Cost.perm_eq, cell, Cost.sys_sys, mul_div_cancel_right₀ _ p.ne', C.excess_kernel _ p e.le e1, top_inf_eq, mul_div_cancel₀ _ e.ne']

theorem exists_widens (x : X.Over C.k ⊤) (e : 0 < ε) : ∃ Y l, C.Widens Y l ∧ Sys.Covers C.k ε Y X := by
  obtain ⟨A, ⟨Z, l, z, c, c0, h⟩, d⟩ := Metric.mem_closure_iff.1 (SubField.adjoin_le_class (k := C.k) (A := C.gen) C.cellProductBounded.closed_closure
    (fun _ _ _ h => subset_closure (C.varietyClass_of_const h)) (fun p g => subset_closure (C.varietyClass_perm_gen p g)) (X := X.source ⊓ X.kernel) (by simp [C.adjoin])) _ (mul_pos (half_pos e) x.pos)
  obtain ⟨J, j, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (c / X.rank)).eventually_le_const (half_pos e))).exists
  refine ⟨1 * Z ^ J, J • l, by simpa using Widens.prod (s := range J) fun _ => z,
    (covers_pow (ε := ε / 2) C.rich .one x z.1 (div_nonneg c0 x.pos.le) j fun M m Λ p => ?_).mono (by linarith)⟩
  have := x.pos
  grw [← Cost.sys_nonneg _ 1, Cost.sys, excess_le_add _ _ _ A, h M m, d]
  exact le_of_eq (by field)

def hullAt (X : Sys C.Φ) (a : ι → ℝ) (Λ : ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) fun N => (C.pad a a N * X).hull C.k (Λ * ∏ i, N / a i) / ∏ i, N / a i

omit [DecidableEq ι] [Nonempty ι] in
theorem eventually_pos (p : ∀ i, 0 < a i) : ∀ᶠ N : ℕ in hyperfilter ℕ, 0 < N ∧ 0 < ∏ i, N / a i :=
  ((eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop).mono fun _ n => ⟨n, prod_pos fun i _ => div_pos (mod_cast n) (p i)⟩

theorem tendsto_hullAt (x : X.Over C.k ⊤) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun N : ℕ => (C.pad a a N * X).hull C.k (Λ * ∏ i, N / a i) / ∏ i, N / a i) (hyperfilter ℕ) (𝓝 (C.hullAt X a Λ)) :=
  tendsto_nhds_limUnder <| .imp (fun _ => And.right) <| (isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) <|
    (eventually_pos p).mono fun _ ⟨n, k⟩ => ⟨div_nonneg (Sys.hull_nonneg (by positivity)) k.le,
      (div_le_iff₀ k).2 (Sys.hull_le ((C.over_pad p p n).mul x).source (by positivity))⟩

@[reducible] def variety : Variety C.Φ ι where
  const := C.k
  field := ⊤
  le := le_top
  packings := C.packings
  swaps := C.swaps
  height := C.height
  hull := C.hullAt
  hull_one p l := tendsto_nhds_unique_of_eventuallyEq (C.tendsto_hullAt .one p l) tendsto_const_nhds <| (eventually_pos p).mono fun N ⟨n, k⟩ => by
    simp only [mul_one, C.hull_pad p n (mul_nonneg l k.le), ← min_mul_of_nonneg _ _ k.le, mul_div_cancel_right₀ _ k.ne']
  exists_pad {a ε} s p e := by
    obtain ⟨N, box, ⟨-, k⟩, h⟩ := (((C.isBox_cell p e).filter_mono Nat.hyperfilter_le_atTop).and ((eventually_pos p).and (s.eventually_all.2 fun q _ =>
      eventually_all.2 fun x => eventually_all.2 fun l => (C.tendsto_hullAt (X := q.1) (Λ := q.2) x p l).eventually (Metric.closedBall_mem_nhds _ e)))).exists
    exact ⟨_, _, box, k, h⟩
  absorbs {X a Λ ε} x p l e := by
    obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (half_pos e) (2 * Λ)
    obtain ⟨Y, w, y, cover⟩ := C.exists_widens x pos
    obtain ⟨t, t0, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_finsetProd univ fun i _ =>
      (tendsto_id.const_div_atTop (a i + w i + 1)).add_const 1).eventually_le_const (u := 1 + ε / 2) (by simpa))).exists
    obtain ⟨M, m, box⟩ := ((eventually_gt_atTop 0).and (C.isBox_cell (fun _ => t0) e)).exists
    have v := Widens.prod (s := univ) fun i => C.widens_cell i (ψ := t / M) (by positivity) (div_le_self t0.le (mod_cast m))
    refine ⟨_, _, fun _ => t0, box, le_of_tendsto (C.tendsto_hullAt (x.mul v.1) p (by positivity)) ?_⟩
    filter_upwards [eventually_pos p, Nat.hyperfilter_le_atTop ((y.mul v).3 p le_rfl η pos)] with N ⟨n, k⟩ h
    have l' : 0 ≤ (Λ * ∏ _ : ι, t) * ∏ i, N / a i := by positivity
    have u := Sys.Covers.trans h ((cover.mul_right v.1).mul_right (C.over_pad p p n)) 1 .one _ l'
    have size : ∏ i, (a + (w + ∑ j, Pi.single j (t + 1)) : ι → ℝ) i = (∏ i, ((a i + w i + 1) / id t + 1)) * ∏ _ : ι, t := by
      rw [← prod_mul_distrib]; congr! 1; simp; field
    rw [mul_one, mul_one, mul_comm] at u
    grw [div_le_iff₀ k, u, C.hull_pad_le p (le_add_of_nonneg_right (y.mul v).2) n l', size, big]
    linarith [mul_le_mul_of_nonneg_right small.le (show 0 ≤ (∏ _ : ι, t) * ∏ i, N / a i by positivity)]

end Grand.FarCycle.Base
