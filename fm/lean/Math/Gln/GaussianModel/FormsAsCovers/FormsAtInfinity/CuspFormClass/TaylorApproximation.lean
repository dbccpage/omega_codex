import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.LargeScaleNorms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PolynomialSizes

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Metric FormsAsCovers.Infinity.Norm Setup Near.Arch
open Grand.Limit hiding Tame
open Capelli (Mat)
open scoped ContDiff

variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Space P} {n m : ℕ} {F : Setup Y} {k : E → ℝ} {v : E}

structure Null (k : E → ℝ) (v : E) : Prop where
  smooth : ContDiff ℝ 2 k
  zero : k v = 0
  one : fderiv ℝ k v = 0
  two : fderiv ℝ (fderiv ℝ k) v = 0

theorem exists_taylor (s : ContDiff ℝ 2 k) (v : E) : ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ q v = k v ∧ fderiv ℝ q v = fderiv ℝ k v ∧
    fderiv ℝ (fderiv ℝ q) v = fderiv ℝ (fderiv ℝ k) v ∧ Null (k - q) v := by
  have sym := (s.contDiffAt (x := v)).isSymmSndFDerivAt (by simp)
  have dk := (s.fderiv_right (m := 1) le_rfl).differentiable (by simp) v
  set B := fderiv ℝ (fderiv ℝ k) v
  let q (w : E) := k v + fderiv ℝ k v (w - v) + 2⁻¹ * B (w - v) (w - v)
  have sq : ContDiff ℝ ∞ q := by fun_prop
  have i (w) := (hasFDerivAt_id (𝕜 := ℝ) w).sub_const v
  have d (w) : HasFDerivAt q (fderiv ℝ k v + B (w - v)) w :=
    ((((fderiv ℝ k v).hasFDerivAt.comp w (i w)).const_add (k v)).add (((B.hasFDerivAt.comp w (i w)).clm_apply (i w)).const_mul 2⁻¹)).congr_fderiv <| by
      ext u
      have : B u (w - v) = B (w - v) u := sym _ _
      simp [-map_sub, this]; ring
  have e : fderiv ℝ q = fun w => fderiv ℝ k v + B (w - v) := funext fun w => (d w).fderiv
  have d₂ : HasFDerivAt (fderiv ℝ q) B v := e ▸ (B.hasFDerivAt.comp v (i v)).const_add _
  have sub : fderiv ℝ (k - q) = fderiv ℝ k - fderiv ℝ q := funext fun w => fderiv_sub (s.differentiable (by simp) w) (d w).differentiableAt
  exact ⟨q, sq, by simp [q], by simp [e], d₂.fderiv, s.sub (sq.of_le (by norm_cast)), by simp [q], by simp [sub, e],
    by rw [sub, (dk.hasFDerivAt.sub d₂).fderiv]; exact sub_self B⟩

namespace Null

variable (h : Null k v)
include h

theorem neg : Null (-k) v := by
  have : fderiv ℝ (-k) = -fderiv ℝ k := funext fun _ => fderiv_neg
  exact ⟨h.smooth.neg, by simp [h.zero], by simp [this, h.one], by rw [this, fderiv_neg, h.two]; exact neg_zero (G := E →L[ℝ] E →L[ℝ] ℝ)⟩

theorem sq : Null (k * k) v := by
  have d := h.smooth.differentiable (by simp)
  have e : fderiv ℝ (k * k) = fun w => k w • fderiv ℝ k w + k w • fderiv ℝ k w := funext fun w => fderiv_mul (d w) (d w)
  have t := (d v).hasFDerivAt.fun_smul ((h.smooth.fderiv_right (m := 1) le_rfl).differentiable (by simp) v).hasFDerivAt
  exact ⟨h.smooth.mul h.smooth, by simp [h.zero], by simp [e, h.one], by rw [e, (t.fun_add t).fderiv]; ext; simp [h.zero, h.one]⟩

theorem pinched {c} (p : 0 < c) : ∃ r > 0, r ≤ 1 ∧ Exact.IsBetweenParabolas (closedBall v r) k c := by
  have d := h.smooth.fderiv_right (m := 1) le_rfl
  obtain ⟨r, pr, small⟩ := nhds_basis_closedBall.eventually_iff.1 (((h.smooth.continuous.abs.tendsto v).eventually_le_const (u := c) (by simpa [h.zero])).and
    (((d.continuous.norm.tendsto v).eventually_le_const (u := c) (by simpa [h.one])).and
      (((d.continuous_fderiv one_ne_zero).norm.tendsto v).eventually_le_const (u := c) (by rw [h.two]; exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).trans_lt p))))
  replace small (u) (m : u ∈ closedBall v (min r 1)) := small (closedBall_subset_closedBall (min_le_left ..) m)
  refine ⟨min r 1, by positivity, min_le_right .., fun u m => ⟨(small u m).1, _, (small u m).2.1, fun w i => ?_⟩⟩
  have l (a) (i : a ∈ closedBall v (min r 1)) : ‖fderiv ℝ k a - fderiv ℝ k u‖ ≤ c * ‖a - u‖ :=
    (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le (fun u _ => d.differentiable (by simp) u) (fun u m => (small u m).2.2) m i
  simpa only [_root_.sq, mul_assoc] using! ((convex_closedBall v (min r 1)).inter (convex_closedBall u ‖w - u‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => h.smooth.differentiable (by simp) u) (fun a m => (l a m.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 m.2) p.le))
    ⟨m, mem_closedBall_self (norm_nonneg _)⟩ ⟨i, mem_closedBall_iff_norm.2 le_rfl⟩

theorem semi [FiniteDimensional ℝ E] [Divisors P] (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) {f : P → E} {l}
    (co : ∀ g : E → ℝ, ContDiff ℝ 2 g → F.Coord fun p => g (f p)) (t : Tendsto f l (𝓝 v)) : F.Semi l (F.z * fun p => k (f p)) := by
  obtain ⟨ι, _, e, s, K, pK, touch⟩ := Exact.exists_parabolas E v 1
  choose R _ dom using fun i => (co _ (s i)).one
  have d (i) : Dominates (fun p => R i * F.H p) fun p => F.z p * e i (f p) := ⟨(hY _).1 (dom i).1, (hY _).1 (dom i).2⟩
  have size {u} (c : u ∈ Y.Convex) : ∀ᶠ M in atTop, SizeLE u M := let ⟨M, s⟩ := ((hY _).1 c).exists_size; (eventually_ge_atTop M).mono fun _ => s.mono
  obtain ⟨M, big⟩ := (eventually_all.2 fun i => (size (dom i).convex).and (size (dom i).1)).exists
  refine semi_of_mul (K * ∑ i, R i) fun c pc => ?_
  obtain ⟨r, pr, one, pinch⟩ := h.pinched pc
  refine ⟨f ⁻¹' closedBall v r, t (closedBall_mem_nhds v pr), ?_⟩
  obtain e | _ := isEmpty_or_nonempty (f ⁻¹' closedBall v r)
  · exact ⟨0, zero_mem _, fun p m => e.elim ⟨p, m⟩⟩
  choose a le eq below using fun p : f ⁻¹' closedBall v r => touch pc (closedBall_subset_closedBall one) pinch (f p) p.2
  obtain ⟨w, cw, -, lub⟩ := (Polar.Family.sum .univ fun i => Polar.Family.of_dominates (d i) ((big i).1.mono (le_add_of_nonneg_right (big i).1.nonneg))
    (show SizeLE (fun p => F.z p * e i (f p)) (M + M) by simpa using (big i).2.sub (big i).1) (le · i)).exists_sup
  refine ⟨w, (hY _).2 cw, fun p m => ((lub p).unique (IsGreatest.isLUB ⟨⟨⟨p, m⟩, ?_⟩, Set.forall_mem_range.2 fun q => ?_⟩)).symm⟩
  all_goals simp only [Finset.sum_add_distrib, mul_left_comm _ (F.z p), ← Finset.mul_sum, ← Finset.sum_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  · rw [eq ⟨p, m⟩]; ring
  · exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (below q _ m) (F.nonneg p))

end Null

def ofMat (q : Mat n → ℝ) (s : ContDiff ℝ ∞ q) : Fn n := ⟨fun x => q x.1, s.comp contDiff_fst, fun _ _ _ _ => rfl⟩

variable {A : Norm.Atlas n F.toFibre} {x : Point n} {U : Ultrafilter P} {c R K a : ℝ}

theorem jetLE_ofMat {q : Mat n → ℝ} (s : ContDiff ℝ ∞ q) (t₁ : ‖fderiv ℝ q x.1‖ ≤ c) (t₂ : ‖fderiv ℝ (fderiv ℝ q) x.1‖ ≤ c) (b : Bounds R x) {i w}
    (f : Frame (A.short x) x i K) (sw : Size (A.short x) (2 * m) w a) :
    A.JetLE x m (0, (times x (ofMat q s) w).2) (c * ‖x.2.2‖ * a * (2 * R ^ 3 * (1 + Fintype.card (Idx n) * K) ^ 2)) := by
  have two := b.two; have hc := (norm_nonneg _).trans t₁; have := f.nonneg; have := sw.nonneg
  have k (i v) : ‖iteratedFDeriv ℝ i (cx (ofMat q s)) x v‖ ≤ ‖iteratedFDeriv ℝ i q x.1‖ * ∏ j, ‖(v j).1‖ := by
    rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left s.contDiffAt (mod_cast le_top),
      show cx (ofMat q s) = (Complex.ofRealLI ∘ q) ∘ ContinuousLinearMap.fst ℝ _ _ from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ (Complex.ofRealLI.contDiff.comp s) _ (i := i) (mod_cast le_top)]
    exact ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ i (Complex.ofRealLI ∘ q) x.1) _
  generalize ofMat q s = h at k
  have k₁ (v) : ‖fderiv ℝ (cx h) x v‖ ≤ c * ‖v.1‖ := by grw [← t₁]; simpa using k 1 ![v]
  have k₂ (v w) : ‖fderiv ℝ (fderiv ℝ (cx h)) x v w‖ ≤ c * (‖v.1‖ * ‖w.1‖) := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at t₂
    grw [← t₂]; simpa [iteratedFDeriv_two_apply] using k 2 ![v, w]
  have w₁ (e v) : ‖Newton.wirtingerDeriv e (cx h) x v‖ ≤ c * ‖v.1‖ := by
    grw [Newton.wirtingerDeriv, norm_smul, norm_sub_le, norm_smul, k₁, k₁]; simp [norm_smul]; linarith
  have w₂ (e e' v w) : ‖Newton.wirtingerSecondDeriv e e' (cx h) x v w‖ ≤ c * (‖v.1‖ * ‖w.1‖) := by
    simp only [Newton.wirtingerSecondDeriv]
    grw [norm_smul, norm_add_le, norm_sub_le, norm_sub_le, norm_smul, norm_smul, norm_smul, k₂, k₂, k₂, k₂]; simp [norm_smul]; linarith
  have r := b.norm
  simp only [norm_prod_le_iff] at r
  have len (s a) : ‖(vec s a x).1‖ * unitOf x a ≤ R * ‖x.2.2‖ := by
    have o (i j : Fin n) : ‖(Pi.single i 1 : Fin n → ℂ) j‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp
    have l (t) : ‖(slide x (.inl t)).1‖ * 1 ≤ R * ‖x.2.2‖ := by
      grw [← one_le_two.trans two]; simp [slide, pi_norm_le_iff_of_nonneg (norm_nonneg x.2.2)]; intro i j; grw [o, norm_le_pi_norm, one_mul]
    have l' (t) : ‖(slide x (.inr t)).1‖ * ‖x.2.2‖ ≤ R * ‖x.2.2‖ := by
      grw [← r.2.1]; gcongr; simp [slide, pi_norm_le_iff_of_nonneg (norm_nonneg x.2.1)]; intro i j; grw [o, norm_le_pi_norm, mul_one]
    rcases s <;> rcases a with (a | a) | a | a <;> simp only [vec, unitOf, Prod.fst_neg, norm_neg, l, l', dir, norm_zero, zero_mul] <;> positivity
  have u := unitOf_nonneg (x := x)
  have l₁ (s a) : ‖der s a (cx h) x‖ * unitOf x a ≤ c * ‖x.2.2‖ * (2 * R ^ 3) := by
    have := u a
    grw [der, w₁, mul_assoc, len, mul_assoc, mul_comm R]; gcongr; nlinarith [le_self_pow₀ (one_le_two.trans two) three_ne_zero]
  have l₂ (a b) : ‖hessianMatrix (cx h) x a b‖ * unitOf x a * unitOf x b ≤ c * ‖x.2.2‖ * (2 * R ^ 3) := by
    have p (s t) := mul_le_mul_of_nonneg_left (mul_le_mul (len s a) ((len t b).trans (mul_le_mul_of_nonneg_left r.2.2 (by positivity)))
      (mul_nonneg (norm_nonneg _) (u b)) (by positivity)) hc
    have := u a; have := u b
    grw [hessianMatrix, curl_eq (smooth h), norm_sub_le, w₂, w₂]
    linarith [p false true, p true false]
  rw [show c * ‖x.2.2‖ * a * _ = c * ‖x.2.2‖ * (2 * R ^ 3) * a * (1 + Fintype.card (Idx n) * K) ^ 2 by ring]
  have pd : 0 ≤ c * ‖x.2.2‖ * (2 * R ^ 3) := by positivity
  generalize c * ‖x.2.2‖ * (2 * R ^ 3) = d at *
  have one (t) : Size (A.short x) (2 * m + 1) (by₁ (der t · (cx h) x) w) (Fintype.card (Idx n) * (d * (K * a))) := by
    rw [by₁_lower (der_mem (smooth h) (phase_invariant h) t) i]
    exact .sum fun a => ((sw.mul (f.size a)).smul _).of_le (by grw [← l₁ t a]; linarith)
  have two : Size (A.short x) (2 * m + 2) (by₂ (hessianMatrix (cx h) x) w) (Fintype.card (Idx n) * (Fintype.card (Idx n) * (d * (K ^ 2 * a)))) := by
    have r := hessianMatrix_mem_horizontal (x := x) (smooth h) (phase_invariant h)
    rw [by₂_lower r (fun b => by convert neg_mem (r b) using 1; exact funext fun _ => (neg_sub ..).symm) i]
    exact (Size.smul (.sum fun b => .sum fun a => (((sw.mul (f.size b)).mul (f.size a)).smul _).of_le (by grw [← l₂ a b]; linarith)) _).of_le
      (mul_le_of_le_one_left (by positivity) (by norm_num))
  have := two.nonneg; have := (one true).nonneg; have := mul_nonneg pd sw.nonneg
  exact ⟨Size.zero.of_le (by positivity), (one _).of_le (by linarith), (one _).of_le (by linarith), two.of_le (by linarith)⟩

variable (F m) in
noncomputable def linearApproxConst : ℝ := F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2)

theorem linearApproxConst_pos : 0 < linearApproxConst m F := by have := F.K_pos; have := rate_pos (F := F); unfold linearApproxConst; positivity

theorem exists_weight [Divisors P] (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (conv : A.Converges U x) (mem : x ∈ A.Ω) (u : ∀ᶠ p in U, 0 < F.z p)
    {h : Mat n → ℝ} (s : ContDiff ℝ 2 h) (two : Two h x.1 c) (b : Bounds R x) {i Θ w} (fr : Frame (A.short x) x i K) (form : HasForm A x (m + 1) Θ w)
    (sw : Size (A.short x) (2 * (m + 1)) w a) : ∃ f : F.coords, (Around A x fun p y => f.1 p = h y.1) ∧ ∀ g S, Sized g S →
      ‖(F.co (F.near F.z U) (g * f) - h x.1 • F.co (F.near F.z U) g) * F.cls (F.near F.z U) Θ‖ ≤
        c * ‖x.2.2‖ * a * (2 * R ^ 3 * (1 + Fintype.card (Idx n) * K) ^ 2) * (S * linearApproxConst m F) := by
  let B := Module.finBasis ℝ (Mat n)
  choose φ eφ using fun j => exists_coord mem (ofMat _ (B.coord j).toContinuousLinearMap.contDiff)
  choose C _ le using fun j => (φ j).2.bdd
  let f (p : P) : Mat n := ∑ j, (φ j).1 p • B j
  have ef : Around A x fun p y => f p = y.1 := (eventually_all.2 eφ).mono fun y e p at' =>
    (Finset.sum_congr rfl fun j _ => congrArg (· • _) (e j p at')).trans (B.sum_repr y.1)
  have co (g : Mat n → ℝ) (s : ContDiff ℝ 2 g) : F.Coord fun p => g (f p) := Polar.coord_comp hY (B := ∑ j, C j * ‖B j‖)
    (fun p => norm_sum_le_of_le _ fun j _ => by grw [norm_smul, Real.norm_eq_abs, le]) (fun L => by
      convert (show F.Coord _ from (∑ j, L (B j) • φ j).2) using 1; ext p; simp [f, mul_comm]) s
  have lim : Tendsto f (F.near F.z U) (𝓝 x.1) := fun N o =>
    Around.near (A := A) ((Eventually.and ef (continuous_fst.tendsto x o)).mono fun y e p at' => Set.mem_of_eq_of_mem (s := N) (e.1 p at') e.2) conv mem
  obtain ⟨q, sq, e₀, e₁, e₂, null⟩ := exists_taylor s x.1
  let fq : F.coords := ⟨_, co q (sq.of_le (by norm_cast))⟩
  let fk : F.coords := ⟨_, co _ null.smooth⟩
  refine ⟨fq + fk, ef.mono fun y e p at' => by simp [fq, fk, ← e p at'], fun g S size => ?_⟩
  have flat : F.co (F.near F.z U) fk = 0 :=
    Flat.cls ⟨null.semi hY co lim, (null.neg.semi hY co lim).congr (.of_forall fun _ => (mul_neg ..).symm)⟩ fk.2.one
  have zero := co_mul (f := fk) (g := g - value U g • 1) (null.zero ▸ (null.smooth.continuous.tendsto _).comp lim)
    (tendsto_centre (tendsto_value U g)) ((null.sq.neg.semi hY co lim).congr (.of_forall fun _ => by simp [fk, _root_.sq]))
  rw [sub_mul, map_sub, smul_mul_assoc, one_mul, map_smul, flat, smul_zero, sub_zero] at zero
  obtain ⟨Λ, norm, prod, -⟩ := size.exists_linear conv mem u m
  refine (congrArg _ ?_).trans_le (norm _ _ (jetLE_ofMat sq (by simpa [e₁] using two 1 one_le_two)
    (by rw [e₂, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact two 2 le_rfl) b fr sw))
  have one := prod (f := 1) (h := 1) form (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one] at one
  rw [mul_add, map_add, zero, add_zero, sub_mul, ← prod (h := ofMat q sq) form (ef.mono fun y e p at' => congrArg q (e p at')), smul_mul_assoc, ← one,
    ← Λ.map_smul, ← Λ.map_sub, ← e₀]
  exact congrArg Λ (Prod.ext (sub_self _) (by simp))

end FormsAsCovers.Infinity.True
