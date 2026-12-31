import Gln.GaussianModel.Arakelov.InfinitePlaces.ValuesToCoordinates
import Gln.GaussianModel.Arakelov.InfinitePlaces.PowerLatticeDescent
import Gln.GaussianModel.Arakelov.Eigenspaces.MonomialShifts
import Gln.GaussianModel.Arakelov.Currents.CycleModels.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Finset MulOpposite GaussianFoundations.Laurent Setting Ground
open QuaternionForms (VField v 𝒪)
open Arakelov.Current (toComplex Grid)
open Fintype (card)
variable [Ground] [Plain] {E T κ σ : Type} [VField E] [Algebra Qbar ℂ] [dvd : Current.Divisible τ] {S : Blocks} [Nonempty S.ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
  {𝔓 : Current.Infinite τ germs E} {Q : Grid T S.locus τ} [Q.Fits] {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {a b : ℚ} {c s ε : ℝ} {n m r : ℕ} {D : MetrisedLineBundle S.Var S.ι} {μ : ℚ≥0}

theorem dense_numbers : DenseRange (algebraMap Qbar ℂ) := by
  obtain ⟨I, sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  refine fun z => ((Complex.subfield_eq_of_closed (algebraMap Qbar ℂ).fieldRange.isClosed_topologicalClosure).resolve_left fun e => ?_).ge (Subfield.mem_top z)
  obtain ⟨x, h⟩ := e.le (Subfield.le_topologicalClosure _ ⟨I, rfl⟩)
  nlinarith [show x ^ 2 = -1 from Complex.ofRealHom.injective (by rw [map_pow, h, ← map_pow, sq]; simp)]

theorem Chart.exists_near (C : Chart σ X) {f} (h : f ∈ S.locus.deg fun _ => n) (pos : 0 < ε) :
    ∃ g ∈ X.deg (deg X n), IsUnit (C.hom g) ∧ ∀ v, ‖S.locus.ev v (toComplex X g) - S.locus.ev v f‖ ≤ ε := by
  obtain ⟨p, m, rfl⟩ := h
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt pos (#p.support + 1)
  choose c near using fun x => dense_numbers.exists_dist_lt (p.coeff x) q
  let g := ∑ x ∈ p.support, c x • e.reduce (.monomial x 1)
  obtain ⟨t, l, ne⟩ := dense_numbers.exists_mem_open (Metric.isOpen_ball.sdiff (Set.finite_range fun x => algebraMap Qbar ℂ ((C.hom g).constantCoeff x)).isClosed)
    ((infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds 0 q)).sdiff (Set.finite_range _)).nonempty
  have one (x v) : ‖S.locus.ev v (toComplex X (e.reduce (.monomial x 1)))‖ ≤ 1 := by
    simpa [Current.toComplex_reduce, ev_complexify, MvPolynomial.aeval_monomial] using prod_le_one₀ (s := univ) (by simp) fun s _ => pow_le_one₀ (n := x s) (norm_nonneg _) (S.locus.norm_le_one v s)
  refine ⟨g - t • Jets.mon e 0 fun _ => n, sub_mem (Submodule.sum_smul_mem _ _ fun x i => (e.deg_eq _).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (Current.monomial_mem m i), rfl⟩)
    (Submodule.smul_mem _ _ (Transfer.mon_mem ..)), MvPowerSeries.isUnit_iff_constantCoeff.2 (Pi.isUnit_iff.2 fun x => Ne.isUnit fun z => ne ⟨x, congrArg _ (by simpa [C.one, sub_eq_zero] using z)⟩), fun v => ?_⟩
  obtain ⟨x, mon⟩ : ∃ x, Jets.mon e 0 (fun _ => n) = e.reduce (.monomial x 1) := ⟨∑ k, .single ⟨k, 0⟩ n, by simp [Jets.mon, MvPolynomial.monomial_sum_one, ← MvPolynomial.X_pow_eq_monomial]; rfl⟩
  simp only [AlgHom.toLinearMap_apply, Current.reduce_eq X p, g, map_sub, map_sum, Current.toComplex_smul, map_smul, sub_right_comm _ (algebraMap Qbar ℂ t • _), ← sum_sub_distrib, ← sub_smul, mon]
  grw [norm_sub_le, norm_sum_le_of_le _ fun x _ => (congrArg norm (smul_eq_mul ..)).trans_le <| norm_mul_le_of_le ((dist_eq_norm' ..).ge.trans (near x).le) (one x v), norm_smul, one, mem_ball_zero_iff.1 l, ← small]; simp [add_mul]

theorem Chart.exists_base (C : Chart σ X) (h : S.locus.Positive D) (eq : D.1 = fun _ => a) (p : 0 < a) (pos : 0 < ε) : ∃ (m n : ℕ) (g : Fin (card S.Var + 1) → X.A), (0 < m ∧ n = m * a) ∧
    (∀ k, g k ∈ X.deg (deg X n) ∧ IsUnit (C.hom (g k))) ∧ S.locus.IsBase (m • D) (m * ε) (toComplex X <| g ·) := by
  obtain ⟨m, n, t, q, hn, base⟩ : ∃ (m n : ℕ) (t : Fin (card S.Var + 1) → _), 0 < m ∧ n = m * a ∧ S.locus.IsBase (m • D) (m * (ε / 3)) t := by
    obtain ⟨m, q, t, base⟩ := h.exists_fin (by simp [eq, funext_iff, p.ne']) (card S.Var).le_succ (show 0 < ε / 3 by positivity)
    lift a to ℚ≥0 using p.le
    exact ⟨a.den * m, m * a.num, _, by positivity, by norm_cast; rw [Nat.cast_mul, ← a.den_mul_eq_num, Nat.cast_mul]; ring, by simpa only [mul_smul, Nat.cast_mul, mul_assoc] using base.pow a.den⟩
  have l : 0 < m * (ε / 3) := by positivity
  have three : m * ε = 3 * (m * (ε / 3)) := by ring
  generalize m * (ε / 3) = x at l base three
  obtain ⟨B, low⟩ : ∃ B, ∀ v : S.locus.sphere, B ≤ (m • D).2 v := (isCompact_range (S.locus.cone.nsmul_mem h m : S.locus.Positive _).continuous).bddBelow.imp fun _ => Set.forall_mem_range.1
  choose g mem unit near using fun k => C.exists_near (n := n) (f := (Real.exp (-x) : ℂ) • t k) (Submodule.smul_mem _ _ (by convert (base.sec k).mem; simp [eq, hn]))
    (mul_pos (Real.exp_pos B) (lt_min (show 0 < 1 - Real.exp (-x) by simpa) (show 0 < Real.exp (-x) * Real.exp (-x) - Real.exp (-(3 * x)) by simp [← Real.exp_add]; linarith)))
  replace near (k v) := abs_le.1 ((abs_norm_sub_norm_le ..).trans ((near k v).trans (mul_le_mul_of_nonneg_right (Real.exp_monotone (low v)) (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (near k v)) (Real.exp_pos B)))))
  simp only [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_min_of_nonneg _ _ (Real.exp_nonneg _), le_min_iff, neg_le (a := _ ⊓ _)] at near
  refine ⟨m, n, g, ⟨q, hn⟩, fun k => ⟨mem k, unit k⟩, fun k => ⟨by convert Current.toComplex_mem (mem k); simp [eq, hn], fun v => ?_⟩, fun v => (base.large v).imp fun k h => ?_⟩
  · nlinarith [(near k v).2.1, (base.sec k).le v, Real.exp_pos (-x)]
  rw [three]; rw [sub_eq_add_neg, Real.exp_add] at h ⊢; nlinarith [(near k v).1.2, Real.exp_pos (-x)]

def root {A : Type} [Monoid A] (f : A) (μ : ℚ≥0) (i : τ) := f ^ ⌈τ.N i * (μ : ℚ)⌉₊

theorem eventually_ceil (μ : ℚ≥0) : ∀ᶠ i in τ.𝒰, (⌈τ.N i * (μ : ℚ)⌉₊ : ℚ) = τ.N i * μ := (dvd.out _ μ.den_pos).mono fun _ ⟨k, e⟩ => by
  rw [e, show ((μ.den * k : ℕ) * μ : ℚ) = (μ.num * k : ℕ) by norm_cast; rw [Nat.cast_mul, Nat.cast_mul, ← μ.den_mul_eq_num]; ring, Nat.ceil_natCast]

theorem small_root {f} (h : S.locus.Sec D f) (μ : ℚ≥0) : S.locus.Small ((μ : ℚ) • D) (root f μ) := fun ε p => (eventually_ceil μ).mono fun i e => by
  have := h.pow ⌈τ.N i * (μ : ℚ)⌉₊
  rw [← Nat.cast_smul_eq_nsmul ℚ, e, mul_smul, Nat.cast_smul_eq_nsmul] at this
  exact ⟨by simpa using! this.1, fun v => (this.2 v).trans (by simp [-nsmul_eq_mul]; positivity)⟩

theorem eventually_divide {y : Fin r → _} (h : S.locus.IsBase (m • D) (m * ε) y) (p : 0 < ε) (m0 : 0 < m) (μ0 : 0 < μ) (pos : S.locus.Positive ((μ * m : ℚ) • D)) (ample : ∀ k, 0 < D.1 k) {B}
    (big : S.locus.Positive (B - r • (μ * m : ℚ) • D)) : ∀ᶠ i in τ.𝒰, ∀ c f, S.locus.Sec (τ.N i • (B + (μ * m : ℚ) • D + .const c)) f →
      ∃ g : Fin r → _, (∀ k, S.locus.Sec (τ.N i • (B + .const ((r + 2) * (μ * m * ε) + c))) (g k)) ∧ ∑ k, root (y k) μ i * g k = f := by
  have num {K : Type} [Field K] [CharZero K] : (μ.den * μ : K) = μ.num := by rw [NNRat.cast_def, mul_div_cancel₀ _ (by simp)]
  have k : S.locus.IsBase (μ.den • (μ * m : ℚ) • D) (μ.den * (μ * m * ε)) (y · ^ μ.num) := by simpa only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← mul_assoc, num] using h.pow μ.num
  filter_upwards [k.exact (D := B + (μ * m : ℚ) • D - card (Fin r) • (μ * m : ℚ) • D) dvd.out μ.den_pos (by positivity) pos (fun k => by have := ample k; dsimp; positivity)
    (by convert big using 1; simp only [Fintype.card_fin]; abel), eventually_ceil μ, dvd.out _ μ.den_pos] with i h e d c f s
  simpa only [root, ← pow_mul, add_sub_cancel_right, Fintype.card_fin, show μ.num * (τ.N i / μ.den) = ⌈τ.N i * (μ : ℚ)⌉₊ by qify [d]; rw [e, ← num]; field_simp] using h.divide s

theorem positive_unit (h : 0 ≤ a) : S.locus.Positive (a • .unit) := Locus.Positive.unit.smul h

theorem act_sections {f} (h : S.locus.Small (b • .unit + .const s) f) : ∀ w ∈ sections 𝔓 Q a c, 𝔓.act Q.sample (f : τ → _) * w ∈ sections 𝔓 Q (a + b) (c - s) := fun w m =>
  ⟨by simpa [Pi.add_def] using (𝔓.stable_mark (Q := Q) (J := ⊤)).mem (h.mem (add_mem (Current.Infinite.ray_eq (σ := S.Var) (ι := S.ι) b ▸ Locus.degree_mem _) Locus.const_mem)) (fun _ => a, 0) w m.1, fun x _ =>
    le_v_times (𝔓.le_v_diag (c := -s) (fun i _ _ k => congrArg (S.locus.ev · (f i)) (Q.sample.depends x i k)) fun ε p => (h ε p).mono fun _ h _ => (h.le _).trans (by simp; linarith)) (m.2 x trivial)⟩

theorem coef_sections (t : R) : ∀ w ∈ sections 𝔓 Q a c, 𝔓.coef (op (germs.const t)) • w ∈ sections 𝔓 Q a c := fun _ m =>
  ⟨𝔓.coef_mem_mark _ m.1, fun x _ => le_v_times (s := 0) (𝔓.const t) (m.2 x trivial)⟩

theorem sections_anti (l : s ≤ c) : sections 𝔓 Q a c ≤ sections 𝔓 Q a s := fun _ m => ⟨m.1, fun x t => (EReal.coe_le_coe l).trans (m.2 x t)⟩

theorem sections_step {y : Fin r → _} (h : S.locus.IsBase (m • .unit) (m * ε) y) (p : 0 < ε) (m0 : 0 < m) (μ0 : 0 < μ) (big : r * (μ * m) ≤ a) :
    sections 𝔓 Q (a + μ * m) ((r + 3) * (μ * m * ε) + c) ≤ ⨆ k, (sections 𝔓 Q a c).map (.mulLeft _ (𝔓.act Q.sample (root (y k) μ))) := by
  refine sections_le 𝔓 Q (add_nonneg (big.trans' (by positivity)) (by positivity)) fun f x small _ l => ?_
  simp only [add_smul] at small
  have div := eventually_divide h p m0 μ0 (positive_unit (by positivity)) (fun _ => one_pos) (B := a • .unit) ((positive_unit (sub_nonneg.2 big)).cast (by module))
  replace div := (div.and (small (μ * m * ε) (by positivity))).mono fun i h => Classical.axiom_of_choice fun u : Q.Idx i => h.1 (μ * m * ε) (f i u) (h.2 u)
  obtain ⟨g, spec⟩ := Filter.skolem.1 div
  have le (k) : ∀ᶠ i in τ.𝒰, ∀ u v, ‖S.locus.ev v (g i u k)‖ ≤ Real.exp ((r + 3) * (μ * m * ε) * τ.N i) := spec.mono fun _ h u v => (((h u).1 k).le v).trans (by simp; linarith)
  have fine (k) : Current.Fine ⊤ (fun _ => a) (g · · k) := ⟨⌈(r + 3) * (μ * m * ε)⌉₊, (spec.and (le k)).mono fun _ h u =>
    ⟨trivial, by simpa [Pi.smul_def, mul_comm] using ((h.1 u).1 k).mem, fun v => by grw [h.2, ← Nat.le_ceil]⟩⟩
  have tame (k) := (small_root (h.sec k) μ).mem (by simp [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, -nsmul_eq_mul]) |>.1
  convert Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem (f := .mulLeft _ (𝔓.act Q.sample (root (y k) μ))) (p := sections 𝔓 Q a c) ⟨𝔓.vector_mem (fine k) x, fun z _ =>
    le_v_times (𝔓.le_v _ (c := -((r + 3) * (μ * m * ε))) fun _ m => atMost_of_le (((le k).and m).mono fun _ ⟨h, _, _, e⟩ => by rw [← e, neg_neg]; exact h ..)) l⟩ using 1
  have act (k) := 𝔓.act_blend (Q := Q) (P := .full τ Q.Λ) (fine k) (tame k) fun _ => op x
  simp only [funext (𝔓.blend_full _ _), unop_op] at act
  ext z; simp only [LinearMap.mulLeft_apply, act, Finset.sum_apply, ← sum_mul]; simp only [Current.Infinite.vector]
  rw [← 𝔓.legs.op_sum, ← map_sum]
  · exact congrArg (𝔓.legs.op · * x) ((Arakelov.Legs.ofMatrix_eq _).2 (spec.mono fun _ h => Matrix.ext fun _ u => by simp [Matrix.sum_apply, Grid.table, ← (h u).2, mul_comm]))
  refine fun k _ => Arakelov.Legs.ofMatrix_mem _ fun _ i => atMost_moderate (c := 1 + (r + 3) * (μ * m * ε)) (atMost_of_le ?_)
  filter_upwards [i, le k, small_root (h.sec k) μ 1 one_pos] with i ⟨_, _, e⟩ l s
  grw [← e, Grid.table, Matrix.of_apply, map_mul, norm_mul, l, s.le, ← Real.exp_add]; simp; linarith

theorem exists_shifts (κ : Type) [Fintype κ] [DecidableEq κ] (s : GaussianFoundations.Site ↪ GaussianFoundations.Site) : ∃ t : Multiplicative (κ → ℚ≥0) →* Rˣ, (∀ μ, Lies (.range s) (t μ).1) ∧
    ∀ Q : ℕ, 0 < Q → Towers (.range s) fun a => (t (.ofAdd (Pi.single a (Q : ℚ≥0)⁻¹))).1 := by
  obtain ⟨l⟩ : Nonempty (κ ↪ GaussianFoundations.Site) := inferInstance
  let φ : R →+* Ops := (toOps : F →+* Ops).comp const
  have inj : Function.Injective φ := toOps.injective.comp const.injective
  have ex {x} (h : (toMap x).Mor 0 fun _ => 0) : ∃ t, φ t = x := LegsAndSites.exists_of_neutral (GaussianFoundations.Lin.Map.mor_zero_iff.1 h)
  have lies {t} (h : Lies (.range (l.trans s)) (φ t)) : Lies (.range s) t := (const.lies_iff.1 (toOps.lies_iff.1 h)).mono (Set.range_comp_subset_range l s)
  choose u val using fun m => ex (Eigen.mor_shift (l.trans s) m)
  have mul (m n) : u (m + n) = u m * u n := inj (by
    rw [map_mul, val, val, val, ← admissibleSiteAction.op_mul] <;> first | exact Arakelov.Legs.ofMatrix_mem _ ((Eigen.size_rotation _).imp (·.adm)) | simp [Eigen.shift])
  have one : u 0 = 1 := inj (by simp [val, Eigen.shift])
  have same {m n} (h : ∀ a, ∀ᶠ i in τ.𝒰, m i a % τ.N i = n i a % τ.N i) : u m = u n := inj <| (val m).trans <| .trans (congrArg _ ((Arakelov.Legs.ofMatrix_eq _).2 ((eventually_all.2 h).mono fun i h =>
    Matrix.ext fun _ _ => if_congr (iff_of_eq (congrArg (· = _) (funext fun a => congrArg (_ + ·) (Fin.ext (by exact h a))))) rfl rfl))) (val n).symm
  have unit (m) : IsUnit (u m) := .of_mul_eq_one (u fun i a => (τ.N i - 1) * m i a) ((mul ..).symm.trans (one ▸ same fun _ => .of_forall fun i => by
    simp [← one_add_mul, Nat.add_sub_cancel' (m := 1) (τ.N_pos i)]))
  have floor (μ : ℚ≥0) : ∀ᶠ i in τ.𝒰, (⌊Eigen.stride i * μ⌋₊ : ℚ≥0) = Eigen.stride i * μ := (Eigen.exists_stride.choose_spec _ μ.den_pos).mono fun i ⟨⟨k, (e : Eigen.stride i = _)⟩, _⟩ => by
    rw [e, Nat.cast_mul, mul_right_comm, μ.den_mul_eq_num, ← Nat.cast_mul, Nat.floor_natCast]
  refine ⟨IsUnit.liftRight ⟨⟨fun μ => u fun i a => ⌊Eigen.stride i * μ.toAdd a⌋₊, one ▸ same (by simp)⟩, fun μ ν => (same fun a => ?_).trans (mul ..)⟩ fun _ => unit _, fun _ => lies ((val _).substr (Eigen.lies_shift ..)), fun Q p => ?_⟩
  · filter_upwards [floor (μ.toAdd a), floor (ν.toAdd a), floor ((μ * ν).toAdd a)] with i x y z
    exact congrArg (· % _) (Nat.cast_injective (z.trans (by simp [x, y, mul_add])))
  convert_to Towers _ fun a => u fun i => Pi.single a (Eigen.stride i / Q)
  · exact funext fun a => same fun b => by by_cases e : b = a <;> simp [e, ← div_eq_mul_inv, Nat.floor_div_eq_div]
  refine ⟨fun _ => lies ((val _).substr (Eigen.lies_shift ..)), fun H => ?_⟩
  obtain ⟨p, all, plain, step⟩ := Eigen.exists_tower (l.trans s) p H
  choose c eq using (ex <| plain · |>.2)
  obtain rfl := funext eq
  exact ⟨c, (CompleteOrthogonalIdempotents.map_injective_iff φ inj).1 all, (lies <| plain · |>.1), fun a => ⟨fun k => inj (by simp only [map_mul, val, step]),
    by simpa only [← map_sum, GaussianCohomology.Neumann.norm_map] using (step a).2⟩⟩

end Arakelov.Arch
