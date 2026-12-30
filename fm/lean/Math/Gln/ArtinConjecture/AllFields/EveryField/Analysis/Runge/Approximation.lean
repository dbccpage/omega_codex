import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.AdicTopology
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Cauchy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Kaplansky
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
local notation:10000 n "!" => Nat.factorial n
namespace ArtinAllFields.EF.An.Runge
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {G C V Z : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V]
  {Y : Set (Chars G C)} {φ d : G → C} {N : Set (G → C)}

variable (Y) in
def hull : Subring (G → C) := (Subring.closure {φ | ∃ c : C, ‖c‖ ≤ 1 ∧ ∃ χ ∈ Y, φ = c • fn χ}).topologicalClosure

theorem closed_hull : IsClosed (hull Y : Set (G → C)) := isClosed_closure
theorem mem_hull {χ} (h : χ ∈ Y) : fn χ ∈ hull Y := Subring.le_topologicalClosure _ (Subring.subset_closure ⟨1, by simp, χ, h, by simp⟩)

theorem smul_hull (o : 1 ∈ Y) {c : C} (le : ‖c‖ ≤ 1) (h : φ ∈ hull Y) : c • φ ∈ hull Y := by
  rw [← smul_one_mul]
  exact mul_mem (Subring.le_topologicalClosure _ (Subring.subset_closure ⟨c, le, 1, o, rfl⟩)) h

theorem norm_hull [IsUltrametricDist V] {Y : Submonoid (Chars G C)} (F : (G → C) →L[C] V) {M : ℝ} (h : ∀ χ ∈ Y, ‖F (fn χ)‖ ≤ M)
    (m : φ ∈ hull (Y : Set (Chars G C))) : ‖F φ‖ ≤ M := by
  refine closure_minimal (t := {φ | ‖F φ‖ ≤ M}) (fun φ m => ?_) (isClosed_le F.continuous.norm continuous_const) m
  refine AddSubgroup.closure_induction (p := fun φ _ => ‖F φ‖ ≤ M) (fun φ m => ?_) (by simpa using (norm_nonneg _).trans (h 1 Y.one_mem))
    (fun _ _ _ _ a b => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)) (by simp) (Subring.mem_closure_iff.1 m)
  obtain ⟨c, le, χ, k, rfl⟩ : ∃ c : C, ‖c‖ ≤ 1 ∧ ∃ χ ∈ Y, φ = c • fn χ := by
    refine Submonoid.closure_induction (fun _ h => h) ⟨1, by simp, 1, by simp⟩ ?_ m
    rintro _ _ - - ⟨c, a, χ, b, rfl⟩ ⟨c', a', χ', b', rfl⟩
    exact ⟨_, (norm_mul_le_of_le a a').trans_eq (mul_one 1), _, mul_mem b b', smul_mul_smul_comm ..⟩
  rw [map_smul, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) le).trans (h χ k)

theorem p_mul (k : ℕ) (φ : G → C) : (p : G → C) ^ k * φ = (p : C) ^ k • φ := rfl

theorem tail (o : 1 ∈ Y) {u : ℕ → G → C} {a : ℕ → C} (s : HasSum (fun n => a n • u n) φ) (m : ∀ n, u n ∈ hull Y) {t : C} (t0 : t ≠ 0) {k}
    (le : ∀ n, k ≤ n → ‖a n‖ ≤ ‖t‖) : ∃ b ∈ hull Y, φ - t • b = ∑ n ∈ .range k, a n • u n := by
  refine ⟨_, closed_hull.mem_of_tendsto (((hasSum_nat_add_iff' k).2 s).const_smul t⁻¹).tendsto_sum_nat (.of_forall fun _ => sum_mem fun n _ => ?_), by simp [t0]⟩
  rw [smul_smul]
  exact smul_hull o (by rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (le _ (by simp)) (norm_nonneg _)) (m _)

variable [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
local notation "ι" => algebraMap (PadicAlgCl p) C

variable (C) in
abbrev up : Chars G (PadicAlgCl p) →* Chars G C := Chars.map (algebraMap _ C) (norm_algebraMap' C)

theorem cauchy_hull (o : 1 ∈ Y) {a : ℕ → G → C} (h : ∀ x, ‖x‖ = 1 → ∃ φ ∈ hull Y, HasSum (fun n => ι x ^ n • a n) φ) (k) : a k ∈ hull Y := by
  choose! f m h using h
  have t : Tendsto (fun s => ∑ i ∈ (avg p k s).I, ι ((avg p k s).c i) • f ((avg p k s).x i)) atTop (𝓝 (a k)) := tendsto_pi_nhds.2 fun g => by
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine tendsto_avg p (C := C) (V := C) (a := fun n => a n g) (f := fun x => f x g) (fun x e => ?_) k
    simpa only [Pi.smul_apply] using Pi.hasSum.1 (h x e) g
  refine (closed_hull (Y := Y)).mem_of_tendsto t (.of_forall fun s => (hull Y).sum_mem fun i _ => ?_)
  exact smul_hull o (by rw [norm_algebraMap', Avg.hc]) (m _ ((avg p k s).hx i))

variable (p) in
theorem exists_int (c : C) : ∃ k : ℕ, ‖(p : C) ^ k * c‖ ≤ 1 := (((tendsto_p p C).mul_const c).norm.eventually_le_const (by simp)).exists

variable (p Y N) in
abbrev lims := clo p (hull Y) (Algebra.adjoin C N).toSubring

theorem const_lims (o : 1 ∈ Y) (c : C) : algebraMap C _ c ∈ lims p Y N :=
  mem_adicClosure_of_mem ((exists_int p c).imp fun k le => by convert smul_hull o le (one_mem _) using 1; ext; simp) (Subalgebra.algebraMap_mem _ c)

theorem smul_lims (o : 1 ∈ Y) (c : C) (h : φ ∈ lims p Y N) : c • φ ∈ lims p Y N := mul_mem (const_lims o c) h

theorem adjoin_le {R : Subring (G → C)} (c : ∀ c : C, algebraMap C _ c ∈ R) (h : N ⊆ R) : (Algebra.adjoin C N).toSubring ≤ R :=
  Algebra.adjoin_le (S := { R with algebraMap_mem' := c }) h

variable [IsFiniteZpModule p G]
include p

theorem exp_lims (o : 1 ∈ Y) (b : d ∈ pb p (hull Y)) (m : d ∈ lims p Y N) (h : ∀ g, ‖φ g - 1‖ < (p : ℝ)⁻¹ ∧ padicLogarithm (φ g) = p ^ 2 * d g) : φ ∈ lims p Y N := by
  obtain ⟨j, b⟩ := b
  have p0 := p_ne p C
  have s : HasSum (fun n => ((p : C) ^ n / p ^ j * (p ^ n * (n ! : C)⁻¹)) • ((p : G → C) ^ j * d ^ n)) φ :=
    Pi.hasSum.2 fun g => (HasLog.hasSum_exp_padicLog (h g).1).congr_fun fun n => by
      simp only [(h g).2, p_mul, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; field_simp; ring
  have k (k : ℕ) : ∃ b ∈ hull Y, φ - (p : G → C) ^ k * b ∈ lims p Y N := by
    obtain ⟨i, le⟩ := eventually_atTop.1 (((tendsto_p p C).div_const (p ^ j)).norm.eventually_le_const (u := ‖(p : C) ^ k‖)
      (by rw [zero_div, norm_zero, norm_pos_iff]; exact pow_ne_zero _ p0))
    obtain ⟨b, hb, e⟩ := tail o s b (pow_ne_zero k p0) fun n l => (norm_mul_le_of_le (le n l) (by
      rw [norm_mul, norm_pow, Pow.norm_p, inv_pow, ← map_natCast (algebraMap ℚ_[p] C), ← map_inv₀, norm_algebraMap']
      exact inv_mul_le_one_of_le₀ ((HasLog.norm_inv_factorial p n).trans (pow_le_pow_right₀ (mod_cast hp.out.one_le) (by omega))) (by positivity))).trans_eq (mul_one _)
    exact ⟨b, hb, by rw [p_mul, e]; exact sum_mem fun n _ => smul_lims o _ (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem m _))⟩
  obtain ⟨b, hb, e⟩ := k 0
  exact clo_le_clo_of_le le_rfl ⟨by simpa using add_mem e.1 (le_fr hb), k⟩

theorem log_lims (o : 1 ∈ Y) (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (hY : ∀ᶠ x : C in 𝓝 0, expChar (x • d) ∈ Y)
    (hN : ∀ᶠ k : ℕ in atTop, fn (expChar ((p : C) ^ k • d)) ∈ N) : d ∈ lims p Y N := by
  obtain ⟨j, H⟩ := exists_disc p (hY.and (ev_exp hc hd one_pos))
  have p0 := p_ne p C
  have s (x le) := hasSum_exp (H x le).2.2
  have c := cauchy_hull o fun x e => ⟨_, mem_hull (H (ι x) (by simp [e])).1, s _ (by simp [e])⟩
  rw [← inv_smul_smul₀ (pow_ne_zero j p0) d]
  refine smul_lims o _ ⟨le_fr (by simpa using c 1), fun k => ?_⟩
  obtain ⟨i, hi⟩ := eventually_atTop.1 hN
  have le : ‖(p : C) ^ (k + i)‖ ≤ 1 := by simpa only [Nat.cast_pow] using IsUltrametricDist.norm_natCast_le_one C (p ^ (k + i))
  obtain ⟨b, hb, e⟩ := tail o (s _ le) c (pow_ne_zero 2 (pow_ne_zero (k + i) p0)) (k := 2) fun n l => by
    rw [norm_pow _ n, norm_pow _ 2]; exact pow_le_pow_of_le_one (norm_nonneg _) le l
  refine ⟨_, neg_mem (nsmul_mem hb (p ^ i)), Subalgebra.mem_toSubring.2 ?_⟩
  convert (Algebra.adjoin C N).smul_mem (sub_mem (Algebra.subset_adjoin (hi (k + i + j) (by omega))) (one_mem _)) ((p : C) ^ (k + i))⁻¹ using 1
  rw [eq_inv_smul_iff₀ (pow_ne_zero _ p0), pow_add _ _ j]
  ext g
  have := congrFun e g
  simp [Finset.sum_range_succ] at this ⊢
  linear_combination -this

theorem exists_open {Q : G → Prop} (h : ∀ᶠ g in 𝓝 1, Q g) : ∃ U : OpenSubgroup G, ∀ g ∈ U, Q g := by
  obtain ⟨W, le, o, m⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨U.1, fun g m => le g (h m)⟩

theorem exists_reps {Q : G → Prop} (h : ∀ᶠ g in 𝓝 1, Q g) : ∃ s : G → G, IsLocallyConstant s ∧ ∀ g, Q (s g * g) := by
  obtain ⟨U, h⟩ := exists_open h
  have := QuotientGroup.discreteTopology (N := U.1) U.2
  exact ⟨_, ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := U.1))).comp (·.out⁻¹),
    fun g => h _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ U.1)))⟩

theorem smooth_mem {R : Subring (G → C)} (c : ∀ c : C, (fun _ => c) ∈ R) (fin : ∀ χ, IsOfFinOrder χ → fn χ ∈ R) (s : IsLocallyConstant φ) : φ ∈ R := by
  obtain ⟨U, h⟩ := exists_open (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u g => φ (u * g) = φ g) fun g _ => by
    simpa [sub_eq_zero] using ((s.comp_continuous continuous_mul).sub (s.comp_continuous continuous_snd)).eventually_eq (1, g))
  have := Fintype.ofFinite (G ⧸ U.1)
  have (a b : G ⧸ U.1) : ∃ w : G ⧸ U.1 → C, (fun g : G => w g) ∈ R ∧ w a = 1 ∧ (a ≠ b → w b = 0) := by
    by_cases e : a = b
    · exact ⟨1, c 1, rfl, absurd e⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨χ, f, k, ne⟩ := Chars.exists_separate (C := PadicAlgCl p) (N := U.1) U.isClosed (mt QuotientGroup.eq.2 e)
    exact ⟨fun z => (ι (QuotientGroup.lift U.1 χ.1 k z).val - ι (χ b)) * (ι (χ a) - ι (χ b))⁻¹,
      mul_mem (sub_mem (fin _ ((up C).isOfFinOrder f)) (c _)) (c _),
      mul_inv_cancel₀ (a := ι (χ a) - ι (χ b)) (sub_ne_zero.2 fun e => ne (by simp [Units.ext ((ι).injective e)])), fun _ => mul_eq_zero_of_left (sub_self _) _⟩
  choose w m h1 h0 using this
  convert R.sum_mem (t := Finset.univ (α := G ⧸ U.1)) fun a _ => mul_mem (c (φ (Quotient.out a))) (R.prod_mem (t := .univ) fun b _ => m a b) using 1
  ext g
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [Fintype.sum_eq_single (g : G ⧸ U.1) fun a ne => mul_eq_zero_of_right (φ a.out) (Finset.prod_eq_zero (f := fun c => w a c g) (Finset.mem_univ (g : G ⧸ U.1)) (h0 _ _ ne))]
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.1 g
  simp only [h1, Finset.prod_const_one, mul_one]
  rw [← h u u.2 g trivial, mul_comm, ← e]

theorem step_eq {s : G → Z} (h : IsLocallyConstant s) (φ : Z → C) :
    (fun g => φ (s g)) = ∑ z ∈ h.range_finite.toFinset, φ z • fun g => if s g = z then (1 : C) else 0 := by ext; simp

variable (Y) in
abbrev cut (r : ℝ) := Y ∩ Chars.ball C .univ r

variable (p Y) in
def good : Subring (G → C) := clo p (late fun r => pb p (hull (cut Y r))) LocallyConstant.coeFnRingHom.range

variable (fin : ∀ χ, IsOfFinOrder χ → χ ∈ Y)
include fin

theorem ev_fin {χ} (h : IsOfFinOrder χ) : ∀ᶠ r in 𝓝[<] 1, χ ∈ cut Y r := by
  obtain ⟨r, -, lt, m⟩ := Chars.exists_ball χ
  filter_upwards [Ico_mem_nhdsLT lt] with s le using ⟨fin χ h, Chars.ball_mono le.1 m⟩

theorem step_hull {s : G → Z} (h : IsLocallyConstant s) :
    ∃ k : ℕ, ∀ᶠ r in 𝓝[<] 1, ∀ φ : Z → C, (∀ g, ‖φ (s g)‖ ≤ 1) → ((p : G → C) ^ k * fun g => φ (s g)) ∈ hull (cut Y r) := by
  have (z : Z) := smooth_mem (R := fr p (late fun r => hull (cut Y r)))
    (fun c => (exists_int p c).imp fun k le => (ev_fin fin .one).mono fun r o => by convert smul_hull o le (one_mem _) using 1; ext; simp)
    (fun χ f => le_fr ((ev_fin fin f).mono fun _ => mem_hull)) (h.comp fun x => if x = z then 1 else 0)
  refine (h.range_finite.eventually_all.2 fun z _ => ev_fr (this z)).exists.imp fun k e => ?_
  filter_upwards [h.range_finite.eventually_all.2 e, ev_fin fin .one] with r e o φ le
  rw [step_eq h, Finset.mul_sum]
  refine sum_mem fun z m => ?_
  obtain ⟨g, rfl⟩ := h.range_finite.mem_toFinset.1 m
  rw [mul_smul_comm]; exact smul_hull o (le g) (e _ ⟨g, rfl⟩)

theorem eventually_mem_powerBounded_of_isLocallyConstant (h : IsLocallyConstant φ) (le : ∀ g, ‖φ g‖ ≤ 1) : φ ∈ late fun r => pb p (hull (cut Y r)) :=
  let ⟨k, e⟩ := step_hull fin h
  e.mono fun _ e => ⟨k, fun n => e (· ^ n) fun g => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (le g)⟩

theorem smooth_good (h : IsLocallyConstant φ) : φ ∈ good p Y :=
  mem_adicClosure_of_mem (((tendsto_p p C).eventually (ev_small h.continuous one_pos)).exists.imp fun k lt =>
    eventually_mem_powerBounded_of_isLocallyConstant fin (h.comp ((p : C) ^ k * ·)) fun g => (lt g).le) ⟨⟨φ, h⟩, rfl⟩

theorem eventually_inv_smul_mem_powerBounded_of_good (h : φ ∈ good p Y) (t : C) (le : ∀ g, ‖φ g‖ ≤ ‖t‖) : ∀ᶠ r in 𝓝[<] 1, t⁻¹ • φ ∈ pb p (hull (cut Y r)) := by
  obtain ⟨b, m, c, (e : ⇑c = t⁻¹ • φ - _)⟩ := (mul_mem (smooth_good fin (.const t⁻¹)) h).2 0
  rw [pow_zero, one_mul] at e
  rw [← add_eq_of_eq_sub e]
  refine mem_iff_eventually_mem_subring.1 (add_mem (eventually_mem_powerBounded_of_isLocallyConstant fin c.isLocallyConstant fun g => Pow.sub_le (x := t⁻¹ * φ g) ?_ (not_lt.1 fun lt : 1 < ‖b g‖ => ?_) (congrFun e g)) m)
  · rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (le g) (norm_nonneg _)
  obtain ⟨r, k, m⟩ := (mem_iff_eventually_mem_subring.1 m).exists
  obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_atTop_of_one_lt lt).const_mul_atTop (norm_pos_iff.2 (pow_ne_zero k (p_ne p C)))).eventually_gt_atTop 1).exists
  have le : hull (cut Y r) ≤ hull ((⊤ : Submonoid (Chars G C)) : Set (Chars G C)) :=
    Subring.topologicalClosure_mono (Subring.closure_mono fun _ ⟨c, a, χ, _, e⟩ => ⟨c, a, χ, trivial, e⟩)
  exact lt.not_ge (by simpa using norm_hull (V := C) (.proj g) (fun χ _ => (Chars.norm_eq_one χ g).le) (le (m n)))

theorem log_good (hd : ∀ a b, d (a * b) = d a + d b)
    (h : ∀ k : ℕ, ∃ r < 1, ∀ x, ‖x‖ = 1 → ∃ χ ∈ cut Y r, ∀ g, padicLogarithm (χ g : C) = ι x * ((p : C) ^ k)⁻¹ * d g) : d ∈ good p Y := by
  have := Algebra.charZero_of_charZero ℚ_[p] C
  refine (and_iff_right_of_imp fun H => ?_).2 fun k => ?_
  · obtain ⟨b, m, c, (e : c.toFun = _)⟩ := H 0
    simpa only [e, pow_zero, one_mul, sub_add_cancel] using add_mem (smooth_good fin c.isLocallyConstant).1 (le_fr m)
  obtain ⟨r₁, lt, h⟩ := h k
  obtain ⟨ε, e0, e1⟩ := exists_between (Pow.inv_p_pos p)
  obtain ⟨s, sm, near⟩ := exists_reps ((Chars.affinoid_ball (G := G) (C := C) lt).equi ε e0)
  refine ⟨((p : C) ^ k)⁻¹ • fun g => d (s g * g), mem_iff_eventually_mem_subring.2 ?_, ⟨_, sm.comp (-d ·)⟩, ?_⟩
  swap; · rw [p_mul, smul_inv_smul₀ (pow_ne_zero _ (p_ne p C))]; ext g; show -d (s g) = _; simp [hd]
  obtain ⟨j, st⟩ := step_hull fin sm
  filter_upwards [st, ev_fin fin .one, Ico_mem_nhdsLT lt] with r st o le
  have c := cauchy_hull (p := p) o (a := fun n => (n ! : C)⁻¹ • ((p : G → C) ^ j * (((p : C) ^ k)⁻¹ • fun g => d (s g * g)) ^ n)) fun x e => by
    obtain ⟨χ, m, e⟩ := h x e
    refine ⟨_, mul_mem (st (fn χ) fun g => (Chars.norm_eq_one χ _).le) (mem_hull ⟨m.1, Chars.ball_mono le.1 m.2⟩), ?_⟩
    have := (hasSum_exp fun g => ⟨(near g χ m.2).trans_lt e1, e _⟩).mul_left ((p : G → C) ^ j)
    simp only [mul_smul_comm, map_mul] at this
    rw [mul_assoc]; exact this
  refine ⟨j, fun n => ?_⟩
  have := smul_hull o (IsUltrametricDist.norm_natCast_le_one C n !) (c n)
  rwa [smul_inv_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)] at this

variable {I : Type} [Fintype I] {l : I → G → C} (hc : ∀ i, Continuous (l i)) (gd : ∀ i, l i ∈ good p Y) (inj : ∀ a b, (∀ i, l i a = l i b) → a = b)
include hc gd inj

theorem idem_lims (h : IsLocallyConstant φ) (id : IsIdempotentElem φ) : ∀ᶠ r in 𝓝[<] 1, φ ∈ lims p (cut Y r) (.range l) := by
  obtain ⟨Q, m, lt⟩ := (kaplansky ((Algebra.adjoin C (.range l)).comap (ContinuousMap.coeFnAlgHom C)) fun a b ne =>
    let ⟨i, ne⟩ := not_forall.1 (mt (inj a b) ne)
    ⟨⟨l i, hc i⟩, Algebra.subset_adjoin (Set.mem_range_self i), ne⟩).exists_dist_lt ⟨φ, h.continuous⟩ (norm_pos_iff.2 (p_ne p C))
  have q : ⇑Q ∈ good p Y := adjoin_le (fun c => smooth_good fin (.const c)) (Set.range_subset_iff.2 gd) m
  filter_upwards [eventually_inv_smul_mem_powerBounded_of_good fin (sub_mem q (smooth_good fin h)) p fun g => (dist_eq_norm' _ _).ge.trans ((ContinuousMap.dist_apply_le_dist g).trans lt.le),
    mem_iff_eventually_mem_subring.1 (eventually_mem_powerBounded_of_isLocallyConstant fin h fun g => by rcases IsIdempotentElem.iff_eq_zero_or_one.1 (show IsIdempotentElem (φ g) from congrFun id g) with e | e <;> simp [e])] with r a b
  refine idem_mem id b a ?_ hp.out.ne_zero
  rw [← pow_one (p : G → C), p_mul, pow_one, smul_inv_smul₀ (p_ne p C), add_sub_cancel]; exact m

theorem char_lims (hd : ∀ i a b, l i (a * b) = l i a + l i b) {U : Set (Chars G C)} (af : Chars.Affinoid U) {a : I → Chars G C → C}
    (bd : ∀ i, ∃ M, ∀ χ ∈ U, ‖a i χ‖ ≤ M) (eq : ∀ χ ∈ U, ∀ g, padicLogarithm (χ g : C) = ∑ i, a i χ * l i g) :
    ∀ᶠ r in 𝓝[<] 1, ∀ χ ∈ U, fn χ ∈ lims p (cut Y r) (.range l) := by
  have p0 := p_ne p C
  have (i : I) : ∃ k : ℕ, ∀ χ ∈ U, ‖(p : C) ^ k * a i χ‖ ≤ 1 := let ⟨M, h⟩ := bd i
    (((tendsto_p p C).norm.mul_const M).eventually_le_const (u := 1) (by simp)).exists.imp fun k le χ m => (norm_mul_le_of_le le_rfl (h χ m)).trans le
  choose k hk using this
  obtain ⟨ε, e0, e1⟩ := exists_between (Pow.inv_p_pos p)
  obtain ⟨s, sm, near⟩ := exists_reps ((af.equi ε e0).and (eventually_all.2 fun i => ((hc i).norm.tendsto' 1 0 (by simpa using hd i 1 1)).eventually_le_const
    (norm_pos_iff.2 (pow_ne_zero (k i + 2) p0))))
  filter_upwards [ev_fin fin .one, sm.range_finite.toFinset.eventually_all.2 fun z _ =>
    idem_lims fin hc gd inj (sm.comp fun x => if x = z then 1 else 0) (funext (by simp +contextual)), eventually_all.2 fun i =>
    eventually_inv_smul_mem_powerBounded_of_good fin (add_mem (smooth_good fin (sm.comp (l i))) (gd i)) (p ^ (k i + 2)) fun g => by simpa [hd] using (near g).2 i] with r o id b χ m
  have st (φ : G → C) : (fun g => φ (s g)) ∈ lims p (cut Y r) (.range l) := by rw [step_eq sm]; exact sum_mem fun z m => smul_lims o _ (id z m)
  have ll (i) : l i ∈ lims p (cut Y r) (.range l) := by
    obtain ⟨j, b⟩ := b i
    refine mem_adicClosure_of_mem ?_ (Algebra.subset_adjoin (Set.mem_range_self i))
    convert sub_mem (mul_mem (st fun _ => p ^ (k i + 2)).1 ⟨j, b 1⟩) (st (l i)).1 using 1
    ext; simp [p0, mul_add]
  have := exp_lims (p := p) o (φ := fun g => (χ (s g * g) : C)) (d := ∑ i, (p ^ k i * a i χ) • ((p : C) ^ (k i + 2))⁻¹ • (l i ∘ s + l i))
    (sum_mem fun i _ => by rw [← smul_one_mul]; exact mul_mem (le_powerBounded (smul_hull o (hk i χ m) (one_mem _))) (b i))
    (sum_mem fun i _ => smul_lims o _ (smul_lims o _ (add_mem (st (l i)) (ll i)))) fun g => ⟨((near g).1 χ m).trans_lt e1, by
      simp only [eq χ m, Finset.sum_apply, Finset.mul_sum, hd, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, pow_add]
      exact Finset.sum_congr rfl fun i _ => by field_simp⟩
  convert mul_mem (st (fn χ⁻¹)) this using 1
  ext; simp

omit fin hc gd inj in
theorem zero_of_lims [IsUltrametricDist V] {Y N : Submonoid (Chars G C)} {f : Chars G C → V} (h : Chars.Approx Y f) (af : Chars.Affinoid (Y : Set (Chars G C)))
    (le : N ≤ Y) (z : ∀ χ ∈ N, f χ = 0) {χ} (m : χ ∈ Y) (k : fn χ ∈ lims p (Y : Set (Chars G C)) (N.map fn)) : f χ = 0 := by
  obtain ⟨F, M, u, bd⟩ := exists_seq h af
  have t (φ) (m : φ ∈ (Algebra.adjoin C (N.map fn : Set (G → C))).toSubmodule) : Tendsto (F · φ) atTop (𝓝 0) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨χ, m, rfl⟩ := m; exact z χ m ▸ u.tendsto_at (le m)
    | zero => simp
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa using a.const_smul c
  refine norm_le_zero_iff.1 ((ge_of_tendsto' ((tendsto_p p C).norm.mul_const M) fun n => ?_).trans (by simp))
  obtain ⟨b, hb, e⟩ := k.2 n
  have := ((u.tendsto_at m).sub (t _ e)).norm
  simp only [map_sub, sub_sub_cancel, p_mul, map_smul, norm_smul, sub_zero] at this
  exact le_of_tendsto' this fun j => by gcongr; exact norm_hull _ (bd j) hb

end ArtinAllFields.EF.An.Runge
