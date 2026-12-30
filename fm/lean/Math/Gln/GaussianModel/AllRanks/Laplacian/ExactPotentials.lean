import Gln.GaussianModel.AllRanks.Laplacian.HaarHarnack
import Gln.GaussianModel.AllRanks.Laplacian.SpikeDegreeBound

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems Stage MeasureTheory

namespace Space
variable {Ω : Space} {U : Set Ω.X} {g : C(Ω.X, ℝ)} {r : ℝ} {Q R : Ω.Op}

def osc (U : Set Ω.X) (g : C(Ω.X, ℝ)) : ℝ := ⨆ p : U × Ω.A, |g (p.2 +ᵥ p.1.1) - g (Ω.pt p.2)|

theorem abs_sub_le_oscillation {x} (m : x ∈ U) (g : C(Ω.X, ℝ)) (a : Ω.A) : |g (a +ᵥ x) - g (Ω.pt a)| ≤ osc U g :=
  le_ciSup (f := fun p : U × Ω.A => |g (p.2 +ᵥ p.1.1) - g (Ω.pt p.2)|)
    ⟨_, forall_mem_range.2 fun _ => (abs_sub ..).trans (add_le_add (g.abs_le_norm _) (g.abs_le_norm _))⟩ (⟨x, m⟩, a)

theorem oscillation_le (p : 0 ≤ r) (l : ∀ x ∈ U, ∀ a : Ω.A, |g (a +ᵥ x) - g (Ω.pt a)| ≤ r) : osc U g ≤ r := Real.iSup_le (fun q => l _ q.1.2 _) p
theorem oscillation_nonneg : 0 ≤ osc U g := Real.iSup_nonneg fun _ => abs_nonneg _
@[simp] theorem oscillation_neg : osc U (-g) = osc U g := by simp only [osc, ContinuousMap.neg_apply, ← neg_sub', abs_neg]
theorem oscillation_T_smul_le (b) : osc U (Ω.T b • g) ≤ osc U g := oscillation_le oscillation_nonneg fun x m a => by simpa [add_vadd] using abs_sub_le_oscillation m g (b + a)

def Signed (R : Ω.Op) : Prop := ∃ c > (0 : ℝ), ∃ S S', Ω.Mean univ S ∧ Ω.Mean univ S' ∧ R = c • (S - S')

variable (Ω) in
def means : Subalgebra ℝ Ω.Op := Algebra.adjoin ℝ {S | Ω.Mean univ S}

theorem Mean.mem_means {O} (m : Ω.Mean O Q) : Q ∈ Ω.means := Algebra.subset_adjoin m.univ
theorem T_mem (a) : Ω.T a ∈ Ω.means := (mean_T (mem_univ a)).mem_means

theorem Signed.mul (s : Signed R) (m : Q ∈ Ω.means) : Signed (Q * R) := by
  induction m using Algebra.adjoin_induction generalizing R with
  | mem Q m => obtain ⟨c, p, S, S', a, b, rfl⟩ := s; exact ⟨c, p, _, _, Mean.mul' m a, Mean.mul' m b, by rw [mul_smul_comm, mul_sub]⟩
  | mul P Q _ _ a b => exact mul_assoc P Q R ▸ a (b s)
  | algebraMap r =>
    obtain ⟨c, p, S, S', a, b, rfl⟩ := s
    rw [← Algebra.smul_def]
    obtain q | rfl | q := lt_trichotomy r 0
    exacts [⟨-r * c, by nlinarith, S', S, b, a, by module⟩, ⟨c, p, S, S, a, a, by simp⟩, ⟨r * c, by positivity, S, S', a, b, by module⟩]
  | add P Q _ _ a b =>
    obtain ⟨c, p, S, S', m, m', e⟩ := a s
    obtain ⟨d, q, N, N', n, n', f⟩ := b s
    have k {S N} (m n) := convex_iff_div.1 (convex_mean (Ω := Ω) (O := univ)) (x := S) m (y := N) n p.le q.le (add_pos p q)
    exact ⟨c + d, add_pos p q, _, _, k m n, k m' n', by rw [add_mul, e, f]; match_scalars <;> field_simp⟩

end Space

namespace Stage
variable {Ω : Stage} {U : Set Ω.X} {p q F : C(Ω.X, ℝ)} {ε d c : ℝ} {P R S S' : Ω.Op} {O : Set Ω.A} {K : Set Ω.V} {b : Ω.A}

def Approx (U : Set Ω.X) (ε d : ℝ) (p : C(Ω.X, ℝ)) (P : Ω.Op) : Prop := Ω.W.Bound d p fun g => (P • g) Ω.zero + d * (osc U g + ε * ‖g‖)

theorem Approx.mean (A : Approx U ε d p P) (e : 0 ≤ ε) (m : Ω.Mean O S) : Approx U ε d (S • p) (star S * P) := by
  have := Bound.nonneg A
  simp only [Approx, mul_smul]
  refine m.mem (K := {S | Ω.W.Bound d (S • p) fun g => (star S • P • g) Ω.zero + d * (osc U g + ε * ‖g‖)}) isClosed_bound
    (fun S a S' b s t u v o => ?_) fun a _ => (bound_T A a).mono le_rfl fun g => ?_
  · obtain rfl := eq_sub_of_add_eq o
    rw [mem_ofPred]
    convert (Bound.smul a u).add (Bound.smul b v) using 2 <;> (try simp [add_smul]) <;> ring
  rw [star_T, smul_comm]; gcongr; exacts [oscillation_T_smul_le _, (mean_T (mem_univ _)).norm_le g]

theorem Approx.signed (A : Approx U ε d p P) (e : 0 ≤ ε) (m : Ω.Mean O S) (m' : Ω.Mean O S') (n : 0 ≤ c) :
    Approx U ε (c * (d + d)) ((c • (S - S')) • p) (star (c • (S - S')) * P) := by
  unfold Approx
  convert (Bound.add (A.mean e m) (Bound.neg (A.mean e m'))).smul n using 2
  · rw [smul_assoc, sub_smul, sub_eq_add_neg]
  simp [sub_mul, sub_smul]; ring

def Weil.dipole (w : Ω.Weil K ε) (b : Ω.A) (k : ℕ) : C(Ω.X, ℝ) := (w.w 0 k).fn - (w.w b k).fn

theorem Weil.approx (w : Ω.Weil K ε) (e : ε ∈ Ioc 0 1) (m : Ω.Mean O S) (t : Tendsto (S • w.dipole b ·) atTop (𝓝 F)) :
    Approx ((fun u => Ω.pt (Ω.tor u)) '' K) ε 2 F (star S * (1 - Ω.T b)) := by
  set Z := (fun u => Ω.pt (Ω.tor u)) '' K
  refine Bound.limit (l := (𝓝ˢ Z).smallSets) (U := fun U g => ((star S * (1 - Ω.T b)) • g) Ω.zero + 2 * (osc U g + ε * ‖g‖))
    ((frequently_smallSets_mem _).mono fun U u => ?_) fun g δ p => ?_
  · refine (isClosed_bound (d := fun _ => 2) (h := fun h => h) (U := fun _ => _)).mem_of_tendsto t ?_
    filter_upwards [w.eventually_one_le_trap (bounded_of_compact (toFinite {0, b}).isCompact) u] with k h
    obtain ⟨V, a, l⟩ := between_sub (u := w.w 0 k) (by simp [w.w_sys]) (w.deg_le b k) (h 0 (by simp) _ fun _ => vadd_mem_vadd_set)
      (h b (by simp) _ fun _ => vadd_mem_vadd_set)
    refine Approx.mean (a.mono (by linarith [e.2]) fun g => (l g (g (Ω.pt 0) + osc U g) (g (Ω.pt b) - osc U g)
      (forall_mem_image.2 fun x i => by linarith [(abs_le.1 (abs_sub_le_oscillation i g 0)).2])
      (forall_mem_image.2 fun x i => by linarith [(abs_le.1 (abs_sub_le_oscillation i g b)).1])).trans_eq ?_) e.1.le m
    simp [sub_smul]; ring
  refine eventually_smallSets.2 ⟨{x | ∀ a : Ω.A, |g (a +ᵥ x) - g (Ω.pt a)| ≤ δ / 2 + osc Z g}, mem_nhdsSet_iff_forall.2 (forall_mem_image.2 fun u i => ?_),
    fun U l => by linarith [oscillation_le (add_nonneg (half_pos p).le oscillation_nonneg) l]⟩
  filter_upwards [eventually_near_pt g (half_pos p) _] with x l a
  exact (abs_sub_le ..).trans (add_le_add (l a) (by simpa using abs_sub_le_oscillation (U := Z) ⟨u, i, rfl⟩ g a))

def fine (S : Ω.Op) (b : Ω.A) : Filter C(Ω.X, ℝ) where
  sets := {s | ∃ K ∈ 𝓝 0, ∃ ε > 0, ∀ (w : Ω.Weil K ε) F, Tendsto (S • w.dipole b ·) atTop (𝓝 F) → F ∈ s}
  univ_sets := ⟨_, univ_mem, 1, one_pos, by simp⟩
  sets_of_superset := fun ⟨K, k, ε, p, h⟩ l => ⟨K, k, ε, p, fun w F t => l (h w F t)⟩
  inter_sets := fun ⟨_, k, _, p, h⟩ ⟨_, k', _, p', h'⟩ => ⟨_, inter_mem k k', _, lt_min p p', fun w F t =>
    ⟨h (w.weaken inter_subset_left (min_le_left ..)) F t, h' (w.weaken inter_subset_right (min_le_right ..)) F t⟩⟩

theorem eventually_approx (m : Ω.Mean O S) (k : K ∈ 𝓝 0) (e : ε ∈ Ioc 0 1) :
    ∀ᶠ F in fine S b, Approx ((fun u => Ω.pt (Ω.tor u)) '' K) ε 2 F (star S * (1 - Ω.T b)) := ⟨K, k, ε, e.1, fun w _ => w.approx e m⟩

def IsExactPotential (P : Ω.Op) (p : C(Ω.X, ℝ)) : Prop := ∃ S B b R, Ω.Mean B S ∧ Ω.Bounded B ∧ Ω.Good S ∧ Signed R ∧
  Tendsto (R • ·) (fine S b) (𝓝 p) ∧ P = star R * (star S * (1 - Ω.T b))

theorem IsExactPotential.mul (c : IsExactPotential P p) (m : R ∈ Ω.means) : IsExactPotential (star R * P) (R • p) := by
  obtain ⟨S, B, b, Q, a, o, g, s, t, rfl⟩ := c
  exact ⟨S, B, b, _, a, o, g, s.mul m, by simpa only [mul_smul] using t.const_smul R, by rw [star_mul', mul_assoc]⟩

end Stage

namespace Setting
variable {Ω : Setting} {p : C(Ω.X, ℝ)} {P S φ : Ω.Op} {O : Set Ω.A}

theorem fine_neBot (m : Ω.Mean O S) (g : Ω.Good S) (b) : (fine S b).NeBot := forall_mem_nonempty_iff_neBot.1 fun s ⟨K, k, ε, p, h⟩ => by
  obtain ⟨w⟩ := Ω.weil k p
  choose F t using w.exists_tendsto m g
  exact ⟨_, h w _ (by simpa only [← smul_sub, Weil.dipole] using (t 0).sub (t b))⟩

theorem charge_bound (c : IsExactPotential P p) : ∃ d, Ω.W.Bound d p fun g => (P • g) Ω.zero := by
  obtain ⟨S, B, b, _, m, -, g, ⟨c, c0, Q, Q', a, a', rfl⟩, t, e⟩ := c
  have := fine_neBot m g b
  refine ⟨c * (2 + 2), Bound.limit (l := (𝓝 (0 : Ω.V)).smallSets.curry (𝓝[>] 0))
    (U := fun i g => (P • g) Ω.zero + c * (2 + 2) * (osc ((fun u => Ω.pt (Ω.tor u)) '' i.1) g + i.2 * ‖g‖)) ?_ fun g δ q => ?_⟩
  · refine (frequently_curry_iff _).2 <| (frequently_smallSets_mem _).mono fun K k => Eventually.frequently ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε i
    exact (isClosed_bound (d := fun _ => _) (h := fun h => h) (U := fun _ => _)).mem_of_tendsto t
      ((eventually_approx m k i).mono fun F A => e ▸ A.signed i.1.le a a' c0.le)
  obtain ⟨r, r0, l⟩ := exists_pos_mul_lt q (c * (2 + 2) * (1 + ‖g‖))
  refine eventually_curry_iff.2 <| (eventually_smallSets_forall.2 (tendsto_tor.eventually (eventually_near g r0))).mono fun K k => ?_
  filter_upwards [Ioc_mem_nhdsGT r0] with ε i
  grw [oscillation_le r0.le (forall_mem_image.2 fun u j a => by simpa [add_comm] using k u j (Ω.pt a)), i.2]
  linarith

variable (Ω) in
def Smooth (φ : Ω.Op) : Prop := ∀ ε > 0, ∀ᶠ u in 𝓝 0, ∀ (g : C(Ω.X, ℝ)) x, |(φ • g) (Ω.tor u +ᵥ x) - (φ • g) x| ≤ ε * ‖g‖

theorem exists_smooth (n : O ∈ 𝓝 0) : ∃ φ, Ω.Mean O φ ∧ Ω.Smooth φ := by
  borelize Ω.V
  obtain ⟨κ, ψ, a, b, -, l⟩ := exists_bumps .addHaar (Ω.torRep.near n)
  have i := integrable_of_integral_eq_one a.total
  obtain ⟨φ, m, e⟩ := exists_mean_integral a.nonneg a.total a.mem (Ω.torRep.integrable i)
  refine ⟨φ, m, fun ε p => (l _ (half_pos p)).mono fun u h g x => ?_⟩
  have : (∫ y, ψ y • |Ω.torRep.T y • g - g| ∂.addHaar) x ≤ ‖g‖ + ‖g‖ := integral_smul_mem (K := {f : C(Ω.X, ℝ) | f x ≤ _})
    (isClosed_le (by fun_prop) (by fun_prop)) (convex_halfSpace_le (ContinuousMap.evalCLM ℝ x).isLinear _) b.nonneg b.total
    (b.integrable (Ω.torRep.continuous_abs g)) fun y _ => (abs_sub ..).trans (add_le_add (g.abs_le_norm _) (g.abs_le_norm _))
  rw [e]
  exact (Ω.torRep.abs_integral_sub i b h g x).trans ((mul_le_mul_of_nonneg_left this (half_pos p).le).trans_eq (by ring))

theorem exists_charge (s : Ω.Mean O S) (o : Ω.Bounded O) (g : Ω.Good S) (m : Ω.Mean univ P) (H : Ω.HarnackEstimate P) (f : Ω.Mean univ φ) (sm : Ω.Smooth φ) (b) :
    ∃ p, IsExactPotential (φ * P * S * (1 - Ω.T b) ^ 2 * star (φ * P * S * (1 - Ω.T b) ^ 2)) p := by
  have := fine_neBot s g b
  let Q := φ * ((1 - Ω.T b) * P)
  let L := star Q * (star S * (1 - Ω.T b))
  have e : Q = (1 : ℝ) • (φ * P - φ * P * Ω.T b) := by rw [one_smul]; ring
  have m' := (f.mul' m).mul' (mean_T (mem_univ b))
  suffices Cauchy (map ((L * Q) • ·) (fine S b)) from (CompleteSpace.complete this).imp fun p t =>
    ⟨S, O, b, L * Q, s, o, g, Signed.mul ⟨1, one_pos, _, _, f.mul' m, m', e⟩ (by
      simp only [L, e, one_smul, star_sub]
      exact mul_mem (sub_mem (f.mul m).star.mem_means m'.star.mem_means) (mul_mem s.star.mem_means (sub_mem (one_mem _) (T_mem b)))), t,
      by simp only [L, Q, star_mul', star_pow, star_star]; ring⟩
  obtain ⟨C, l⟩ := H _ (bounded_of_compact (isCompact_singleton (x := b)))
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun δ q => ?_⟩
  obtain ⟨ε, small, i⟩ := ((((continuous_const_mul (128 * C)).tendsto' 0 0 (by simp)).eventually_lt_const q).filter_mono nhdsWithin_le_nhds
    |>.and (Ioc_mem_nhdsGT one_pos)).exists
  have ε0 := i.1
  obtain ⟨K, k, near⟩ := (sm ε i.1).exists_mem
  set Z := (fun u => Ω.pt (Ω.tor u)) '' K
  have one {F} (A : Approx Z ε 2 F (star S * (1 - Ω.T b))) (a) :
      Approx Z ε (1 * (2 + 2)) (Ω.T a • Q • F) (Ω.T (-a) * L) ∧ osc Z (Ω.T a • Q • F) + ε * ‖Ω.T a • Q • F‖ ≤ ε * (C * 2) + ε * (C * 2) := by
    have n := l F 2 (Bound.deg A) b rfl
    have := (norm_nonneg _).trans n
    refine ⟨by simpa only [← e, star_T] using (A.signed i.1.le (f.mul' m) m' zero_le_one).mean i.1.le (mean_T (mem_univ a)), ?_⟩
    rw [mul_smul]; gcongr
    · exact (oscillation_T_smul_le a).trans <| oscillation_le (by positivity) <| forall_mem_image.2 fun u j y => by
        rw [vadd_pt, add_comm, ← vadd_pt]; exact (near u j ..).trans (by gcongr)
    exact ((mean_T (mem_univ a)).norm_le _).trans ((f.norm_le _).trans n)
  have two {F F'} (A : Approx Z ε 2 F (star S * (1 - Ω.T b))) (A' : Approx Z ε 2 F' (star S * (1 - Ω.T b))) (a) :
      (L • Q • F) (Ω.pt (-a)) ≤ (L • Q • F') (Ω.pt a) + 64 * C * ε := by
    have := Bound.path (one A 0).1 (one A' a).1 zero_le_one
    have u := (one A 0).2
    simp only [oscillation_neg, norm_neg, smul_neg, mul_smul (Ω.T _), smul_comm L (Ω.T _), ContinuousMap.neg_apply, T_apply, neg_zero, vadd_origin, vadd_pt,
      add_zero, zero_add] at this
    linarith [(one A' a).2]
  refine ⟨_, image_mem_map (eventually_approx s k i), forall_mem_image.2 fun F A => forall_mem_image.2 fun F' A' => lt_of_le_of_lt ?_ small⟩
  rw [dist_eq_norm, mul_smul L, mul_smul L]
  refine ContinuousMap.norm_le_of_abs fun x => le_of_forall_pt (f := fun x => |(L • Q • F) x - (L • Q • F') x|) (fun a => abs_le.2 ?_) x
  have p := two A A (-a)
  have q := two A' A (-a)
  rw [neg_neg] at p q
  constructor <;> linarith [two A A a, two A A' a]

end Grand.Laplace.Setting
