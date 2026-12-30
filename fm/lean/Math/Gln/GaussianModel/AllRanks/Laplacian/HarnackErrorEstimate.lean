import Gln.GaussianModel.AllRanks.Laplacian.Basic

noncomputable section
namespace Grand.Laplace.Stage
open Set Filter Topology Pointwise Space CappedLatticeSystems MeasureTheory

variable (Ω : Stage) (G : Type) [AddCommGroup G] [TopologicalSpace G]

def HarnackEstimate (P : Ω.Op) : Prop := ∀ B, Ω.Bounded B → ∃ C, ∀ h d, Ω.W.Deg h d → ∀ b ∈ B, ‖((1 - Ω.T b) * P) • h‖ ≤ C * d

structure Rep where
  T : G → Ω.Op
  add (u y) : T (u + y) = T u * T y
  mean (y) : Ω.Mean univ (T y)
  continuous : Continuous T
  near {O} : O ∈ 𝓝 0 → ∀ᶠ y in 𝓝 0, Ω.Mean O (T y)

namespace Rep
variable {Ω G} (ρ : Ω.Rep G) {ε : ℝ} {ν : Ω.Op} {O : Set Ω.A}

def Diffuse (ν : Ω.Op) : Prop := ∀ B, Ω.Bounded B → ∀ K ∈ 𝓝 0, ∃ C, ∀ (g ω : C(Ω.X, ℝ)) d r, Ω.W.Deg g d →
  (∀ u ∈ K, ∀ x, |(ρ.T u • g) x - g x| ≤ ω x) → (∀ x, (ν • ω) x ≤ r) → ∀ b ∈ B, ∀ x, (ν • |Ω.T b • g - g|) x ≤ C * d + 4 * r

@[fun_prop] theorem continuous_smul (h : C(Ω.X, ℝ)) : Continuous (ρ.T · • h) := Op.continuous_smul ρ.continuous h

variable [IsTopologicalAddGroup G] [LocallyCompactSpace G] [NormalSpace G]

section
variable [MeasurableSpace G] [BorelSpace G] {κ : G → ℝ}

theorem integrable (i : Integrable κ .addHaar) (h : C(Ω.X, ℝ)) : Integrable (fun y => κ y • ρ.T y • h) .addHaar := by
  choose g c l k m using fun n : ℕ => (memLp_one_iff_integrable.2 i).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top (ε := (n : ENNReal)⁻¹) (by simp)
  obtain ⟨s, -, a⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := .addHaar) (f := g) (g := κ) one_ne_zero (tendsto_nhds_bot_mono'
    ENNReal.tendsto_inv_nat_nhds_zero fun n => (eLpNorm_sub_comm ..).trans_le (l n))).exists_seq_tendsto_ae
  refine (i.norm.mul_const ‖h‖).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (a.mono fun y t => t.smul_const (ρ.T y • h)))
    (.of_forall fun y => by rw [norm_smul]; gcongr; exact (ρ.mean y).norm_le h)
  exact (((k _).smul (ρ.continuous_smul h)).stronglyMeasurable_of_hasCompactSupport (c _).smul_right).aestronglyMeasurable

theorem smul_integral (i : Integrable κ .addHaar) (h : C(Ω.X, ℝ)) (u) :
    ρ.T u • ∫ y, κ y • ρ.T y • h ∂.addHaar = ∫ y, κ (y - u) • ρ.T y • h ∂.addHaar := by
  refine ((ρ.T u).1.integral_comp_comm (ρ.integrable i h)).symm.trans (.trans ?_ (integral_add_left_eq_self _ u))
  simp only [add_sub_cancel_left, ρ.add, map_smul]; rfl

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [NormalSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_abs (g : C(Ω.X, ℝ)) : Continuous fun y => |ρ.T y • g - g| := ContinuousMap.continuous_of_continuous_uncurry _ <| by
  change Continuous fun p : G × Ω.X => |(ρ.T p.1 • g) p.2 - g p.2|
  exact ((((ρ.continuous_smul g).comp continuous_fst).eval continuous_snd).sub (by fun_prop)).abs

theorem abs_integral_sub {ψ : G → ℝ} {U u} (i : Integrable κ .addHaar) (b : IsBump .addHaar U ψ) (e : ∀ y, |κ (y - u) - κ y| ≤ ε * ψ y) (g : C(Ω.X, ℝ)) (x) :
    |(ρ.T u • ∫ y, κ y • ρ.T y • g ∂.addHaar) x - (∫ y, κ y • ρ.T y • g ∂.addHaar) x| ≤ (ε • ∫ y, ψ y • |ρ.T y • g - g| ∂.addHaar) x := by
  have j {κ} (i : Integrable κ .addHaar) : Integrable (fun y => κ y * (ρ.T y • g) x) .addHaar := by
    simpa using (ContinuousMap.evalCLM ℝ x).integrable_comp (ρ.integrable i g)
  have v : Integrable (fun y => κ (y - u) - κ y) .addHaar := (i.comp_sub_right u).sub i
  have w := b.integrable (ρ.continuous_abs g)
  have := norm_integral_le_of_norm_le (f := fun y => (κ (y - u) - κ y) * ((ρ.T y • g) x - g x))
    (((ContinuousMap.evalCLM ℝ x).integrable_comp w).const_mul ε) (.of_forall fun y => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (e y) (abs_nonneg ((ρ.T y • g) x - g x)))
  simp only [mul_sub _ _ (g x)] at this
  rw [integral_sub (j v) (v.mul_const _), integral_mul_const, integral_sub (i.comp_sub_right u) i, integral_sub_right_eq_self] at this
  rw [ρ.smul_integral i, ContinuousMap.smul_apply, ContinuousMap.integral_apply w, ContinuousMap.integral_apply (ρ.integrable i g),
    ContinuousMap.integral_apply (ρ.integrable (i.comp_sub_right u) g)]
  simpa [sub_mul, integral_sub (j (i.comp_sub_right u)) (j i), integral_const_mul] using this

end

theorem absorb (F : Finset C(Ω.X, ℝ)) (p : 0 < ε) : ∃ P, Ω.Mean univ P ∧ (∀ h ∈ F, ‖P • h - h‖ ≤ ε) ∧ ∃ K ∈ 𝓝 0,
    ∀ (N : Seminorm ℝ C(Ω.X, ℝ)) C, (∀ g, N g ≤ 2 * ‖g‖) → (∀ g d r, Ω.W.Deg g d → (∀ y ∈ K, N (ρ.T y • g - g) ≤ r) → N g ≤ C * d + 2 * r) →
      ∀ h d, Ω.W.Deg h d → N (P • h) ≤ 2 * C * d := by
  borelize G
  let Q (f : Lp ℂ 2 (.addHaar (G := G))) (h : C(Ω.X, ℝ)) := ∫ y, ‖f y‖ ^ 2 • ρ.T y • h ∂.addHaar
  have i (f : Lp ℂ 2 (.addHaar (G := G))) : Integrable (‖f ·‖ ^ 2) .addHaar := (Lp.memLp f).integrable_norm_pow two_ne_zero
  have e (f : Lp ℂ 2 (.addHaar (G := G))) : ∫ y, ‖f y‖ ^ 2 ∂.addHaar = ‖f‖ ^ 2 := by simpa using (L2.inner_def (𝕜 := ℝ) f f).symm
  have k (f) : ∃ P, Ω.Mean univ P ∧ ∀ h, Q f h = ‖f‖ ^ 2 • P • h := by
    obtain rfl | n := eq_or_ne f 0
    · refine ⟨1, mean_one trivial, fun h => (integral_eq_zero_of_ae ((Lp.coeFn_zero ℂ 2 _).mono fun y e => ?_)).trans (by simp)⟩
      simp only [e]; simp
    obtain ⟨P, m, q⟩ := exists_mean_integral (μ := .addHaar) (κ := fun y => (‖f‖ ^ 2)⁻¹ * ‖f y‖ ^ 2) (fun y => by positivity)
      (by simp [integral_const_mul, e, n]) (fun y _ => ρ.mean y) (ρ.integrable ((i f).const_mul _))
    exact ⟨P, m, fun h => by simp [q, mul_smul, integral_smul, n, Q]⟩
  choose P m q using k
  let τ (u : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_sub_right .addHaar u)
  have t (u f) : ∀ᵐ y ∂Measure.addHaar, τ u f y = f (y - u) := Lp.coeFn_compMeasurePreserving ..
  obtain ⟨U, u, l, c⟩ := local_compact_nhds (ρ.near (F.eventually_all.2 fun h _ => eventually_near h (half_pos p)))
  obtain ⟨M, b, M0⟩ := ((F.eventually_all.2 fun h _ => eventually_ge_atTop (‖h‖ + ‖h‖)).and (eventually_ge_atTop 0)).exists
  let f₀ := indicatorConstLp (μ := .addHaar) 2 isOpen_interior.measurableSet (measure_ne_top_of_subset interior_subset c.measure_ne_top) (1 : ℂ)
  have n₀ : 0 < ‖f₀‖ := by
    rw [norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 u)).ne'
      (measure_ne_top_of_subset interior_subset c.measure_ne_top)) _
  obtain ⟨B, ⟨f, fB, fN⟩, inv, H⟩ := exists_bandLimited_submodule τ (fun f => Lp.ext ((t 0 f).mono fun y e => by simpa using e))
    (fun u y f => Lp.ext (by
      filter_upwards [t u (τ y f), t (y + u) f, (measurePreserving_sub_right .addHaar u).quasiMeasurePreserving.ae (t y f)] with z a b c
      rw [a, b, c, sub_sub, add_comm]))
    (fun f => continuous_const.compMeasurePreservingLp (ContinuousMap.curry ⟨fun p : G × G => p.2 - p.1, by fun_prop⟩).continuous _ (by simp))
    f₀ ((isOpen_lt (f := fun f => M * ‖f - f₀‖ ^ 2) (g := fun f => ε / 2 * ‖f‖ ^ 2) (by fun_prop) (by fun_prop)).mem_nhds (by simp; positivity))
  rw [mem_ofPred] at fN
  refine ⟨P f, m f, fun h j => ?_, _, H 17⁻¹ (by simp), fun N C le step h d D => ?_⟩
  · have : ‖∫ y, ‖f y‖ ^ 2 • (ρ.T y • h - h) ∂.addHaar‖ ≤ ∫ y, ε / 2 * ‖f y‖ ^ 2 + M * ‖(f - f₀) y‖ ^ 2 ∂.addHaar := by
      refine norm_integral_le_of_norm_le (((i _).const_mul _).add ((i _).const_mul _)) ?_
      filter_upwards [Lp.coeFn_sub f f₀, (indicatorConstLp_coeFn_notMem : ∀ᵐ y ∂Measure.addHaar, _ → f₀ y = 0)] with y s z
      rw [norm_smul, norm_pow, norm_norm, mul_comm]
      by_cases v : y ∈ U
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        gcongr; exact ContinuousMap.norm_le_of_abs fun x => Mean.abs_sub_le (l v) fun a o => o h j x
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [s, Pi.sub_apply, z fun o => v (interior_subset o), sub_zero]
      gcongr; linarith [norm_sub_le (ρ.T y • h) h, (ρ.mean y).norm_le h, b h j]
    simp only [smul_sub] at this
    rw [integral_sub (ρ.integrable (i f) h) ((i f).smul_const h), integral_add ((i _).const_mul _) ((i _).const_mul _), integral_const_mul,
      integral_const_mul, integral_smul_const, e, e, show ∫ y, _ ∂_ = _ from q f h, ← smul_sub, norm_smul, norm_pow, norm_norm] at this
    exact (lt_of_mul_lt_mul_left (by linarith) (sq_nonneg ‖f‖)).le
  have all (j : ℕ) : ∀ f ∈ B, N (Q f h) ≤ (2 * C * d + 2⁻¹ ^ j * |2 * ‖h‖ - 2 * C * d|) * ‖f‖ ^ 2 := by
    induction j with
    | zero => intro f _; rw [q, map_smul_eq_mul, norm_pow, norm_norm, mul_comm]; gcongr; linarith [le (P f • h), (m f).norm_le h, le_abs_self (2 * ‖h‖ - 2 * C * d)]
    | succ j ih => ?_
    intro f b
    set r := 2 * C * d + 2⁻¹ ^ j * |2 * ‖h‖ - 2 * C * d|
    refine (step _ (‖f‖ ^ 2 * d) (r * ‖f‖ ^ 2 / 4) (by rw [q]; exact ((deg_mean D (m f)).smul _).mono (by rw [abs_sq]))
      fun y o => ?_).trans_eq (by simp only [r]; ring)
    have w (g) (a : g ∈ B) (l : ‖g‖ ≤ 3 * ‖f‖) : N (Q g h) ≤ 9 * (r * ‖f‖ ^ 2) := by
      have := (apply_nonneg N _).trans (ih f b)
      obtain s | s := le_total r 0 <;> nlinarith [ih g a, pow_le_pow_left₀ (norm_nonneg g) l 2, sq_nonneg ‖g‖]
    have : ρ.T y • Q f h - Q f h = (72⁻¹ : ℝ) • (Q ((19 : ℂ) • τ y f - (17 : ℂ) • f) h - Q ((17 : ℂ) • τ y f - (19 : ℂ) • f) h) := by
      rw [ρ.smul_integral (i f), ← integral_sub (ρ.integrable ((i f).comp_sub_right y) h) (ρ.integrable (i f) h),
        ← integral_sub (ρ.integrable (i _) h) (ρ.integrable (i _) h), ← integral_smul]
      have v (a b : ℂ) : ∀ᵐ z ∂Measure.addHaar, (a • τ y f - b • f) z = a * f (z - y) - b * f z := by
        filter_upwards [Lp.coeFn_sub (a • τ y f) (b • f), Lp.coeFn_smul a (τ y f), Lp.coeFn_smul b f, t y f] with z a b c d
        simp only [a, Pi.sub_apply, b, c, Pi.smul_apply, d, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [v 19 17, v 17 19] with z a b
      rw [a, b, ← sub_smul, ← sub_smul, smul_smul]
      congr 1; simp [Complex.sq_norm, Complex.normSq_apply]; ring
    have s (g) (e : ‖g‖ = ‖f‖) : ‖(17 : ℂ) • (τ y f - f) + (2 : ℂ) • g‖ ≤ 3 * ‖f‖ :=
      (norm_add_le ..).trans (by simp only [norm_smul, e, Complex.norm_ofNat]; linarith [o f b])
    have a₁ := w _ (sub_mem (B.smul_mem 19 (inv y f b)) (B.smul_mem 17 b)) (by convert s _ ((τ y).norm_map f) using 2; module)
    have a₂ := w _ (sub_mem (B.smul_mem 17 (inv y f b)) (B.smul_mem 19 b)) (by convert s _ (norm_neg f) using 2; module)
    rw [this, map_smul_eq_mul, Real.norm_of_nonneg (by simp)]
    linarith [(map_sub_le_add N _ _).trans (add_le_add a₁ a₂)]
  have f0 : f ≠ 0 := by rintro rfl; exact fN.not_ge (by simp; positivity)
  have := ge_of_tendsto' ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).mul_const _).const_add _).mul_const _) (all · f fB)
  rw [q, map_smul_eq_mul, norm_pow, norm_norm, mul_comm, zero_mul, add_zero] at this
  exact le_of_mul_le_mul_right this (by positivity)

theorem _root_.Grand.Laplace.Space.Mean.exists_seminorm (m : Ω.Mean O ν) :
    ∃ n : Seminorm ℝ C(Ω.X, ℝ), (∀ g r, n g ≤ r ↔ ∀ x, (ν • |g|) x ≤ r) ∧ ∀ g, ‖ν • g‖ ≤ n g ∧ n g ≤ ‖g‖ := by
  have k (g : C(Ω.X, ℝ)) (r) : ‖ν • |g|‖ ≤ r ↔ ∀ x, (ν • |g|) x ≤ r := by
    simp only [ContinuousMap.norm_le_of_nonempty, Real.norm_of_nonneg (m.ge (h := |g|) fun _ _ => abs_nonneg (g _))]
  have l (g) := (k g _).1 le_rfl
  refine ⟨.ofSMulLE (fun g => ‖ν • |g|‖) (by simp) (fun f g => (k ..).2 fun x => ?_) (fun c g => (k ..).2 fun x => ?_), k, fun g =>
    ⟨ContinuousMap.norm_le_of_abs fun x => le_trans (abs_le'.2 ⟨m.le_smul (fun x => le_abs_self (g x)) x, ?_⟩) (l g x),
      (k ..).2 fun x => m.le fun _ _ => g.abs_le_norm _⟩⟩
  · exact (m.le_smul (h := |f| + |g|) (fun x => abs_add_le (f x) (g x)) x).trans (smul_add ν |f| |g| ▸ add_le_add (l f x) (l g x))
  · rw [show |c • g| = |c| • |g| by ext; simp, smul_comm]; exact mul_le_mul_of_nonneg_left (l g x) (abs_nonneg c)
  · simpa using m.le_smul (g := -g) (h := |g|) (fun x => neg_le_abs (g x)) x

theorem harnack (F : Finset C(Ω.X, ℝ)) (p : 0 < ε) :
    ∃ P, Ω.Mean univ P ∧ (∀ h ∈ F, ‖P • h - h‖ ≤ ε) ∧ ∀ ν, Ω.Mean univ ν → ρ.Diffuse ν → Ω.HarnackEstimate (ν * P) := by
  obtain ⟨P, m, near, K, k, H⟩ := ρ.absorb F p
  refine ⟨P, m, near, fun ν m D B₁ b₁ => ?_⟩
  borelize G
  obtain ⟨B₀, o, b₀⟩ := Ω.exists_bounded
  obtain ⟨n, nle, nn⟩ := m.exists_seminorm
  have cont (N : Seminorm ℝ C(Ω.X, ℝ)) (l : ∀ g, N g ≤ 2 * ‖g‖) (g r) : IsClosed (N.closedBall g r) := by
    have := N.continuous_of_continuousAt_zero (by simpa [ContinuousAt] using squeeze_zero (apply_nonneg N) l (by simpa using tendsto_norm_zero.const_mul (2 : ℝ)))
    exact isClosed_le (by fun_prop) continuous_const
  let s (b : ↥(B₀ ∪ B₁)) := n.comp ((Ω.T b).1.toLinearMap - .id)
  have s2 (g b) : s b g ≤ 2 * ‖g‖ := (nn _).2.trans ((norm_sub_le (Ω.T b • g) g).trans (by linarith [(mean_T b.2).norm_le g]))
  have bd : BddAbove (range s) := ⟨(2 : NNReal) • normSeminorm ℝ _, forall_mem_range.2 fun b g => s2 g b⟩
  have : Nonempty ↥(B₀ ∪ B₁) := ⟨0, .inl (mem_of_mem_nhds o)⟩
  obtain ⟨N, Nle⟩ : ∃ N : Seminorm ℝ C(Ω.X, ℝ), ∀ g r, N g ≤ r ↔ ∀ b ∈ B₀ ∪ B₁, n (Ω.T b • g - g) ≤ r :=
    ⟨⨆ b, s b, fun g r => by rw [Seminorm.iSup_apply bd, ciSup_le_iff ⟨_, forall_mem_range.2 (s2 g)⟩, Subtype.forall]; rfl⟩
  have N2 (g) := (Nle g _).2 fun b i => s2 g ⟨b, i⟩
  obtain ⟨φ, ψ, a, b, -, δ⟩ := exists_bumps .addHaar (inter_mem k (ρ.near o))
  obtain ⟨C, c⟩ := D _ (b₀.union b₁) _ (δ 8⁻¹ (by simp))
  refine ⟨2 * (2 * C), fun h d D z i => le_trans ?_ ((Nle ..).1 (H N (2 * C) N2 (fun g d r D l => ?_) h d D) z (.inr i))⟩
  · rw [show (1 - Ω.T z) * (ν * P) = ν * (P - Ω.T z * P) by ring, mul_smul, sub_smul, mul_smul, map_sub_rev n]
    exact (nn _).1
  have av {K κ U} {f : G → C(Ω.X, ℝ)} (a : IsBump .addHaar U κ) (t : Continuous f) (c : IsClosed K) (v : Convex ℝ K) (h : ∀ y ∈ U, f y ∈ K) :
      ∫ y, κ y • f y ∂.addHaar ∈ K := integral_smul_mem c v a.nonneg a.total (a.integrable t) fun y n => h y (a.mem y n)
  have r1 := av a (ρ.continuous_smul g) (cont N N2 g r) (N.convex_closedBall ..) fun y i => l y i.1
  have r2 := (Nle ..).2 fun z i => (nle ..).2 <| c _ ((8⁻¹ : ℝ) • ∫ y, ψ y • |ρ.T y • g - g| ∂.addHaar) d (8⁻¹ * N g)
    (av (K := {h | Ω.W.Deg h d}) a (ρ.continuous_smul g) isClosed_deg convex_deg fun y _ => deg_mean D (ρ.mean y))
    (fun u e => ρ.abs_integral_sub (integrable_of_integral_eq_one a.total) b e g)
    (fun x => by
      rw [smul_comm]
      refine mul_le_mul_of_nonneg_left (av (K := {f | (ν • f) x ≤ N g}) b (ρ.continuous_abs g) (isClosed_le (by fun_prop) (by fun_prop))
        (convex_halfSpace_le (ContinuousMap.evalCLM ℝ x ∘L ν.1).isLinear _) fun y i => (nle ..).1 ?_ x) (by simp)
      exact Mean.smul_mem i.2 (cont n (fun g => by linarith [(nn g).2, norm_nonneg g]) g _) (n.convex_closedBall ..)
        fun a j => (Nle ..).1 le_rfl a (.inl j)) z i
  linarith [(le_map_add_map_sub N g _).trans (add_le_add r2 ((map_sub_rev N ..).trans_le r1))]

end Grand.Laplace.Stage.Rep
