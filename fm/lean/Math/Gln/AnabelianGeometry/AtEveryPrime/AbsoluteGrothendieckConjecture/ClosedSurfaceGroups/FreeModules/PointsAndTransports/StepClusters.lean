import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepClusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.ClassStabiliser


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem st_cont_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) : Continuous z.β := by
  have h : z.β = fun a => ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := funext (hC X M z).2.2.1
  rw [h]
  exact continuous_finsetSum _ fun i _ => (z.G.zp_cont.comp (continuous_apply i)).mul continuous_const

theorem st_cl_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) (hx : z.RepresentsMarkedClass x) : z.RepresentsMarkedClass y := by
  unfold PtAtEveryPrime.RepresentsMarkedClass
  rw [(((hC X M z).2.2.2.2.2.2.1 x).2.2.2.1 y h).1]
  exact hx

theorem st_gap_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {x y : z.G.CC} (h : ¬ Eqv z.β x y) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ a, μ < ‖x + z.β a - y‖ := by
  obtain ⟨a0, -, h0⟩ := (isCompact_univ (X := M.B)).exists_isMinOn Set.univ_nonempty
    (f := fun a => ‖x + z.β a - y‖) ((continuous_const.add (st_cont_atEveryPrime hC z)).sub continuous_const).norm.continuousOn
  have hp : 0 < ‖x + z.β a0 - y‖ := norm_pos_iff.mpr fun e => h ⟨a0, (sub_eq_zero.mp e).symm⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with μ hμ a
  exact lt_of_lt_of_le hμ (h0 (Set.mem_univ a))

theorem st_sep_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (k : ℕ) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), z.Sep k μ := by
  classical
  obtain ⟨-, ⟨c, hc, hc'⟩, -, ⟨XX, hX⟩, -⟩ := hC X M z
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ x ∈ XX, ∀ y ∈ XX, ¬ Eqv z.β x y → ∀ a, μ < ‖x + z.β a - y‖ := by
    refine (eventually_all_finset XX).mpr fun x _ => (eventually_all_finset XX).mpr fun y _ => ?_
    by_cases h : Eqv z.β x y
    · exact Eventually.of_forall fun μ h' => absurd h h'
    · exact (st_gap_atEveryPrime hC z h).mono fun μ h' _ => h'
  have h2 : (0 : ℝ) < c * (p : ℝ) ^ (-(k : ℤ)) := by positivity
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h2)] with μ hμ hμ' κ κ' hκ hκ' hd
  obtain ⟨x, hx, a, rfl⟩ := hX.2.2 κ hκ
  obtain ⟨y, hy, b, rfl⟩ := hX.2.2 κ' hκ'
  by_cases h : Eqv z.β x y
  · obtain rfl := hX.2.1 x hx y hy h
    have h3 : ‖a - b‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      refine le_of_mul_le_mul_left ((hc' _).trans ?_) hc
      rw [et_sub_atEveryPrime]
      rw [add_sub_add_left_eq_sub] at hd
      exact hd.trans (le_of_lt hμ')
    have h4 : ∀ i, ∃ t : ℤ_[p], (b - a) i = (p : ℤ_[p]) ^ k * t := fun i => by
      show (p : ℤ_[p]) ^ k ∣ _
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact (norm_le_pi_norm _ i).trans (by rwa [norm_sub_rev])
    choose t ht using h4
    have h5 : (p : ℤ_[p]) ^ k • t = b - a := funext fun i => (ht i).symm
    exact ⟨t, by rw [h5, et_sub_atEveryPrime]; ring⟩
  · have := hμ x hx y hy h (a - b)
    rw [et_sub_atEveryPrime] at this
    exact absurd (this.trans_le (le_of_eq_of_le (congrArg norm (by ring)) hd)) (lt_irrefl _)

theorem st_sep_mono_atEveryPrime {z : PtAtEveryPrime M} {k : ℕ} {μ μ' : ℝ} (h : z.Sep k μ) (h' : μ' ≤ μ) : z.Sep k μ' :=
  fun κ κ' h1 h2 h3 => h κ κ' h1 h2 (h3.trans h')

theorem st_near_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (x' : z'.G.CC) {κ1 : z.G.CC}
    (h1 : z.RepresentsMarkedClass κ1) : ∃ κ, s.Near x' κ := by
  classical
  obtain ⟨XX, hX⟩ := (hC X M z).2.2.2.1
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have h2 : ∀ x : z.G.CC, ∃ a0 : M.B, ∀ a, ‖x' - s.φ (x + z.β a0)‖ ≤ ‖x' - s.φ (x + z.β a)‖ := fun x => by
    obtain ⟨a0, -, h0⟩ := (isCompact_univ (X := M.B)).exists_isMinOn Set.univ_nonempty
      (f := fun a => ‖x' - s.φ (x + z.β a)‖)
      (continuous_const.sub (hφ.comp (continuous_const.add (st_cont_atEveryPrime hC z)))).norm.continuousOn
    exact ⟨a0, fun a => h0 (Set.mem_univ a)⟩
  choose f hf using h2
  obtain ⟨x1, hx1, -⟩ := hX.2.2 κ1 h1
  obtain ⟨x, hx, hm⟩ := XX.exists_min_image (fun x => ‖x' - s.φ (x + z.β (f x))‖) ⟨x1, hx1⟩
  refine ⟨x + z.β (f x), st_cl_atEveryPrime hC z ⟨_, rfl⟩ (hX.1 x hx), fun κ' hκ' => ?_⟩
  obtain ⟨y, hy, a, rfl⟩ := hX.2.2 κ' hκ'
  exact (hm y hy).trans (hf y a)

theorem st_small_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ N in atTop, ∀ l, l ∉ Set.range s.ι → ∀ i, ‖(s.pt N).c l i‖ ≤ μ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← z.G.io_norm, map_natCast, z.G.norm_p]
    exact inv_lt_one_of_one_lt₀ hp
  refine eventually_all.mpr fun l => ?_
  by_cases hl : l ∈ Set.range s.ι
  · exact Eventually.of_forall fun N h => absurd hl h
  have : ∀ᶠ N in atTop, ∀ i, ‖(p : ℂ_[p])‖ ^ N * ‖z'.c l i‖ ≤ μ := eventually_all.mpr fun i => by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hn).mul_const ‖z'.c l i‖
    rw [zero_mul] at h
    exact h.eventually (ge_mem_nhds hμ)
  filter_upwards [this] with N hN _ i
  have e : (s.pt N).c l i = (p : ℂ_[p]) ^ N * z'.c l i := by
    simp only [PtAtEveryPrime.scale, if_neg hl, Pi.smul_apply, smul_eq_mul]
  rw [e, norm_mul, norm_pow]
  exact hN i

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ : ℝ}

theorem st_nr_atEveryPrime (hμ : 0 ≤ μ) (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) {y x x2 : z'.G.CC}
    (h : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x) (h' : Eqv z'.β x x2) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x2 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, rfl⟩ := h'
  refine ⟨a + b, ?_⟩
  have e : x + z'.β b - y - s.φ (z.β (s.π (a + b))) =
      (x - y - s.φ (z.β (s.π a))) + (z'.β b - s.φ (z.β (s.π b))) := by
    rw [map_add, et_add_atEveryPrime, map_add]; ring
  show ‖x + z'.β b - y - s.φ (z.β (s.π (a + b)))‖ ≤ μ
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (et_diff_atEveryPrime s hμ hl b))

theorem mem_range_step_iff_pow_smul_atEveryPrime (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) (y : z.G.CC) :
    (∃ a', y = z.β (s.π a')) ↔ ∃ a : M.B, y = z.β ((p : ℤ_[p]) ^ s.k • a) := by
  rw [hr]
  constructor
  · rintro ⟨a, ha, rfl⟩
    choose t ht using ha
    exact ⟨t, congrArg z.β (funext fun i => by simpa using ht i)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, fun i => ⟨a i, by simp⟩, rfl⟩

theorem step_cluster_iff_near_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x' : z'.G.CC}
    (hx' : ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) {κ : z.G.CC} (hκ : z.RepresentsMarkedClass κ) :
    s.Clu x' κ ↔ IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) x' := by
  obtain ⟨κ1, h1, h1'⟩ := hx'
  constructor
  · rintro ⟨κ0, a, h0, rfl⟩
    obtain ⟨a', ha'⟩ := (mem_range_step_iff_pow_smul_atEveryPrime s hr _).mpr ⟨a, rfl⟩
    refine ⟨-a', le_trans (le_of_eq (congrArg norm ?_)) ((h0.2 κ1 h1.1).trans h1')⟩
    simp only [map_neg, et_neg_atEveryPrime, map_add, ha']
    ring
  · rintro ⟨a', ha'⟩
    have h2 : ‖κ1 - (κ + z.β (s.π a'))‖ ≤ μ := by
      have e : s.φ (κ1 - (κ + z.β (s.π a'))) = (x' - s.φ κ - s.φ (z.β (s.π a'))) + -(x' - s.φ κ1) := by
        rw [map_sub, map_add]; ring
      rw [← s.φ_norm, e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    obtain ⟨b, hb⟩ := hs κ1 _ h1.1 (st_cl_atEveryPrime hC z ⟨_, rfl⟩ hκ) h2
    obtain ⟨a, ha⟩ := (mem_range_step_iff_pow_smul_atEveryPrime s hr _).mp ⟨a', rfl⟩
    refine ⟨κ1, b - a, h1, ?_⟩
    rw [smul_sub, et_sub_atEveryPrime, ← ha, ← add_sub_assoc, ← hb]
    ring

theorem near_step_iff_equivalent_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x κ : z.G.CC} (hx : z.RepresentsMarkedClass x)
    (hκ : z.RepresentsMarkedClass κ) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) (s.φ x) ↔ Eqv (fun a => z.β (s.π a)) x κ := by
  constructor
  · rintro ⟨a, ha⟩
    have h2 : ‖x + z.β (s.π (-a)) - κ‖ ≤ μ := by
      rw [← s.φ_norm]
      refine le_trans (le_of_eq (congrArg norm ?_)) ha
      simp only [map_neg, et_neg_atEveryPrime, map_add, map_sub]
      ring
    obtain ⟨b, hb⟩ := hs _ κ (st_cl_atEveryPrime hC z ⟨_, rfl⟩ hx) hκ h2
    obtain ⟨a', ha'⟩ := (mem_range_step_iff_pow_smul_atEveryPrime s hr _).mpr ⟨b, rfl⟩
    exact ⟨-a + a', by rw [hb, ha']; simp only [map_add, et_add_atEveryPrime]; ring⟩
  · rintro ⟨a, rfl⟩
    refine ⟨-a, le_trans (le_of_eq ?_) hμ⟩
    simp [et_neg_atEveryPrime]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

end
