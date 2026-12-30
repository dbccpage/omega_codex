import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Indicator
import Gln.ForMathlib.Analysis.RealVariable.Supergradient
later_mathlib

open Function Filter Topology Set Discrete CatZeroCone EuclideanCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing Indicator

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ] {u x y : CenteredFamily X Γ}
  {w : CenteredFamily X Δ} [x.IsSelfAbsorbing] [y.IsSelfAbsorbing] [w.IsSelfAbsorbing]
  {e : Indicator X Γ} {g : Δ →+ Γ} {a b c θ ϱ : ℝ≥0}

theorem exists_smul_le_and_le_coneAdd (le : x ≤ ϱ • 1 ∔ θ • 1) :
    ∃ e : Indicator X Γ, θ • e.family ≤ x ∧ x ≤ ϱ • e.family ∔ θ • 1 := by
  let m := x.meet (θ • 1)
  let C := {u | u ≤ u ∧ ⟪u, θ • 1⟫ ≤ ⟪u, m⟫}
  have cone : IsSubcone C :=
    { zero_mem := ⟨zero_le _, by simp⟩
      smul_mem a _ h :=
        ⟨h.1.smul a, by grw [EuclideanCone.inner_smul_left, h.2, EuclideanCone.inner_smul_left]⟩
      coneAdd_mem u h u' h' := ⟨h.1.leAlong_coneAdd h'.1, by
        grw [inner_comm, inner_smul_one_add, inner_comm _ m, ← inner_add_inner_le]
        simpa only [inner_comm u, inner_comm u'] using add_le_add h.2 h'.2⟩ }
  have closed : IsClosed C :=
    (isClosed_leAlong.preimage (continuous_id.prodMk continuous_id)).inter
      (isClosed_le (continuous_id.coneInner continuous_const)
        (continuous_id.coneInner continuous_const))
  let := cone.catZeroCone closed
  have inclusion : IsConeEmbedding (Subtype.val : C → _) := ⟨fun _ _ => rfl⟩
  let s := (inclusion.nearest 1).1
  obtain ⟨self, vanishes⟩ : s ∈ C := (inclusion.nearest 1).2
  have below : s.meet 1 ≤ s := meetAlong_le self
  have meet_mem : s.meet 1 ∈ C :=
    ⟨le_meet below meet_le_right, by linarith [exchange (x := m) meet_le_right below]⟩
  have le_one : s ≤ 1 := le_of_dist_sq_add_le one_le_one (inclusion.dist_sq_add_le 1 ⟨_, meet_mem⟩)
  let e : Indicator X Γ := ⟨s, self, le_one, inclusion.inner_apply_nearest 1⟩
  have high : θ • e.family ≤ m := smul_le_of_inner_le meet_le_right
    (by rwa [← inner_family_one, ← EuclideanCone.inner_smul_right])
  have excess : x.excess θ ≤ ϱ • e.family := le_smul_of_inner_le (excess_le le)
    (inclusion.inner_le_inner_nearest 1 ⟨_, le_self, (inner_excess_smul_one x θ).le⟩)
  exact ⟨e, le_trans high meet_le_left, by grw [← excess, ← le_excess_add]⟩

def step (x : CenteredFamily X Γ) (θ : ℝ≥0) : Indicator X Γ := sSup {e | θ • e.family ≤ x}

theorem step_le_of_le_coneAdd (le : u ≤ ϱ • e.family ∔ a • 1) (lt : a < θ) : u.step θ ≤ e := by
  refine sSup_le fun f (high : θ • f.family ≤ u) => relVal_nonpos_iff.1 ?_
  have outside : θ * (val f - val (f ⊓ e)) ≤ a * (val (f ⊔ e) - val e) := by
    have exchangedPairs := exchange (le_trans high le) (family_mono (le_sup_right : e ≤ f ⊔ e))
    simp only [inner_add_smul_one, EuclideanCone.inner_smul_right, inner_family, inner_family_one,
      inf_idem, inf_comm _ f, inf_sup_self, inf_of_le_right (le_sup_right (a := f))] at exchangedPairs
    linarith
  rw [← relVal, ← relVal_eq_val_sup_sub] at outside
  nlinarith [NNReal.coe_lt_coe.2 lt]

theorem smul_step_le : θ • (x.step θ).family ≤ x := smul_le_of_forall_lt fun a lt => by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  obtain ⟨e, high, off⟩ := exists_smul_le_and_le_coneAdd (le.coneAdd_right (a • 1))
  grw [step_le_of_le_coneAdd off lt, high]

theorem le_smul_step_coneAdd (le : x ≤ ϱ • 1 ∔ θ • 1) : x ≤ ϱ • (x.step θ).family ∔ θ • 1 := by
  obtain ⟨e, high, off⟩ := exists_smul_le_and_le_coneAdd le
  have inside : e ≤ x.step θ := le_sSup high
  grw [← inside, ← off]

theorem step_le_of_le_smul (le : u ≤ ϱ • e.family) (pos : 0 < θ) : u.step θ ≤ e :=
  step_le_of_le_coneAdd (le.coneAdd_right _) pos

theorem step_eq_bot (le : u ≤ ϱ • 1) (lt : ϱ < θ) : u.step θ = ⊥ :=
  bot_unique (step_le_of_le_coneAdd (ϱ := 0) (le.coneAdd_left _) lt)

theorem le_step_iff : e ≤ x.step θ ↔ θ • e.family ≤ x :=
  ⟨fun le => le_trans (smul_le_smul le θ) smul_step_le, fun le => le_sSup le⟩

theorem restrict_le_step_iff : e.restrict g ≤ w.step θ ↔ LeAlong g (θ • e.family) w := by
  rw [le_step_iff, Indicator.restrict, smul_joinAlong, family_bot, EuclideanCone.smul_zero]
  exact restrict_leAlong_iff

theorem LeAlong.step (le : LeAlong g x w) (θ : ℝ≥0) : (x.step θ).restrict g ≤ w.step θ :=
  restrict_le_step_iff.2 (.of_le_left smul_step_le le)

@[gcongr] theorem step_le_step (le : x ≤ y) (ge : b ≤ a) : x.step a ≤ y.step b :=
  le_step_iff.2 (by grw [ge, smul_step_le, le])

theorem step_smul (ne : c ≠ 0) : (c • x).step (c * θ) = x.step θ :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_step_iff, mul_smul]
    exact ⟨fun le => by simpa [ne] using smul_le_smul le c⁻¹, (smul_le_smul · c)⟩

theorem step_meetAlong : (x.meetAlong w g).step θ = x.step θ ⊓ (w.step θ).preimage g :=
  eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, ← gc_restrict_preimage X g, restrict_le_step_iff, le_step_iff, le_step_iff]
    exact ⟨fun le => ⟨le_trans le (meetAlong_le le_self),
      .of_le_left le (meetAlong_leAlong_right le_self)⟩, fun le => le_meetAlong le.1 le.2⟩

theorem inner_meet_sub_mem (le : a ≤ b) : ⟪y, x.meet (b • 1)⟫ - ⟪y, x.meet (a • 1)⟫ ∈
    Icc ((b - a) * ⟪y, (x.step b).family⟫) ((b - a) * ⟪y, (x.step a).family⟫) := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 le
  set m := x.meet ((c + a) • 1)
  have low : m.meet (a • 1) = x.meet (a • 1) := eq_of_le_of_ge
    (le_meet (meetAlong_le meet_le_left) meet_le_right)
    (le_meet (le_meet meet_le_left (by grw [meet_le_right, ← le_add_self])) meet_le_right)
  have bounded : m ≤ c • 1 ∔ a • 1 := smul_coneAdd_smul c a (1 : CenteredFamily X Γ) ▸ meet_le_right
  have upper : m.excess a ≤ c • (x.step a).family := by
    grw [excess_le (le_smul_step_coneAdd bounded), step_le_step meet_le_left le_rfl]
  set f := x.step (c + a)
  have high : (c + a) • f.family ≤ m.excess a ∔ a • 1 :=
    le_trans (le_meet smul_step_le (f.smul_le _)) le_excess_add
  have lower : c • f.family ≤ m.excess a := smul_le_of_inner_le (excess_le bounded) <| by
    simpa [inner_add_smul_one, EuclideanCone.inner_smul_right, inner_family, inner_family_one,
      add_mul] using inner_le_inner (x := f.family) high
  have cut : ⟪y, m⟫ - ⟪y, x.meet (a • 1)⟫ = ⟪y, m.excess a⟫ := by
    rw [inner_eq_inner_meet_add m a, low, add_sub_cancel_left]
  simp only [cut, NNReal.coe_add, add_sub_cancel_right, ← EuclideanCone.inner_smul_right]
  exact ⟨inner_le_inner lower, inner_le_inner upper⟩

theorem inner_eq_integral_step : ⟪y, x⟫ = ∫ a in Ioi (0 : ℝ), ⟪y, (x.step a.toNNReal).family⟫ := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  let φ (a : ℝ) := ⟪y, x.meet (a.toNNReal • 1)⟫
  let g (a : ℝ) := ⟪y, (x.step a.toNNReal).family⟫
  have anti : Antitone g := fun _ _ le =>
    inner_le_inner (step_le_step le_self (Real.toNNReal_mono le))
  calc ⟪y, x⟫ = φ ϱ - φ 0 := by
        simp [φ, meet_eq_left le, EuclideanCone.zero_smul, eq_of_le_of_ge meet_le_right (zero_le _)]
    _ = ∫ a in Ioc (0 : ℝ) ϱ, g a := by
        rw [← intervalIntegral.integral_of_le ϱ.coe_nonneg,
          anti.integral_eq_sub_of_sub_mem ϱ.coe_nonneg fun s hs t _ le => ?_]
        simpa [hs.le, hs.le.trans le] using inner_meet_sub_mem (Real.toNNReal_mono le)
    _ = ∫ a in Ioi (0 : ℝ), g a := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Ioc_subset_Ioi_self fun a mem => ?_).symm
        simp [g, step_eq_bot le (Real.lt_toNNReal_iff_coe_lt.2 (by grind : ↑ϱ < a))]

theorem inner_eq_integral : ⟪x, y⟫ =
    ∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), val (x.step a.toNNReal ⊓ y.step b.toNNReal) := by
  simp only [← inner_family, ← inner_eq_integral_step, inner_comm _ y]

theorem leAlong_of_step (le : ∀ θ > 0, (x.step θ).restrict g ≤ w.step θ) : LeAlong g x w := by
  have mass : ⟪1, x⟫ = ⟪1, x.meetAlong w g⟫ := by
    rw [inner_eq_integral_step, inner_eq_integral_step]
    refine setIntegral_congr_fun measurableSet_Ioi fun a pos => ?_
    simp only [step_meetAlong,
      inf_eq_left.2 ((gc_restrict_preimage X g).le_u (le _ (Real.toNNReal_pos.2 pos)))]
  rw [← eq_of_le_of_inner_one_le (meetAlong_le le_self) mass.le]
  exact meetAlong_leAlong_right le_self

theorem eq_of_step (eq : ∀ θ > 0, x.step θ = y.step θ) : x = y :=
  eq_of_le_of_ge (leAlong_of_step (g := .id Γ) (by simp +contextual [eq]))
    (leAlong_of_step (g := .id Γ) (by simp +contextual [eq]))

theorem tendsto_step : Tendsto x.step (𝓝[<] θ) (𝓝 (x.step θ)) := by
  have eq : x.step θ = ⨅ a : Iio θ, x.step a := eq_of_forall_le_iff fun e => by
    simp only [le_iInf_iff, le_step_iff, Subtype.forall]
    exact ⟨fun high a lt => by grw [lt.out, high], smul_le_of_forall_lt⟩
  rw [eq, ← tendsto_comp_coe_Iio_atTop]
  exact tendsto_atTop_iInf fun _ _ => step_le_step le_self

theorem step_le_of_tendsto {s : ℝ≥0 → Indicator X Γ} (off : ∀ a, u ≤ ϱ • (s a).family ∔ a • 1)
    (lim : Tendsto s (𝓝[<] θ) (𝓝 e)) (pos : 0 < θ) : u.step θ ≤ e :=
  have := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
  ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun a => step_le_of_le_coneAdd (off a))

theorem step_coneAdd_smul_le (pos : 0 < θ) : (x ∔ c • e.family).step θ ≤ x.step θ ⊔ e := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  have off (a) : x ∔ c • e.family ≤ (ϱ + c) • (x.step a ⊔ e).family ∔ a • 1 := by
    rw [← smul_coneAdd_smul, ← add_smul_one_right_comm]
    refine coneAdd_le_coneAdd ?_ (by grw [← le_sup_right])
    grw [← le_sup_left, ← le_smul_step_coneAdd (le.coneAdd_right _)]
  exact step_le_of_tendsto off (tendsto_step.sup_nhds tendsto_const_nhds) pos

theorem step_restrict (pos : 0 < θ) : (x.restrict g).step θ = (x.step θ).restrict g := by
  let s (a) := (x.step a).restrict g
  have le_restrict : LeAlong g x (x.restrict g) := leAlong_joinAlong_left
  have ge : s θ ≤ (x.restrict g).step θ := le_restrict.step θ
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  have off (a) : x.restrict g ≤ ϱ • (s a).family ∔ a • 1 := by
    have off_step : x ≤ ϱ • (x.step a).family ∔ a • 1 := le_smul_step_coneAdd (le.coneAdd_right _)
    have along : LeAlong g (ϱ • (x.step a).family ∔ a • 1) (ϱ • (s a).family ∔ a • 1) :=
      (leAlong_joinAlong_left.smul ϱ).leAlong_coneAdd (leAlong_smul_one le_self g)
    exact restrict_leAlong_iff.2 (.of_le_left off_step along)
  have lim : Tendsto s (𝓝[<] θ) (𝓝 (s θ)) := (continuous_restrict.tendsto _).comp tendsto_step
  exact le_antisymm (step_le_of_tendsto off lim pos) ge

theorem exists_step_eq {s : ℝ≥0 → Indicator X Γ} (anti : Antitone s)
    (left : ∀ θ > 0, Tendsto (val ∘ s) (𝓝[<] θ) (𝓝 (val (s θ)))) (bot : s ϱ = ⊥) :
    ∃ (x : CenteredFamily X Γ) (_ : x.IsSelfAbsorbing), ∀ θ > 0, x.step θ = s θ := by
  have bound (a) : ϱ • (s a).family ∔ a • 1 ∈ upperBounds (range fun θ => θ • (s θ).family) := by
    refine forall_mem_range.2 fun θ => ?_
    obtain le | le := le_total θ a
    · grw [le, (s θ).le_one, ← le_coneAdd_self]
    obtain le' | le' := le_total θ ϱ
    · grw [le', anti le, ← le_self_coneAdd]
    · simp [le_bot_iff.1 ((anti le').trans_eq bot), EuclideanCone.smul_zero, zero_le]
  obtain ⟨x, ⟨_, above⟩, least⟩ := exists_isLeast_mem_upperBounds (bound 0)
  refine ⟨x, ‹_›, fun θ pos => ?_⟩
  have lower : s θ ≤ x.step θ := le_step_iff.2 (above ⟨θ, rfl⟩)
  have upper (a) (lt : a < θ) : x.step θ ≤ s a :=
    step_le_of_le_coneAdd (least ⟨inferInstance, bound a⟩) lt
  have := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
  have mass : val (x.step θ) ≤ val (s θ) :=
    ge_of_tendsto (left θ pos) (eventually_nhdsWithin_of_forall fun a lt => val_mono (upper a lt))
  exact (eq_of_le_of_val_le lower mass).symm

end ModP.CenteredFamily
