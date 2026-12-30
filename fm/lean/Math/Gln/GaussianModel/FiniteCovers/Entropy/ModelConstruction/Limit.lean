import Gln.GaussianModel.FiniteCovers.Entropy.ModelConstruction.ApproximateModel
import Gln.GaussianModel.Foundations.Motives.Readings.Gluing
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Set Filter Topology MeasureTheory ProbabilityTheory
open GaussianFoundations.Motives.Boxes (gauss4 gauss4_nonneg lintegral_gauss4)
open scoped BoundedContinuousFunction

variable {L : Lin} [World L] {α : Type}

variable (L) in
def allConstants₂ : Constants L := ⟨Neutral, ⟨⟨closed_neutral, fun g => (neutral_perm g).2⟩, World.exists_packing⟩, id⟩

instance : Countable Gates := by
  choose T h using fun γ : Gates => γ.2
  refine Injective.countable (β := Σ T, States T → States T) (f := fun γ : Gates => ⟨T γ, fun z => (T γ).restrict (γ.1 (padded _ z))⟩) fun γ δ e => ?_
  have a := h γ; have b := h δ
  dsimp only at e; generalize T γ = S at *; generalize T δ = S' at *
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  refine Subtype.ext (Equiv.ext fun s => funext fun r => ?_)
  by_cases m : r ∈ S
  · rw [← a.reads (fun _ => padded_restrict s) r m, ← b.reads (fun _ => padded_restrict s) r m]; exact congrFun₂ e.eq _ ⟨r, m⟩
  · rw [a.writes s r m, b.writes s r m]

namespace Build
variable {𝒰 : Ultrafilter ℕ} {Λ : SubspaceLimitRule 𝒰 L L} {y z : ℕ → L.SubspaceFlag} {v w : L.SubspaceFlag} {η : ℕ → ℝ}

theorem tendsto_bounded (h : Λ.Tends y v) (f : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ x, f x ∂(y n).law) 𝒰 (𝓝 (∫ x, f x ∂v.law)) :=
  h.integral f.continuous ‖f‖ fun x => (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (by simp) (by simp [sq_nonneg]))

theorem free_of_tends (h : Λ.Tends y v) (k : Λ.Tends z w) (e : ∀ᶠ n in 𝒰, Free (y n) (z n)) : Free v w := by
  refine Measure.eq_prod_of_integral_mul_boundedContinuousFunction fun f g => tendsto_nhds_unique_of_eventuallyEq
    (h.integral_joint k (by fun_prop) (‖f‖ * ‖g‖) fun p => ?_) ((tendsto_bounded h f).mul (tendsto_bounded k g)) (e.mono fun n e => ?_)
  · exact (norm_mul_le_of_le (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  · dsimp only; rw [e]; exact integral_prod_mul ..

theorem continuous_gaussian (f : ℝ →ᵇ ℝ) : Continuous fun v : ℝ => ∫ x, f x ∂gaussianReal 0 v.toNNReal := by
  have e (v : ℝ) : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [Real.sq_sqrt']
  simp only [e, fun v : ℝ => integral_map (μ := gaussianReal 0 1) (measurable_const_mul √v).aemeasurable f.continuous.aestronglyMeasurable]
  exact continuous_of_dominated (fun _ => by fun_prop) (fun _ => .of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _) (.of_forall fun _ => by fun_prop)

theorem eventually_normal (t : Tendsto η 𝒰 (𝓝 0)) {c : ℝ} (h : ∀ᶠ n in 𝒰, Normal (η n) c (y n)) :
    ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ w, Λ.Tends y w ∧ w.In (Neutral ·) ∧ w.law = gaussianReal 0 c.toNNReal := by
  obtain ⟨a, e⟩ := (h.mono fun _ h => h.law).choice
  have lim : Tendsto a 𝒰 (𝓝 c) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (e.mono fun _ h => h.1) (by simpa using (t.pow 2).const_mul 2))
  have U : UnifSq 𝒰 y := by
    have i (v : NNReal) : Integrable (· ^ 4 : ℝ → ℝ) (gaussianReal 0 v) := integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) 4
    refine .of_fourth (C := (c + 1).toNNReal ^ 2 * gauss4) ?_
    filter_upwards [e, lim.eventually_le_const (lt_add_one c)] with n e l
    have := gauss4_nonneg
    rw [e.2, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) (i _).1, lintegral_gauss4, ENNReal.toReal_ofReal (by positivity)]
    exact ⟨i _, by gcongr⟩
  filter_upwards [SubspaceLimitRule.eventually_tends (.of_height_le U (C := 0) (h.mono fun _ h => by simpa using height_eq_zero.2 h.neutral))] with Λ k
  exact ⟨_, k, k.neutral (h.mono fun _ h => h.neutral), ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_bounded k f) (((continuous_gaussian f).tendsto c).comp lim) (e.mono fun _ e => by simp [e.2])⟩

def fibres {Ω : Type} (k : Ω → α) (x : Ω) : Set Ω := k ⁻¹' {k x}

@[simp] theorem fibres_eq_iff {Ω : Type} (k : Ω → α) (x y) : fibres k x = fibres k y ↔ k x = k y := ⟨fun e => e.subset rfl, fun e => by simp [fibres, e]⟩

theorem shows_fibres (S) (k : _ → α) : shows S (fibres k) = shows S k := Setoid.ext (by simp [shows_iff])
theorem hides_fibres (S) (k : _ → α) : hides S (fibres k) = hides S k := Setoid.ext (by simp [hides_iff, -Prod.forall])

theorem _root_.FiniteCoverTheory.Entropy.exists_gauss_allConstants₂ [HasCopies L] [HasReadings L] (u : Reg × ℕ ↪ Site) : ∃ G : Gauss (allConstants₂ L), G.site = u := by
  let 𝒰 := hyperfilter ℕ
  obtain ⟨T, t⟩ := exists_seq_tendsto (atTop : Filter (Finset Reg))
  have big S : ∀ᶠ n in 𝒰, S ⊆ T n := Nat.hyperfilter_le_atTop (t.eventually_ge_atTop S)
  have acts (γ : Gates) : ∀ᶠ n in 𝒰, ActsOn (T n) γ.1 := let ⟨S, h⟩ := γ.2; (big S).mono fun _ l => h.mono (Finset.coe_subset.2 l)
  obtain ⟨η, -, pos, small⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  replace small : Tendsto η 𝒰 _ := small.mono_left Nat.hyperfilter_le_atTop
  have G n := (nonempty_rough (L := L) u (T n) (pos n)).some
  let Is (Λ : SubspaceLimitRule 𝒰 L L) b E w := ∃ y : ℕ → L.SubspaceFlag, (∀ᶠ n in 𝒰, (G n).Near b E (y n)) ∧ Λ.Tends y w
  have close {Λ : SubspaceLimitRule 𝒰 L L} {y z : ℕ → L.SubspaceFlag} {w} (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, d2 (y n) (z n) ≤ 4 * η n) : Λ.Tends z w :=
    .of_near fun ε p => ⟨y, w, h, by filter_upwards [e, small.eventually_le_const (show 0 < ε / 4 by positivity)] with n a b; linarith, by simpa using p.le⟩
  have tends {Λ b E w} {z : ℕ → L.SubspaceFlag} (h : Is Λ b E w) (e : ∀ᶠ n in 𝒰, (G n).Near b E (z n)) : Λ.Tends z w :=
    let ⟨y, a, h⟩ := h; close h ((a.and e).mono fun n k => (G n).near k.1 k.2)
  have ex {b E c U} (h : ∀ᶠ n in 𝒰, ∃ y, (G n).Near b E y ∧ Normal (η n) c y ∧ y.In (On U ·)) : ∀ᶠ Λ in limiterFilter 𝒰 L,
      let w := Classical.epsilon (Is Λ b E); Is Λ b E w ∧ w.In (On U ·) ∧ w.In (Neutral ·) ∧ w.law = gaussianReal 0 c.toNNReal := by
    obtain ⟨y, h⟩ := h.choice
    simp only [eventually_and] at h
    filter_upwards [eventually_normal small h.2.1] with Λ ⟨w, k, rest⟩
    have i : Is Λ b E _ := Classical.epsilon_spec ⟨w, y, h.1, k⟩
    exact ⟨i, by rw [(tends i h.1).unique k]; exact ⟨k.on h.2.2, rest⟩⟩
  have part S (k k' : States S → Set (States S)) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ w : L.SubspaceFlag, w.In (Neutral ·) ∧ w.In (On (range u) ·) ∧
      w.law = gaussianReal 0 (given k k').toNNReal ∧ ∀ a b c, Is Λ true (shows S k) a → Is Λ true (shows S k') b →
        Is Λ true (shows S fun x => (k x, k' x)) c → Free w b ∧ w + b = c ∧ d2 w a ≤ √(info k k') := by
    obtain ⟨y, h⟩ := ((big S).mono fun n => (G n).part k k').choice
    obtain ⟨z, h⟩ := h.choice
    simp only [eventually_and] at h
    obtain ⟨p, q, n, o, free, near⟩ := h
    filter_upwards [eventually_normal small n] with Λ ⟨w, t, n, law⟩
    refine ⟨w, n, t.on o, law, fun _ _ _ ⟨x, e, a⟩ b c => ⟨free_of_tends t (tends b p) free, (t.add (tends b p)).unique (tends c q), ?_⟩⟩
    simpa using le_of_tendsto_of_tendsto (t.d2 a) ((small.const_mul 4).const_add √(info k k')) ((near.and e).mono fun n h => h.1 _ h.2)
  obtain ⟨Λ, A, B, P, Γ⟩ :=
    ((eventually_countable_forall.2 fun S => eventually_all.2 fun k : States S → Set (States S) => ex ((big S).mono fun n => (G n).exists_flag k)).and <|
    (eventually_countable_forall.2 fun S => eventually_all.2 fun k : States S → Set (States S) => ex ((big S).mono fun n => (G n).exists_neg k)).and <|
    (eventually_countable_forall.2 fun S => eventually_all.2 fun k => eventually_all.2 (part S k)).and <|
    eventually_countable_forall.2 fun γ => SubspaceLimitRule.eventually_aut fun n => (G n).gate γ).exists
  choose σ Γ using Γ
  let F b E := Classical.epsilon (Is Λ b E)
  replace A {α : Type} S (k : _ → α) := let w := F true (shows S k)
    show Is Λ true (shows S k) w ∧ w.In (On (u '' (Prod.fst ⁻¹' S)) ·) ∧ w.In (Neutral ·) ∧ w.law = gaussianReal 0 (ent k).toNNReal by
      have := A S (fibres k); rwa [shows_fibres, ent_congr (fibres_eq_iff k)] at this
  replace B {α : Type} S (k : _ → α) := let w := F false (hides S k)
    show Is Λ false (hides S k) w ∧ w.In (On (u '' (Prod.fst ⁻¹' S)) ·) ∧ w.In (Neutral ·) ∧ w.law = gaussianReal 0 (given id k).toNNReal by
      have := B S (fibres k); rwa [hides_fibres, given_congr (k' := id) (fun _ _ _ => .rfl) (fibres_eq_iff k)] at this
  have move {b E w} (h : Is Λ b E w) γ : σ γ • w = F b (E.comap γ.1.symm) := by
    obtain ⟨y, e, h⟩ := h
    have e := (e.and (acts γ)).mono fun n h => (G n).move h.2 h.1
    exact (h.aut (Γ γ)).unique (tends (Classical.epsilon_spec (p := Is Λ b _) ⟨_, _, e, h.aut (Γ γ)⟩) e)
  refine ⟨{
    site := u, flag := F true, neg := F false
    gate := .mk' σ fun γ δ => Subtype.ext <| Units.ext <| Lin.Map.graph_injective <| (Γ _).unique <| (SubspaceLimitRule.to_comp (Γ γ) (Γ δ)).congr <|
      ((acts γ).and (acts δ)).mono fun n h => by rw [(G n).gate_mul h.1 h.2]; rfl
    const_flag S k := (A S k).2.2.1, const_neg S k := (B S k).2.2.1, const_gate γ := (σ γ).2.1
    on_flag S k := (A S k).2.1, on_neg S k := (B S k).2.1, on_gate {S γ} h := (Γ γ).on ((big S).mono fun n l => (G n).on_gate l h)
    gate_flag γ S k := move (A S k).1 γ, gate_smul_neg γ S k := move (B S k).1 γ, law_flag S k := (A S k).2.2.2, law_neg S k := (B S k).2.2.2
    flag_add_neg S k := ?_, joint_neg S k k' f := ?_, part S k k' := ?_ }, rfl⟩
  · obtain ⟨y, h⟩ := ((big S).mono fun n => (G n).add k).choice
    obtain ⟨z, h⟩ := h.choice
    simp only [eventually_and] at h
    obtain ⟨x, e, t⟩ := (A S k).1
    exact ((close t (z := y) ((h.2.2.and e).mono fun n h => (d2_comm ..).trans_le (h.1 _ h.2))).add (tends (B S _).1 h.1)).unique (tends (B S k).1 h.2.1)
  · obtain ⟨y, h⟩ := ((big S).mono fun n => (G n).free f).choice
    obtain ⟨z, h⟩ := h.choice
    simp only [eventually_and] at h
    exact free_of_tends (tends (A S k).1 h.1) (tends (B S k').1 h.2.1) h.2.2
  · obtain ⟨w, n, o, law, h⟩ := P S (fibres k) (fibres k')
    have e : given (fibres k) (fibres k') = given k k' := given_congr (by simp) (by simp)
    rw [shows_fibres, shows_fibres, info, e, ent_congr (fibres_eq_iff k),
      show (shows S fun x => (fibres k x, fibres k' x)) = shows S fun x => (k x, k' x) from Setoid.ext (by simp [shows_iff])] at h
    exact ⟨w, n, o, e ▸ law, h _ _ _ (A S k).1 (A S k').1 (A S _).1⟩

end Build
end FiniteCoverTheory.Entropy
