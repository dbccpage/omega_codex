import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.IntegralFlags
import Gln.GaussianModel.FiniteCovers.Shadows.Products.Main
import Gln.GaussianModel.FiniteCovers.ApproximateModules.Main
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations _root_.GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Finset Filter Topology
variable {F 𝕜 : Lin} {a b : ℕ} {S T A : Set Site} {s c ε : ℝ}

theorem exists_move_into (a : A.Countable) (t : ¬T.Countable) : ∃ g : Equiv.Perm Site, (∀ s ∈ T ∩ A, g s = s) ∧ g '' A ⊆ T := by
  classical
  have := a.to_subtype
  have : Infinite ↑(T \ A) := Set.Infinite.to_subtype fun f => t ((f.countable.union a).mono (by simp))
  obtain ⟨u⟩ : Nonempty (A ↪ ↑(T \ A)) := (nonempty_embedding_nat A).map (·.trans (Infinite.natEmbedding _))
  obtain ⟨g, e⟩ := Site.exists_perm (u := fun x : A => x.1) (v := fun x => if x.1 ∈ T then x.1 else (u x).1) fun x y => by
    have := (u x).2; have := (u y).2; have := u.apply_eq_iff_eq x y; grind
  exact ⟨g, fun s m => by simpa [m.1] using e ⟨s, m.2⟩, Set.image_subset_iff.2 fun s m => by have := e ⟨s, m⟩; have := (u ⟨s, m⟩).2; grind⟩

theorem exists_split (s : S.Countable) (t : T.Countable) (d : Disjoint S T) : ∃ A, S ⊆ A ∧ T ⊆ Aᶜ ∧ ¬A.Countable ∧ ¬Aᶜ.Countable := by
  obtain ⟨H, p, q⟩ : ∃ H : Set Site, ¬H.Countable ∧ ¬Hᶜ.Countable :=
    show ∃ H : Set ℝ, ¬H.Countable ∧ ¬Hᶜ.Countable from ⟨.Ioi 0, by constructor <;> exact fun c => by simpa using c.measure_zero MeasureTheory.volume⟩
  exact ⟨S ∪ H \ T, by grind, by grind, fun c => p ((c.union t).mono (by grind)), fun c => q ((c.union s).mono (by grind))⟩

def Flat [Sited F] (S : Set Site) (Y : F.Sub Unit) (s : ℝ) : Prop := ∀ X, On S X → rk (Y ⊓ X) ≤ rk Y * rk X + s

theorem Flat.extend [Tensor F] [Complete F] {Y : F.Sub Unit} (h : Flat S Y s) (o : On T Y) (l : A ∩ T ⊆ S) : Flat A Y s := fun X x => by
  have i := Shadow.lawSupportedIn_ind Y
  have k := (isShadow_shadow i A).max (rk Y) x
  have := h _ (On.mono (shadow_on_inter i (U := T) (fun t => by rw [ind_apply]; split_ifs <;> simp [o]) A (rk Y)) l)
  simp only [meanOn_ind] at k; linarith

def spread [Ranked F] (a b : ℕ) (N M : ℕ → F.Sub Unit) (Y : F.Sub Unit) : ℝ :=
  (1 - rk Y) * score a N ⊤ + score b M ⊤ - ∑ u ∈ Icc 1 (a + b), exc (sumStep a b N M u) Y

theorem score_cumulativeSteps_le [Ranked F] {N N' : ℕ → F.Sub Unit} (h : ∀ j ≤ a, dist (N j) (N' j) ≤ ε) (X) :
    score a (cumulativeSteps a N) X ≤ score a (cumulativeSteps a N') X + a * (a * ε) := functional_le_add_error (fun j _ => dist_cumulativeSteps h j) X

theorem exists_spread_le (a b : ℕ) : ∃ C : ℝ, ∀ {F : Lin} [Ranked F] {N N' M M' : ℕ → F.Sub Unit} {ε}, (∀ j ≤ a, dist (N j) (N' j) ≤ ε) →
    (∀ j ≤ b, dist (M j) (M' j) ≤ ε) → ∀ Y, spread a b (cumulativeSteps a N) (cumulativeSteps b M) Y ≤ spread a b (cumulativeSteps a N') (cumulativeSteps b M') Y + C * ε := by
  refine ⟨a * a + b * b + (a + b) * ((a + 1) * (b + 1) * (a + b)), fun {F _ N N' M M' ε} h k Y => ?_⟩
  have p := dist_nonneg.trans (h 0 a.zero_le)
  have e u : exc (sumStep a b (cumulativeSteps a N') (cumulativeSteps b M') u) Y ≤ (a + 1) * (b + 1) * (a * ε + b * ε) + exc (sumStep a b (cumulativeSteps a N) (cumulativeSteps b M) u) Y := by
    refine (excess_triangle₄ ..).trans (add_le_add_left ?_ _)
    grw [excess_le_dist₂, dist_comm, sumStep, sumStep, dist_finsetSup fun _ _ => (dist_inf_inf ..).trans (add_le_add (dist_cumulativeSteps h _) (dist_cumulativeSteps k _)), card_filter_le]; simp
  have e := sum_le_sum (s := Icc 1 (a + b)) fun u _ => e u
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add] at e
  have : 0 ≤ rk Y * (a * (a * ε)) := mul_nonneg (rk_nonneg Y) (by positivity)
  unfold spread; linarith [score_cumulativeSteps_le k ⊤, mul_le_mul_of_nonneg_left (score_cumulativeSteps_le h ⊤) (sub_nonneg.2 (rk_le_one Y))]

@[simp] theorem spread_emb {K : Lin} [Ranked F] [Ranked K] (f : Emb F K) (a b N M Y) : spread a b (fun j => f (N j)) (fun j => f (M j)) (f Y) = spread a b N M Y := by
  simp [spread, sumStep, score, ← f.excess_hom_eq]

theorem meanOn_mul [Ranked F] (p : 0 ≤ c) (y : RankOneConstantFlag F) (X) : (c • y).meanOn X = c * y.meanOn X := by simp only [← pair_ind, pair_smul_left, p]

theorem score_le_meanOn_and_meanOn_le [Ranked F] {y : RankOneConstantFlag F} (top : y 0 = ⊤) (n : ℕ) (X) :
    score n (y ·) X ≤ y.meanOn X ∧ (y (n + 1) = ⊥ → y.meanOn X ≤ score n (y ·) X + rk X) := by
  simpa [score] using sum_steps_le (f := (rk <| · ⊓ X)) (by simpa using y.integrates_meanOn X) (fun _ _ l => rk_mono (inf_le_inf_right _ l)) (by simp) top n

theorem steps_smul [Ranked F] {y : RankOneConstantFlag F} {T : ℝ} (h : y.LawSupportedIn (.Icc 0 T)) (p : 0 < c) : Steps ⌊c * T⌋₊ fun j : ℕ => (c • y) j :=
  ⟨(c • y).antitone.comp_monotone Nat.mono_cast, by simp [Flag.smul_apply, p, (lawSupportedIn_Icc_iff.1 h).1], fun l => by
    simp only [Flag.smul_apply, p]; exact (lawSupportedIn_Icc_iff.1 h).2 _ ((lt_div_iff₀' p).2 (Nat.lt_of_floor_lt l))⟩

theorem meanOn_add_le_spread [Ranked F] [Complete F] {y z : RankOneConstantFlag F} (h : Steps a (y ·)) (k : Steps b (z ·)) (Y) :
    (y + z).meanOn Y ≤ spread a b (y ·) (z ·) Y + rk Y * y.mean + 2 := by
  have y0 : y 0 = ⊤ := mod_cast h.top; have z0 : z 0 = ⊤ := mod_cast k.top
  have e := (sum_steps_le (y := y + z) (f := (exc · Y)) (((y + z).integrates_mean.sub ((y + z).integrates_meanOn Y)).congr
    (fun t => by simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq]; split <;> ring) rfl) (fun _ _ l => excess_mono₃ l le_rfl) (by simp)
      (by simpa [y0, z0] using inf_le_add y z (a := 0) (b := 0) le_rfl) (a + b)).1
  have l : ∑ u ∈ Icc 1 (a + b), exc (sumStep a b (y ·) (z ·) u) Y ≤ ∑ u ∈ Icc 1 (a + b), exc ((y + z) u) Y := by
    gcongr with u; exact Finset.sup_le fun p m => inf_le_add y z (mod_cast (mem_filter.1 m).2)
  have p := (score_le_meanOn_and_meanOn_le y0 a ⊤).2 (mod_cast h.bot a.lt_succ_self); have q := (score_le_meanOn_and_meanOn_le z0 b ⊤).2 (mod_cast k.bot b.lt_succ_self)
  simp only [meanOn_top, rk_top, Nat.card_unique, Nat.cast_one] at p q
  rw [mean_add] at e; unfold spread; linarith [mul_le_mul_of_nonneg_left p (sub_nonneg.2 (rk_le_one Y)), rk_nonneg Y]

variable {Pt : Type} [TopologicalSpace Pt] {K : Pt → Lin} [∀ x, Tensor (K x)] [Tensor 𝕜]

variable (𝕜 K) in
structure Fields where
  e (x) : SitedFieldEmbedding 𝕜 (K x)
  𝒜 : Families K
  [sites : 𝒜.HasSites]
  const {ι : Type} [Finite ι] (Y : 𝕜.Sub ι) : 𝒜 fun x => e x Y
  continuous {X : ∀ x, (K x).Sub Unit} : 𝒜 X → Continuous fun x => rk (X x)
  adds {S : Set Site} {N M : ℕ → ∀ x, (K x).Sub Unit} {Y x s c ε} (a b : ℕ) : ¬S.Countable → ¬Sᶜ.Countable → (∀ j, 𝒜 (N j) ∧ ∀ x, On S (N j x)) →
    (∀ j, 𝒜 (M j) ∧ ∀ x, On Sᶜ (M j x)) → Flat S Y s → (∀ᶠ y in 𝓝 x, ∀ X, score b (cumulativeSteps b (M · y)) (e y X) ≤ c * rk X + ε) →
      spread a b (cumulativeSteps a (N · x)) (cumulativeSteps b (M · x)) (e x Y) ≤ c * rk Y + ε + a * s

attribute [instance] Fields.sites

theorem exists_complete_ext (K : Lin) [Tensor K] : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F), Nonempty (SitedFieldEmbedding K F) :=
  ⟨_, _, inferInstance, ⟨Maass.udiag (hyperfilter ℕ) K⟩⟩

namespace Fields
variable (Φ : Fields 𝕜 K) [Complete 𝕜] {M : ℕ → ∀ x, (K x).Sub Unit} {x : Pt}

theorem spread_le [Tensor F] (f : SitedFieldEmbedding (K x) F) {N : ℕ → F.Sub Unit} {Y} (cs : S.Countable) (sn : Steps a N) (sm : ∀ y, Steps b (M · y))
    (n : ∀ j, N j ∈ closure {W | ∃ X, Φ.𝒜 X ∧ f (X x) = W} ∧ On S (N j)) (m : ∀ j, Φ.𝒜 (M j) ∧ On Sᶜ (M j x)) (flat : Flat S Y s)
    (h : ∀ᶠ y in 𝓝 x, ∀ X, score b (M · y) (Φ.e y X) ≤ c * rk X + ε) : spread a b N (fun j => f (M j x)) (f (Φ.e x Y)) ≤ c * rk Y + ε + a * s := by
  obtain ⟨T, ct, d, y⟩ := exists_on_union S Y
  obtain ⟨T', l', ct', o'⟩ := On.exists_countable_family fun j => (m j).2
  obtain ⟨A, sa, ta, u, u'⟩ := exists_split cs (ct.union ct') (by grind)
  obtain ⟨C, lip⟩ := exists_spread_le a b
  refine le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p C
  have (j : ℕ) : ∃ X, (Φ.𝒜 X ∧ ∀ y, On A (X y)) ∧ dist (N j) (f (X x)) ≤ η := by
    obtain ⟨_, ⟨X, k, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (n j).1 η q
    obtain ⟨B, cb, o⟩ := Φ.𝒜.exists_support k
    obtain ⟨g, e, i⟩ := exists_move_into (cb.union cs) u
    refine ⟨_, ⟨Φ.𝒜.perm_mem g k, fun y => On.mono (On.image (On.inl (o y)) g) i⟩, ?_⟩
    rw [← On.fixed (n j).2 (g := g) (by grind)]; simpa using d.le
  choose N' n' near using this
  choose B cb o using fun j => Φ.𝒜.exists_support (m j).1
  obtain ⟨g, e, i⟩ := exists_move_into ((Set.countable_iUnion cb).union ct') u'
  have k := Φ.adds (M := fun j y => perm g (M j y)) (c := c) (ε := ε) a b u u' n' (fun j => ⟨Φ.𝒜.perm_mem g (m j).1, fun y =>
    On.mono (On.image (On.inl (On.mono (o j y) (Set.subset_iUnion B j))) g) i⟩) (flat.extend y fun _ m => m.2.resolve_right fun t => ta (.inl t) m.1) (h.mono fun y h X => by
      simpa [((sm y).lax (perm g).toLax).cumulativeSteps_eq, ← score_map_embedding (perm g) b (M · y)] using h (perm g⁻¹ X))
  have fix j : perm g (M j x) = M j x := On.fixed (o' j) fun s m => e s ⟨ta (.inr m), .inr m⟩
  have e : cumulativeSteps a (fun j => f (N' j x)) = fun j => f (cumulativeSteps a (N' · x) j) := by funext j; unfold cumulativeSteps; split <;> simp
  have lip := lip (M := fun j => f (M j x)) (fun j _ => near j) (fun _ _ => (dist_self _).trans_le q.le) (f (Φ.e x Y))
  rw [sn.cumulativeSteps_eq, ((sm x).lax f.toLax).cumulativeSteps_eq, e, spread_emb] at lip
  simp only [fix, (sm x).cumulativeSteps_eq] at k; linarith

theorem power_le (cl : ApproximateModules.Closed 𝕜) {P : Spins} {σ : ℕ → RankOneConstantFlag 𝕜} {α β t : ℝ} (m : ∀ j, Φ.𝒜 (M j)) (sm : ∀ y, Steps b (M · y))
    (o : ∀ j, On (P.sites {0}) (M j x)) (h : ∀ᶠ y in 𝓝 x, ∀ X, score b (M · y) (Φ.e y X) ≤ t * rk X + ε) (a0 : 0 < α) (ab : α ≤ β)
    (ex : ∀ᶠ l in atTop, P.Exchangeable α β l (σ l)) (lt : β / α * ε < c) (d : ℕ) :
    ∀ᶠ l in atTop, ∑ u ∈ Icc 1 (b ^ d), (img (Φ.e x).toEmb (σ l)).meanOn (powerStep P b (M · x) d u) ≤ (t + c) ^ d := by
  obtain ⟨F, _, _, ⟨f⟩⟩ := exists_complete_ext (K x)
  let Q : Class F := ⟨fun W => ∃ X, Φ.𝒜 X ∧ f (X x) = W, ⟨_, Φ.𝒜.top, by simp⟩, fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, Φ.𝒜.inf a b, by simp [e, k]⟩,
    fun {_ _ _ _ g _} ⟨_, a, e⟩ => ⟨_, Φ.𝒜.map (f := g) a, by simp [e]⟩, fun {_ _ _ _ g _} ⟨_, a, e⟩ => ⟨_, Φ.𝒜.comap (f := g) a, by simp [e]⟩⟩
  let E : SubField F := ⟨Q.closure, fun _ _ => isClosed_closure, fun g _ h =>
    map_mem_closure (perm g).continuous h fun _ ⟨_, a, e⟩ => ⟨_, Φ.𝒜.perm_mem g a, by simp [e]⟩⟩
  obtain ⟨j, ej⟩ := E.incl.exists_lift (f.comp (Φ.e x)) fun _ _ Y => E.range_incl.symm ▸ subset_closure ⟨_, Φ.const Y, rfl⟩
  choose M' eM using fun u => E.exists_incl (X := f (M u x)) (subset_closure ⟨_, m u, rfl⟩)
  obtain ⟨w, sw⟩ := (((sm x).lax f.toLax).of_emb E.incl.toEmb eM).exists_flag
  have hid : ApproximateModules.Hidden j ε (w.shift (-t)) := fun S Y ν T s cs om oν _ sν flat => le_of_forall_pos_le_add fun δ p => by
    obtain ⟨q, q0, eq⟩ : ∃ q > 0, q * δ = 2 := ⟨2 / δ, by positivity, by field_simp⟩
    choose z sz using fun y => (sm y).exists_flag
    have step y (l : ℝ) : (q • z y) l = M ⌈l / q⌉₊ y := by simp [Flag.smul_apply, q0, (sz y).eq]
    have k := Φ.spread_le f (M := fun l y => (q • z y) l) (Y := Y) (s := s) (c := q * t) (ε := q * ε) cs ((steps_smul sν q0).lax E.incl.toLax)
      (fun y => steps_smul (sz y).lawSupportedIn_Icc_of_steps q0) (fun l => ⟨E.incl_mem _, by simp [Flag.smul_apply, q0, oν]⟩)
      (fun l => by simp only [step]; exact ⟨m _, by simpa [sw.eq, eM] using E.incl.on (om (l / q - t))⟩)
      (fun X o => by simpa only [← Hom.map_inf, j.rk_eq] using flat (j X) (j.on o)) (h.mono fun y h X =>
        (score_le_meanOn_and_meanOn_le (by simp [step, (sm y).top]) ..).1.trans (by grw [meanOn_mul q0.le, (sz y).meanOn, h]; linarith))
    have e (l : ℝ) : f ((q • z x) l) = E.incl ((q • w) l) := by rw [step]; simp [Flag.smul_apply, q0, sw.eq, eM]
    simp only [e, ← SitedFieldEmbedding.comp_apply f, ← ej, spread_emb] at k
    have g := meanOn_add_le_spread (steps_smul sν q0) (steps_smul sw.lawSupportedIn_Icc_of_steps q0) (j Y)
    simp only [← Flag.smul_add, q0.le, meanOn_mul, mean_smul, j.rk_eq] at g
    have s0 : 0 ≤ s := by simpa using flat ⊥ (by simp)
    have T0 : 0 ≤ T := by simpa using sν.mean_mem.1.trans sν.mean_mem.2
    grw [Nat.floor_le (by positivity)] at k
    rw [add_shift, ← pair_ind, pair_shift_left, pair_ind, mean_ind, j.rk_eq]; exact le_of_mul_le_mul_left (by linarith) q0
  have bd : (w.shift (-t)).LawSupportedIn (.Icc (-t) (b - t)) := by have := lawSupportedIn_Icc_iff.1 sw.lawSupportedIn_Icc_of_steps; simp only [lawSupportedIn_Icc_iff, shift_apply]; grind
  obtain ⟨v, sv, e⟩ := sw.power P one_pos d
  filter_upwards [hid.pair_power_le cl (fun s => E.incl.on_iff.1 (by simp [sw.eq, eM, o])) bd a0 ab ex lt d] with l k
  rw [show (w.shift (-t)).shift t = (1 : ℝ) • w by ext1; simp, e, one_pow, Flag.one_smul, sv.pair] at k
  refine le_trans (sum_le_sum fun u _ => le_of_eq ?_) k
  simp only [meanOn, ← f.rk_eq, ← E.incl.rk_eq, Hom.map_inf, map_powerStep, eM, Flag.map_apply, Map.ofEmb_apply, ej, SitedFieldEmbedding.comp_apply]

end Fields
end FiniteCoverTheory.Shadows
