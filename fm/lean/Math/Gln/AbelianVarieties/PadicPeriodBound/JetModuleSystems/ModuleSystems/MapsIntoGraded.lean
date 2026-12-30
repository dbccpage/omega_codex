import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LawStatements
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
theorem mem_slow {P : (ℕ → ℕ) → Prop} : (∀ᶠ ρ in Slow b, P ρ) ↔ ∃ ρ₀, Tendsto ρ₀ b.U atTop ∧
    ∀ ρ, Tendsto ρ b.U atTop → (∀ᶠ j in (b.U : Filter ℕ), ρ j ≤ ρ₀ j) → P ρ := by
  rw [Filter.Eventually, Slow, mem_biInf_of_directed ?_ ⟨id, b.le⟩]
  · simp [Set.subset_def]
  · refine fun r h r' h' => ⟨r ⊓ r', tendsto_atTop.2 fun n => ((tendsto_atTop.1 h n).and (tendsto_atTop.1 h' n)).mono fun _ a => le_inf a.1 a.2,
      principal_mono.2 fun _ a => ⟨a.1, a.2.mono fun _ l => l.trans inf_le_left⟩, principal_mono.2 fun _ a => ⟨a.1, a.2.mono fun _ l => l.trans inf_le_right⟩⟩
instance : (Slow b).NeBot := ⟨fun e => by
  obtain ⟨r, h, k⟩ := mem_slow.1 (e ▸ eventually_bot : ∀ᶠ _ in Slow b, False)
  exact k r h (.of_forall fun _ => le_rfl)⟩
theorem slow_top : ∀ᶠ ρ in Slow b, Tendsto ρ b.U atTop := mem_slow.2 ⟨id, b.le, fun _ h _ => h⟩
theorem slow_le {r : ℕ → ℕ} (h : Tendsto r b.U atTop) : ∀ᶠ ρ in Slow b, ∀ᶠ j in (b.U : Filter ℕ), ρ j ≤ r j := mem_slow.2 ⟨r, h, fun _ _ h => h⟩
theorem slow_diag {p : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in (b.U : Filter ℕ), p n j) :
    ∀ᶠ ρ in Slow b, ∀ᶠ j in (b.U : Filter ℕ), ∀ n ≤ ρ j, p n j :=
  let ⟨_, hm, a⟩ := exists_diag b.U b.le p h
  (slow_le hm).mono fun _ l => (l.and a).mono fun _ c n k => c.2 n (k.trans c.1)
theorem slow_all {P : ℕ → (ℕ → ℕ) → Prop} (h : ∀ i, ∀ᶠ ρ in Slow b, P i ρ) : ∀ᶠ ρ in Slow b, ∀ i, P i ρ := by
  choose r hr k using fun i => mem_slow.1 (h i)
  filter_upwards [slow_top, slow_diag (p := fun n j => ∀ i ∈ Finset.range (n + 1), n ≤ r i j) fun n =>
    (eventually_all_finset _).2 fun i _ => tendsto_atTop.1 (hr i) n] with ρ t a i
  exact k i ρ t ((a.and (tendsto_atTop.1 t i)).mono fun j c => c.1 _ le_rfl i (Finset.mem_range.2 (Nat.lt_succ_of_le c.2)))
instance : CountableInterFilter (Slow b) := ⟨fun s c h => by
  rcases s.eq_empty_or_nonempty with rfl | n
  · simp
  · obtain ⟨f, rfl⟩ := c.exists_eq_range n
    exact (slow_all fun i => h _ ⟨i, rfl⟩).mono fun _ a => Set.mem_sInter.2 (Set.forall_mem_range.2 a)⟩
theorem slow_lim {C : ℕ → ℕ → Type} [∀ k j, Nonempty (C k j)] (f : ∀ k j, C k j → ℝ)
    (h : ∀ k (c : ∀ j, C k j), Tendsto (fun j => f k j (c j)) b.U (𝓝 0)) :
    ∀ᶠ k in Slow b, ∀ c : ∀ j, C (k j) j, Tendsto (fun j => f _ j (c j)) b.U (𝓝 0) := by
  filter_upwards [slow_top, slow_diag (p := fun n j => ∀ c, ‖f n j c‖ < 1 / ((n : ℝ) + 1)) fun n =>
    worst fun c => (tendsto_zero_iff_norm_tendsto_zero.1 (h n c)).eventually_lt_const (by positivity)] with k t a c
  exact squeeze_zero_norm' (a.mono fun j a => (a _ le_rfl _).le) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t)
theorem left_near {N : Type*} [RkLat N] (x : Fil N) (c : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ c' < c, ValLat.rel (x.step c') (x.step c) ≤ ε := by
  haveI : Nonempty (Set.Iio c) := ⟨⟨c - 1, sub_one_lt c⟩⟩
  have := RkLat.tendsto_val_iInf (a := fun a : Set.Iio c => x.step a) fun _ _ l => x.anti l
  rw [iInf_subtype'', ← x.left] at this
  obtain ⟨a, l⟩ := (this.eventually_lt_const (lt_add_of_pos_right _ e)).exists
  exact ⟨a, a.2, by rw [ValLat.rel, inf_eq_right.2 (x.anti (le_of_lt a.2))]; linarith⟩
theorem mean_map_filtration {L L' : Type*} [RkLat L] [RkLat L'] (f : LengthPreservingMonotoneMap L L') (x : Fil L) : (f.fil x).mean = x.mean :=
  congrArg (fun μ => ∫ a, a ∂μ) (Fil.law_mapVal f.f f.hv f.ht x)
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G) {ι κ μ ν ν' : ExponentialSizeIndexSets b} {j : ℕ}
def AllMembersMapInto (𝒱 : RenamingMatrixPairSets R G κ ι) (z : S.N ι) (z' : S.N κ) : Prop := ∃ s s', z ≤ (S.U ι).cls s ∧ (S.U κ).cls s' ≤ z' ∧
  ∀ᶠ j in (b.U : Filter ℕ), ∀ p ∈ 𝒱 j, (rnR (S.a j) p.1 (S.e (s j))).map p.2 ≤ S.e (s' j)
theorem step_copies_eq_class (ρ : Rg G ν) (x : S.X ι) {c s} (h : (S.U ι).cls s = x.step c) :
    (S.cp ρ x).step c = (S.U _).cls fun j => (S.cpV ι ν j (ρ j)).f (s j) := (congrArg (LengthPreservingMonotoneMap.f _) h.symm).trans (ultraproductMap_class _ _ _ _)
theorem step_rename_eq_class (g) (x : S.X ι) {c s} (h : (S.U ι).cls s = x.step c) :
    (S.ren g x).step c = (S.U _).cls fun j => (S.rnV ι j (g j)).f (s j) := (congrArg (LengthPreservingMonotoneMap.f _) h.symm).trans (ultraproductMap_class _ _ _ _)
theorem gr_step (d ρ) (x : S.X ι) {c s} (h : (S.U ι).cls s = x.step c) :
    (S.gr d ρ x).step c = (S.U _).cls fun j => (S.grV ι j (d j) (ρ j)).f (s j) := (congrArg (LengthPreservingMonotoneMap.f _) h.symm).trans (ultraproductMap_class _ _ _ _)
theorem op_cls' {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (s) : (S.opV θ q).f ((S.U ι).cls s) = (S.U κ).cls fun j => S.mp (θ j) (s j) := S.op_cls _ _ _
theorem op_step {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (x : S.X ι) {c s} (h : (S.U ι).cls s = x.step c) :
    (S.op θ x).step c = (S.U _).cls fun j => S.mp (θ j) (s j) := by rw [S.op_eq q, LengthPreservingMonotoneMap.fil_step, ← h]; exact S.op_cls _ _ _
theorem embed_graded_one_eq_gradedTranslateSubmodule (d) (s : S.T ι j) : S.e ((S.grV ι j d ((1 : Rg G ι) j)).f s) = gradedTranslateSubmodule (S.a j) d 1 (S.e s) := S.e_gr _ _ _ fun _ _ _ => rfl
variable {S} {𝒱 𝒱' : RenamingMatrixPairSets R G κ ι} {z w : S.N ι} {z' w' : S.N κ} {x : S.X ι} {y : S.X κ}
theorem AllMembersMapInto.mono (h : S.AllMembersMapInto 𝒱 z z') (a : w ≤ z) (a' : z' ≤ w') : S.AllMembersMapInto 𝒱 w w' := let ⟨s, s', p, q, r⟩ := h; ⟨s, s', a.trans p, q.trans a', r⟩
theorem AllMembersMapInto.eq (h : S.AllMembersMapInto 𝒱 z z') : ∃ s s', (S.U ι).cls s = z ∧ (S.U κ).cls s' = z' ∧
    ∀ᶠ j in (b.U : Filter ℕ), ∀ p ∈ 𝒱 j, (rnR (S.a j) p.1 (S.e (s j))).map p.2 ≤ S.e (s' j) := by
  obtain ⟨s, s', p, q, r⟩ := h
  obtain ⟨t, rfl⟩ := (S.U ι).surj z
  obtain ⟨t', rfl⟩ := (S.U κ).surj z'
  exact ⟨t ⊓ s, t' ⊔ s', (InfHomClass.map_inf _ _ _).trans (inf_eq_left.2 p), (SupHomClass.map_sup _ _ _).trans (sup_eq_left.2 q),
    r.mono fun j a g m => (Sub.map_mono _ (Hom.mono _ (S.e.monotone inf_le_right))).trans ((a g m).trans (S.e.monotone le_sup_right))⟩
theorem in_of_near (h : ∀ ε > 0, ∃ w w', ValLat.rel z w ≤ ε ∧ ValLat.rel w' z' ≤ ε ∧ S.AllMembersMapInto 𝒱 w w') : S.AllMembersMapInto 𝒱 z z' := by
  obtain ⟨t, rfl⟩ := (S.U ι).surj z
  obtain ⟨t', rfl⟩ := (S.U κ).surj z'
  choose w w' p q r using fun n : ℕ => h (1 / ((n : ℝ) + 1) / 2) (by positivity)
  choose s s' e e' r using fun n => (r n).eq
  obtain ⟨m, hm, a⟩ := exists_diag b.U b.le (fun n j => ValLat.rel (t j) (s n j) < 1 / ((n : ℝ) + 1) ∧ ValLat.rel (s' n j) (t' j) < 1 / ((n : ℝ) + 1) ∧
    ∀ p ∈ 𝒱 j, (rnR (S.a j) p.1 (S.e (s n j))).map p.2 ≤ S.e (s' n j)) fun n => (((S.U ι).tendsto_rel _ _).eventually_lt_const
      ((e n ▸ p n).trans_lt (half_lt_self (by positivity)))).and ((((S.U κ).tendsto_rel _ _).eventually_lt_const
      ((e' n ▸ q n).trans_lt (half_lt_self (by positivity)))).and (r n))
  have o := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm
  exact ⟨fun j => s (m j) j, fun j => s' (m j) j,
    (S.U ι).cls_le_cls.2 (squeeze_zero' (.of_forall fun _ => ValLat.rel_nonneg _ _) (a.mono fun j a => (a _ le_rfl).1.le) o),
    (S.U κ).cls_le_cls.2 (squeeze_zero' (.of_forall fun _ => ValLat.rel_nonneg _ _) (a.mono fun j a => (a _ le_rfl).2.1.le) o),
    a.mono fun j a => (a _ le_rfl).2.2⟩
theorem into_lt : S.Into 𝒱 x y ↔ ∀ c' c, c' < c → S.AllMembersMapInto 𝒱 (x.step c) (y.step c') := forall₃_congr fun _ _ _ =>
  ⟨fun ⟨u, p, q⟩ => ⟨u, _, p, q, .of_forall fun _ => S.hull_le.1 le_rfl⟩,
    fun ⟨s, _, p, q, r⟩ => ⟨s, p, (S.cls_le (r.mono fun _ a => S.hull_le.2 a)).trans q⟩⟩
theorem into_iff : S.Into 𝒱 x y ↔ ∀ c, S.AllMembersMapInto 𝒱 (x.step c) (y.step c) := into_lt.trans
  ⟨fun h c => in_of_near fun _ e => let ⟨c', l, a⟩ := left_near y c e; ⟨_, _, (ValLat.rel_of_le le_rfl).trans_le e.le, a, h c' c l⟩,
    fun h _ c l => (h c).mono le_rfl (y.anti l.le)⟩
theorem AllMembersMapInto.sup (h : S.AllMembersMapInto 𝒱 z z') (h' : S.AllMembersMapInto 𝒱 w w') : S.AllMembersMapInto 𝒱 (z ⊔ w) (z' ⊔ w') :=
  let ⟨s, s', p, q, r⟩ := h; let ⟨t, t', p', q', r'⟩ := h'
  ⟨s ⊔ t, s' ⊔ t', (sup_le_sup p p').trans_eq (SupHomClass.map_sup _ _ _).symm, (SupHomClass.map_sup _ _ _).trans_le (sup_le_sup q q'),
    (r.and r').mono fun _ a g m => by
      simp only [Pi.sup_apply, OrderIso.map_sup, Hom.app_sup, Sub.map_sup]; exact sup_le_sup (a.1 g m) (a.2 g m)⟩
theorem AllMembersMapInto.inf (h : S.AllMembersMapInto 𝒱 z z') (h' : S.AllMembersMapInto 𝒱 w w') : S.AllMembersMapInto 𝒱 (z ⊓ w) (z' ⊓ w') :=
  let ⟨s, s', p, q, r⟩ := h; let ⟨t, t', p', q', r'⟩ := h'
  ⟨s ⊓ t, s' ⊓ t', (inf_le_inf p p').trans_eq (InfHomClass.map_inf _ _ _).symm, (InfHomClass.map_inf _ _ _).trans_le (inf_le_inf q q'),
    (r.and r').mono fun _ a g m => by
      simp only [Pi.inf_apply, OrderIso.map_inf, Hom.app_inf]
      exact le_inf ((Sub.map_mono _ inf_le_left).trans (a.1 g m)) ((Sub.map_mono _ inf_le_right).trans (a.2 g m))⟩
theorem in_top : S.AllMembersMapInto 𝒱 z ⊤ := ⟨⊤, ⊤, le_top.trans (S.U ι).cls_top.ge, le_top, .of_forall fun _ _ _ => le_top.trans S.e.map_top.ge⟩
theorem in_bot : S.AllMembersMapInto 𝒱 ⊥ z' := ⟨⊥, ⊥, bot_le, (S.U κ).cls_bot.le.trans bot_le, .of_forall fun _ _ _ => by simp⟩
theorem in_iSup {I : Type} {f : I → S.N ι} (h : ∀ i, S.AllMembersMapInto 𝒱 (f i) z') : S.AllMembersMapInto 𝒱 (⨆ i, f i) z' := in_of_near fun ε e => by
  obtain ⟨s, l⟩ := RkLat.exists_finset_sup f e
  refine ⟨s.sup f, z', ?_, (ValLat.rel_of_le le_rfl).trans_le e.le,
    Finset.sup_induction (p := fun w => S.AllMembersMapInto 𝒱 w z') in_bot (fun _ a _ c => sup_idem z' ▸ a.sup c) fun i _ => h i⟩
  rw [ValLat.rel, inf_eq_right.2 (Finset.sup_le fun i _ => le_iSup f i)]; linarith
theorem Into.box {x' y'} (c : ℝ≥0) (h : S.Into 𝒱 x y) (h' : S.Into 𝒱 x' y') : S.Into 𝒱 (x ⊞₂ x') (y ⊞₂ y') ∧ S.Into 𝒱 (c • x) (c • y) := by
  rw [into_iff] at h h'
  refine ⟨into_lt.2 fun c' c l => ?_, into_iff.2 fun a => ?_⟩
  · rw [Fil.box_step, Fil.box_step]
    exact (in_iSup fun a => ((h a).inf (h' (c' - a))).mono le_rfl (le_iInf₂ fun u k => le_iSup_of_le a
      (inf_le_inf_left _ (y'.anti (sub_le_sub_right (le_of_lt k) a))))).mono (iInf₂_le c' l) le_rfl
  · rcases eq_or_ne c 0 with rfl | n
    · rw [HCone.zero_smul, HCone.zero_smul, Fil.zero_step, Fil.zero_step]; split_ifs; exacts [in_top, in_bot]
    · rw [Fil.smul_step n, Fil.smul_step n]; exact h _
theorem into_closed (𝒱 : RenamingMatrixPairSets R G κ ι) : IsClosed {p : S.X ι × S.X κ | S.Into 𝒱 p.1 p.2} := by
  refine isSeqClosed_iff_isClosed.1 fun u p hu t => into_lt.2 fun c' c l => ?_
  obtain ⟨k, hk, a⟩ := Fil.exists_subseq_step ((continuous_fst.tendsto p).comp t)
  obtain ⟨k', hk', a'⟩ := Fil.exists_subseq_step ((((continuous_snd.tendsto p).comp t)).comp hk.tendsto_atTop)
  obtain ⟨r, ⟨a, a'⟩, m⟩ := (MeasureTheory.Measure.dense_of_ae (a.and a')).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 l)
  refine (in_of_near fun ε e => ?_).mono (p.1.anti m.2.le) (p.2.anti m.1.le)
  obtain ⟨n, d, d'⟩ := (((a.comp hk'.tendsto_atTop).eventually_lt_const e).and (a'.eventually_lt_const e)).exists
  simp only [Function.comp, ValLat.d1_eq] at d d'
  exact ⟨_, _, by linarith [ValLat.rel_nonneg ((u (k (k' n))).1.step r) (p.1.step r)],
    by linarith [ValLat.rel_nonneg (p.2.step r) ((u (k (k' n))).2.step r)], into_iff.1 (hu (k (k' n))) r⟩
theorem AllMembersMapInto.sp (h : S.AllMembersMapInto 𝒱 z z') (s : ∀ᶠ j in (b.U : Filter ℕ), 𝒱' j ⊆ 𝒱.sp j) : S.AllMembersMapInto 𝒱' z z' :=
  let ⟨t, t', p, q, r⟩ := h; ⟨t, t', p, q, (r.and s).mono fun _ a g m => sub_map_le_of_mem_span (fun θ k => a.1 (g.1, θ) k) (a.2 m)⟩
theorem Into.sp (h : S.Into 𝒱 x y) (s : ∀ᶠ j in (b.U : Filter ℕ), 𝒱' j ⊆ 𝒱.sp j) : S.Into 𝒱' x y := into_iff.2 fun c => (into_iff.1 h c).sp s
theorem Into.le (h : S.Into 𝒱 x y) {g : ∀ j, G j} {θ : Mat R κ ι} (m : ∀ᶠ j in (b.U : Filter ℕ), (g j, θ j) ∈ 𝒱 j) (q : S.AsymptoticMatrixCondition θ) :
    S.op θ (S.ren g x) ≤ y := fun c => by
  obtain ⟨s, s', e, e', r⟩ := (into_iff.1 h c).eq
  rw [S.op_step q _ (S.step_rename_eq_class g x e).symm, ← e']
  exact S.cls_le ((r.and m).mono fun j a => by rw [S.e_mp, S.e_rn]; exact a.1 (g j, θ j) a.2)
theorem Into.eq (h : S.Into 𝒱 x y) {g : ∀ j, G j} {θ : Mat R κ ι} (m : ∀ᶠ j in (b.U : Filter ℕ), (g j, θ j) ∈ 𝒱 j) (q : S.AsymptoticMatrixCondition θ)
    (l : y.mean ≤ x.mean) : S.op θ (S.ren g x) = y := Fil.eq_of_le_of_mean (h.le m q) (l.trans_eq (by
  rw [S.op_eq q, mean_map_filtration, ren, mean_map_filtration]))
theorem into_one (g : ∀ j, G j) {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (x) : S.Into (fun j => {(g j, θ j)}) x (S.op θ (S.ren g x)) := into_iff.2 fun c =>
  let ⟨s, e⟩ := (S.U ι).surj (x.step c)
  ⟨s, _, e.ge, (S.op_step q _ (S.step_rename_eq_class g x e).symm).ge, .of_forall fun j p m => by rw [S.e_mp, S.e_rn, m]⟩
theorem Into.tn (h : S.Into 𝒱 x y) (ρ : Rg G ν) (ρ' : Rg G ν') : S.Into (𝒱.tn ρ ρ') (S.cp ρ x) (S.cp ρ' y) := into_iff.2 fun c => by
  obtain ⟨s, s', e, e', r⟩ := ((into_iff.1 h c).sp (.of_forall fun _ => subset_rfl)).eq
  refine ⟨_, _, (S.step_copies_eq_class ρ x e).le, (S.step_copies_eq_class ρ' y e').ge, r.mono fun j a p m => ?_⟩
  rw [m.1, rnR, (S.a j).one, S.copies_apply_eq_pi, S.copies_apply_eq_pi]
  refine pi_map_pi fun q' q => le_trans (le_of_eq ?_) (Hom.mono _ (a (_, _) (m.2 q' q)))
  rw [Hom.app_map, ← (S.a j).mul, mul_inv_cancel_left]
theorem Into.sup (h : S.Into 𝒱 x y) (h' : S.Into 𝒱' x y) : S.Into (fun j => 𝒱 j ∪ 𝒱' j) x y := into_iff.2 fun c =>
  let ⟨s, s', p, q, r⟩ := into_iff.1 h c; let ⟨t, t', p', q', r'⟩ := into_iff.1 h' c
  ⟨s ⊓ t, s' ⊔ t', (le_inf p p').trans_eq (InfHomClass.map_inf _ _ _).symm, (SupHomClass.map_sup _ _ _).trans_le (sup_le q q'),
    (r.and r').mono fun _ a g m => m.elim
      (fun m => (Sub.map_mono _ (Hom.mono _ (S.e.monotone inf_le_left))).trans ((a.1 g m).trans (S.e.monotone le_sup_left)))
      fun m => (Sub.map_mono _ (Hom.mono _ (S.e.monotone inf_le_right))).trans ((a.2 g m).trans (S.e.monotone le_sup_right))⟩
theorem into_slow (𝒱 : ℕ → RenamingMatrixPairSets R G κ ι) (h : ∀ i, S.Into (𝒱 i) x y) : ∀ᶠ n in Slow b, S.Into (fun j => ⋃ i ≤ n j, 𝒱 i j) x y := by
  have k : ∀ n, S.Into (fun j => ⋃ i ≤ n, 𝒱 i j) x y := fun n => by
    induction n with
    | zero => simpa using h 0
    | succ n ih => simpa only [Set.biUnion_le_succ] using ih.sup (h (n + 1))
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  choose s s' e e' r using fun n i => (into_iff.1 (k n) (q i)).eq
  filter_upwards [slow_all fun i => (slow_diag fun n => r n i).and ((slow_lim (C := fun _ _ => Unit) (fun n j _ => ValLat.rel (s 0 i j) (s n i j))
    fun n _ => (S.U ι).cls_le_cls.1 ((e 0 i).trans (e n i).symm).le).and (slow_lim (C := fun _ _ => Unit) (fun n j _ => ValLat.rel (s' n i j) (s' 0 i j))
    fun n _ => (S.U κ).cls_le_cls.1 ((e' n i).trans (e' 0 i).symm).le))] with n a
  refine into_lt.2 fun c' c l => ?_
  obtain ⟨u, l₁, l₂⟩ := exists_rat_btwn l
  obtain ⟨i, rfl⟩ := hq u
  exact ⟨fun j => s (n j) i j, fun j => s' (n j) i j, ((x.anti l₂.le).trans (e 0 i).ge).trans ((S.U ι).cls_le_cls.2 ((a i).2.1 fun _ => ())),
    ((S.U κ).cls_le_cls.2 ((a i).2.2 fun _ => ())).trans ((e' 0 i).le.trans (y.anti l₁.le)), (a i).1.mono fun j a => a _ le_rfl⟩
theorem Into.gr (h : S.Into 𝒱 x y) (d : ∀ j, ι.ι j → ℕ) (d' : ∀ j, κ.ι j → ℕ) :
    S.Into (fun j => {p | ∃ θ, (p.1, θ) ∈ 𝒱 j ∧ Tri (d' j) (d j) θ p.2}) (S.gr d 1 x) (S.gr d' 1 y) := into_iff.2 fun c => by
  obtain ⟨s, s', e, e', r⟩ := (into_iff.1 h c).eq
  refine ⟨_, _, (S.gr_step d 1 x e).le, (S.gr_step d' 1 y e').ge, r.mono fun j a p ⟨θ, m, t⟩ => ?_⟩
  have u := rn_grR (α := S.a j) (d := d j) (ρ := 1) (S := S.e (s j)) p.1 1
  have u' := rn_grR (α := S.a j) (d := d j) (ρ := 1) (S := S.e (s j)) 1 p.1
  simp only [Pi.one_apply, mul_one, one_mul, (S.a j).one] at u u'
  rw [S.embed_graded_one_eq_gradedTranslateSubmodule, S.embed_graded_one_eq_gradedTranslateSubmodule, u, ← u']
  exact (map_gradedTranslateSubmodule_le_of_triangular (fun _ _ _ => rfl) t fun _ _ _ => rfl).trans (gradedTranslateSubmodule_mono (a (p.1, θ) m))
end UltrafilterModuleSystem

end JetModuleSystems
