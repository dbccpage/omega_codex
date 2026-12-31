import Gln.GaussianModel.AllRanks.Values.FiltersToSequences
import Gln.GaussianModel.AllRanks.Values.UniformConvergence
import Gln.GaussianModel.AllRanks.Line.RankTransfer

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Place Pointwise
open GaussianFoundations.Laurent (lin toOp)

variable {Ω : Lin} [Tensor Ω] {k F B : SubField Ω}

theorem _root_.Grand.ValuedPoint.Takes.ran_le {x : ValuedPoint B} {f b} (t : x.Takes f b) {X Y} (m : B X) (n : B Y) (l : X ≤ f.preimage Y) {z}
    (a : ran z ≤ x.point X) : ran (b * z) ≤ x.point Y :=
  Grand.ran_le.2 (Lin.Map.mem_preimage.1 (x.point.le_preimage (f' := mapOf (toOp _ b)) t.1 (by simpa using t.2) m n l (Grand.ran_le.1 a)))

theorem _root_.Grand.ValuedPoint.Takes.ran_le_of_range {x : ValuedPoint B} {f b} (t : x.Takes f b) {Y} (n : B Y) (l : f.range ≤ Y) : ran b ≤ x.point Y := by
  simpa using t.ran_le B.top n (Lin.Map.image_le_iff.1 l) (z := 1) (by simp)

variable [Complete Ω] [IsRich Ω] {β J : Type} [Countable J] {𝒰 : Ultrafilter J} {h : β → Height k F} (S : ModeratePlaces h 𝒰)

theorem ae_pole {f : (FieldUltrapower 𝒰 Ω).Map Unit Unit} (m : sized 𝒰 h f.graph) :
    ∀ᵐ x ∂S.μ, (S.place x).Takes f ((S.place x).val f) ∧ QuaternionForms.pole ((S.place x).val f) ≠ ⊤ := by
  obtain ⟨C, -, a⟩ := S.mean
  filter_upwards [S.ae_finite (sized_le m), ae_lt_top (S.lawMeasurable f).pole (ne_top_of_le_ne_top (by simp) (a f _ m.choose_spec))] with x t l
  exact ⟨t.takes, l.ne⟩

theorem ae_spans {X Y Z : (FieldUltrapower 𝒰 Ω).Sub Unit} (a : sized 𝒰 h X) (b : sized 𝒰 h Y) (c : bounded h 𝒰 Z) (l : Z ≤ X ⊔ Y) :
    ∀ᵐ x ∂S.μ, Spans ((S.place x).point X) ((S.place x).point Y) ((S.place x).point Z) := by
  have compl {A : (FieldUltrapower 𝒰 Ω).Sub Unit} (m : sized 𝒰 h A) : ∃ N, sized 𝒰 h N ∧ IsCompl A N := by
    obtain ⟨_, A, rfl, m, -⟩ := m
    choose N n i using fun j => SubField.Rich.exists_isCompl ⟨S.packings, S.swaps.mono le_rfl S.le⟩ (le_baseConstants_of_swaps S.swaps (m j))
    exact ⟨ulim 𝒰 N, le_sized S.le (SubField.uprod_ultralimit (.of_forall n)), .of_eq (by simp [← ultralimit_inf, (i _).inf_eq_bot]) (by simp [← ultralimit_sup, (i _).sup_eq_top])⟩
  obtain ⟨N, n, i⟩ := compl ((sized 𝒰 h).inf a b)
  obtain ⟨M, m, j⟩ := compl ((sized 𝒰 h).sup a b)
  have e : N ⊓ Y ⊔ X = X ⊔ Y := by
    have := sup_inf_assoc_of_le N (inf_le_right : X ⊓ Y ≤ Y)
    rw [i.sup_eq_top] at this; order
  have q : IsCompl (N ⊓ Y) (X ⊔ M) := Disjoint.isCompl_sup_right_of_isCompl_sup_left (disjoint_iff.2 (by rw [← i.inf_eq_bot]; ac_rfl)) (e ▸ j)
  filter_upwards [ae_pole S (hasMap_projAlong q ((sized 𝒰 h).inf n b) ((sized 𝒰 h).sup a m))] with x ⟨t, p⟩
  refine ⟨_, ⟨fun z => ?_, t.ran_le_of_range (sized_le b) (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 (projAlong_mem q y).2)⟩, p⟩
  rw [← one_sub_mul]
  refine (ValuedPoint.Takes.one.sub t).ran_le c (sized_le a) (l.trans (e.ge.trans (sup_le (fun y m => ?_) fun y m => ?_))) z
  · simp [(projAlong_eq_self q).2 m]
  · simpa [(projAlong_eq_zero q).2 (le_sup_left (a := X) m)]

variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {o : P} {w w' : ℝ} {T T' : J → Frame Ω G P} {ψ γ σ : Profile G}

variable (𝒰 o) in
abbrev kern (T : J → Frame Ω G P) (ψ : Profile G) : (FieldUltrapower 𝒰 Ω).Sub Unit := ulim 𝒰 fun j => (T j).K (ψ.about o)

variable (C) in
structure Full (w : ℝ) (T : Frame Ω G P) : Prop where
  mem : T ∈ C.frames
  width : T.width = w
  top : T.K 0 = ⊤

omit [Complete Ω] [IsRich Ω] in
theorem Full.unit {T : Frame Ω G P} (t : Full C w T) : T.unit = w⁻¹ := by
  have := T.rk_K 0
  obtain l | l := le_total w 0 <;> simp [t.top, t.width, l] at this
  exact eq_inv_of_mul_eq_one_left this.symm

omit [Complete Ω] [IsRich Ω] in
theorem Full.pos {T : Frame Ω G P} (t : Full C w T) : 0 < w := by simpa [t.unit] using T.unit_pos

variable (𝒰 h C o) in
structure IsRun (w : ℝ) (T : J → Frame Ω G P) : Prop where
  full (j) : Full C w (T j)
  mem (ψ : Profile G) : bounded h 𝒰 (kern 𝒰 o T ψ)

variable [NoncompactSpace G]

variable (o) in
structure IsValue (x : ValuedPoint (bounded h 𝒰)) (w : ℝ) (T : J → Frame Ω G P) (U : Frame (lin x.Field) G G) : Prop where
  width : U.width = w
  unit : U.unit = w⁻¹
  sites : U.sites = ⋃ j, (T j).sites
  K (ψ : Profile G) : U.K ψ = x.point (kern 𝒰 o T ψ)

variable (C o) in
structure IsLineAt (x : ValuedPoint (bounded h 𝒰)) (A : Curve (lin x.Field) G G) : Prop where
  line : A.IsLine
  mem : ∀ {w T U}, IsRun 𝒰 h C o w T → IsValue o x w T U → U ∈ A.frames
  D : ∀ {w T U w' T' U'}, IsRun 𝒰 h C o w T → IsValue o x w T U → IsRun 𝒰 h C o w' T' → IsValue o x w' T' U' → Disjoint U.sites U'.sites →
    ∀ ψ, U.D U' ψ = x.point (ulim 𝒰 fun j => (T j).D (T' j) ψ)

variable (G) in
def orbit (o : P) : G →[G] P := ⟨(· • o), fun _ _ => mul_smul ..⟩

@[simp] theorem about_one (ψ : Profile G) : ψ.about (1 : G) = ψ := by ext; simp

@[simp] theorem push_orbit (ψ : Profile G) (i) : ψ.push (orbit G o) i = ψ.about o := by
  simpa only [show orbit G o 1 = o from one_smul .., about_one] using Divisor.push_about (orbit G o) i ψ 1

variable [C.IsLine]

variable (C o) in
include C in
theorem orbit_injective : Function.Injective (orbit G o) := C.smul_injective o

theorem IsRun.exists_frame (r : IsRun 𝒰 h C o w T) : ∃ V ∈ ((C.restrict _ (orbit_injective C o)).map (udiag 𝒰 Ω)).full.frames,
    V.width = w ∧ V.unit = w⁻¹ ∧ V.K = kern 𝒰 o T ∧ ∀ (x : ValuedPoint (bounded h 𝒰)) U, V.HasValue x.point U ↔ IsValue o x w T U := by
  obtain ⟨j⟩ := nonempty_of_neBot (𝒰 : Filter J)
  obtain ⟨V, m, a, b, c, d⟩ := Curve.exists_ultralimit_frame 𝒰 (C := C.restrict _ (orbit_injective C o)) (w := w) (u := w⁻¹)
    (.of_forall fun j => ⟨_, (r.full j).mem, rfl⟩) (Set.countable_iUnion fun j => (T j).countable) (by simp [(r.full _).width]) (by simp [(r.full _).unit])
    (inv_pos.2 (r.full j).pos)
  have e : V.K = kern 𝒰 o T := funext fun ψ => by simp [d, push_orbit]
  exact ⟨V, m, a, b, e, fun x U => ⟨fun u => ⟨u.width.trans a, u.unit.trans b, u.sites.trans c, e ▸ u.K⟩,
    fun u => ⟨e ▸ r.mem, u.width.trans a.symm, u.unit.trans b.symm, u.sites.trans c.symm, e ▸ u.K⟩⟩⟩

theorem IsRun.ae_value (r : IsRun 𝒰 h C o w T) : ∀ᵐ x ∂S.μ, ∃ U, IsValue o (S.place x) w T U := by
  obtain ⟨V, -, -, -, e, i⟩ := r.exists_frame
  obtain ⟨s, c, k⟩ := Frame.exists_countable_hasValue (G := G) (P := G) fun x y => ⟨y * x⁻¹, by simp⟩
  have m := e ▸ r.mem
  filter_upwards [(ae_ball_iff c).2 fun A _ => (ae_ball_iff c).2 fun B _ => S.ae_sup (m A) (m B)] with x a
  exact (k V (S.place x).point m fun A p B q => by rw [← a A p B q, (S.place x).point.rk_eq ((bounded h 𝒰).sup (m A) (m B))]).imp fun U => (i _ U).1

theorem ae_line (wide : ∀ n : ℕ, ∃ T, IsRun 𝒰 h C o (n + 1) T) : ∀ᵐ x ∂S.μ, ∃ A, IsLineAt C o (S.place x) A := by
  choose T r using wide
  filter_upwards [ae_all_iff.2 fun n => (r n).ae_value S] with x a
  obtain ⟨A, l, -, k⟩ := Curve.IsLine.specialise (C := ((C.restrict _ (orbit_injective C o)).map (udiag 𝒰 Ω)).full) (S.place x).point fun w =>
    have ⟨V, m, e, _, _, i⟩ := (r ⌈w⌉₊).exists_frame; ⟨V, m, by linarith [Nat.le_ceil w], (a _).imp fun U => (i _ U).2⟩
  refine ⟨A, l, fun r u => have ⟨V, m, _, _, _, i⟩ := r.exists_frame; (k V m _ ((i ..).2 u)).1, fun {w T U w' T' U'} r u r' u' d ψ => ?_⟩
  obtain ⟨V, m, a, b, e, i⟩ := r.exists_frame
  obtain ⟨V', m', a', b', e', i'⟩ := r'.exists_frame
  have d' : Disjoint V.sites V'.sites := by rwa [← ((i ..).2 u).sites, ← ((i' ..).2 u').sites]
  rw [(k V m _ ((i ..).2 u)).2.2 V' m' _ ((i' ..).2 u') d']
  refine congrArg _ (eq_of_le_of_rk_le ((V.le_D V').2 fun X Y b => ?_) (le_rk_ultralimit (.of_forall fun j => ?_))).symm
  · simpa [Frame.box, push_orbit, e, e', kern] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun j => (T j).D_le_box (T' j) (b.push _ (orbit_injective C o)))
  · simp only [u.sites, u'.sites, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right] at d
    rw [Curve.IsAdditive.rk_D m m' d', Curve.IsAdditive.rk_D (r.full j).mem (r'.full j).mem (d j j), a, a', b, b', (r.full j).unit, (r'.full j).unit,
      (r.full j).width, (r'.full j).width]

structure Ample (𝓢 : Set (Profile G)) : Prop where
  dense : ∃ s ⊆ 𝓢, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ φ ∈ s, (ψ - φ).mass + (φ - ψ).mass ≤ ε
  bump {K O : Set G} : IsCompact K → IsOpen O → K ⊆ O → ∀ M, ∃ σ ∈ 𝓢, tsupport σ ⊆ O ∧ ∀ g ∈ K, M ≤ σ g

variable (C o h) in
structure Bases (𝓢 : Set (Profile G)) (l : ℝ → Filter (Frame Ω G P)) : Prop extends Ample 𝓢 where
  neBot {w : ℝ} : 0 < w → (l w).NeBot
  full {w : ℝ} : 0 < w → ∀ᶠ T in l w, Full C w T
  off {w : ℝ} {R : Set Site} : 0 < w → R.Countable → ∀ᶠ T in l w, Disjoint R T.sites
  K : ∀ {w ψ}, 0 < w → ψ ∈ 𝓢 → Fine (l w) h fun T => T.K (ψ.about o)
  D : ∀ {w w' ψ}, 0 < w → 0 < w' → ψ ∈ 𝓢 → ψ.mass ≤ w → Fine ((l w).curry (l w')) h fun T => T.1.D T.2 ψ

variable {𝓢 : Set (Profile G)} {l : ℝ → Filter (Frame Ω G P)} {O : Set G}

variable (C o) in
include C in
theorem Ample.exists_ideal (b : Ample 𝓢) (op : IsOpen O) (sub : (tsupport γ)⁻¹ * tsupport ψ ⊆ O) :
    ∃ σ ∈ 𝓢, tsupport σ ⊆ O ∧ ∀ y x, 0 < ψ.about o y → 0 < γ.about x y → ψ.about o y + γ.about x y ≤ σ.about o x := by
  obtain ⟨M, u⟩ := ψ.continuous.bddAbove_range_of_hasCompactSupport ψ.hasCompactSupport
  obtain ⟨M', u'⟩ := γ.continuous.bddAbove_range_of_hasCompactSupport γ.hasCompactSupport
  obtain ⟨σ, s, t, big⟩ := b.bump (γ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport) op sub (M + M')
  refine ⟨σ, s, t, fun y x p q => ?_⟩
  have e (ψ : Profile G) (g : G) (x : P) : ψ.about x (g • x) = ψ g := by rw [← push_orbit ψ (C.smul_injective x)]; exact Divisor.push_apply (orbit G x) _ ψ g
  obtain ⟨g, pos, rfl⟩ := Divisor.about_pos.1 p
  obtain ⟨g', q, i⟩ := Divisor.about_pos.1 q
  rw [e, ← i, e, ← inv_smul_smul g' x, i, ← mul_smul, e]
  exact (add_le_add (u ⟨g, rfl⟩) (u' ⟨g', rfl⟩)).trans (big _ (Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport γ q.ne')) (subset_tsupport ψ pos.ne')))

namespace Bases
variable (b : Bases h C o 𝓢 l)
include b

omit [NoncompactSpace G] [C.IsLine] [Complete Ω] [IsRich Ω] in
theorem eventually_isRun_of_full (p : 0 < w) : ∀ᶠ T in late 𝒰 (l w), (∀ j, Full C w (T j)) → IsRun 𝒰 h C o w T := by
  obtain ⟨s, le, c, d⟩ := b.dense
  filter_upwards [(eventually_countable_ball c).2 fun ψ m => (b.K p (le m)).late] with T a f
  refine ⟨f, fun ψ => ((bounded h 𝒰).closed _).closure_subset (Metric.mem_closure_iff.2 fun ε q => ?_)⟩
  obtain ⟨φ, m, d⟩ := d ψ (w * (ε / 2)) (by positivity)
  exact ⟨_, sized_le (a φ m), (dist_ultralimit_le (.of_forall fun j => by grw [Frame.dist_K_about_le, (f j).unit, d, inv_mul_cancel_left₀ p.ne'])).trans_lt (half_lt_self q)⟩

omit [NoncompactSpace G] [C.IsLine] [Complete Ω] [IsRich Ω] in
theorem frequently_run [Unbounded (𝒰 : Filter J)] (p : 0 < w) {R : Set Site} (c : R.Countable) :
    ∃ᶠ T in late 𝒰 (l w), IsRun 𝒰 h C o w T ∧ Disjoint R (⋃ j, (T j).sites) :=
  have := b.neBot p
  (frequently_forall_comp_of_eventually ((b.full p).and (b.off p c))).mp ((b.eventually_isRun_of_full p).mono fun _ r a => ⟨r fun j => (a j).1, Set.disjoint_iUnion_right.2 fun j => (a j).2⟩)

theorem step (p : 0 < w) (m : ψ ∈ 𝓢) (n : γ ∈ 𝓢) (le : ψ.mass + γ.mass ≤ w) (op : IsOpen O) (sub : (tsupport γ)⁻¹ * tsupport ψ ⊆ O) :
    ∃ σ ∈ 𝓢, tsupport σ ⊆ O ∧ ∀ w' > γ.mass, ∀ᶠ T in late 𝒰 (l w), ∀ᶠ T' in late 𝒰 (l w'), IsRun 𝒰 h C o w T → IsRun 𝒰 h C o w' T' →
      Disjoint (⋃ j, (T j).sites) (⋃ j, (T' j).sites) → ∀ᵐ x ∂S.μ, ∀ A U U', IsLineAt C o (S.place x) A → IsValue o (S.place x) w T U →
        IsValue o (S.place x) w' T' U' → Spans (U.K ψ) (U.D U' γ) (U'.K σ) := by
  obtain ⟨σ, s, t, big⟩ := b.exists_ideal C o op sub
  refine ⟨σ, s, t, fun w' lt => ?_⟩
  obtain ⟨z, D⟩ := b.D p (γ.mass_nonneg.trans_lt lt) n (by linarith [ψ.mass_nonneg])
  filter_upwards [(b.K p m).late, eventually_countable_forall.2 fun m : ℕ => eventually_eventually_comp_of_eventually (eventually_curry_iff.1 (D (1 / (m + 1)) (by positivity)))] with T a D
  filter_upwards [eventually_countable_forall.2 fun m => eventually_diagonal_of_eventually_eventually (D m)] with T' D r r' d
  refine (ae_spans S a (sized_ultralimit D) (r'.mem σ) ?_).mono fun x a A U U' l u u' => by rwa [u.K, u'.K, l.D r u r' u' (by rwa [u.sites, u'.sites])]
  simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right] at d
  rw [← ultralimit_sup]
  refine ultralimit_mono₄ (.of_forall fun j => le_trans (by simp [(r.full j).top]) (Curve.K_le_sup_D (r.full j).mem (r'.full j).mem (d j j)
    (by simpa [(r.full j).width]) (lt.le.trans (r'.full j).width.ge) big))

theorem eventually_integrablyTransversal_of_isRun [Unbounded (𝒰 : Filter J)] (p : 0 < w) (m : ψ ∈ 𝓢) (n : γ ∈ 𝓢) (le : ψ.mass + γ.mass ≤ w) :
    ∀ᶠ T in late 𝒰 (l w), ∀ᵐ x ∂S.μ, ∀ g ∉ (tsupport γ)⁻¹ * tsupport ψ, IsRun 𝒰 h C o w T → ∀ A U, IsLineAt C o (S.place x) A → IsValue o (S.place x) w T U →
      IntegrablyTransversal A Spans 1 U ψ γ {g}ᶜ := by
  refine eventually_forall_of_locally (l := (late 𝒰 (l w)).curry (ae S.μ)) (A := ((tsupport γ)⁻¹ * tsupport ψ)ᶜ) (p := fun g y => IsRun 𝒰 h C o w y.1 →
    ∀ A U, IsLineAt C o (S.place y.2) A → IsValue o (S.place y.2) w y.1 U → IntegrablyTransversal A Spans 1 U ψ γ {g}ᶜ) fun g out => ?_
  obtain ⟨O, V, op, op', sub, mem, dis⟩ := (γ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport).separation_of_notMem out
  obtain ⟨σ, s, t, k⟩ := b.step S p m n le op sub
  obtain ⟨N, nhd, sub⟩ := compact_open_separated_mul_left σ.hasCompactSupport op t
  obtain ⟨α, a, small, one⟩ := b.bump isCompact_singleton isOpen_interior (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (inv_mem_nhds_one G nhd))) 1
  obtain ⟨w', lt, le'⟩ := ((eventually_gt_atTop γ.mass).and (eventually_ge_atTop (σ.mass + α.mass))).exists
  have p' := γ.mass_nonneg.trans_lt lt
  obtain ⟨σ', -, t', k'⟩ := b.step S p' s a le' op ((Set.mul_subset_mul_right (Set.inv_subset.2 (small.trans interior_subset))).trans sub)
  obtain ⟨w'', lt', lt''⟩ := ((eventually_gt_atTop α.mass).and (eventually_gt_atTop σ'.mass)).exists
  refine ⟨V, op'.mem_nhds mem, eventually_curry_iff.2 ((k w' lt).mono fun T k => ?_)⟩
  by_cases r : IsRun 𝒰 h C o w T; swap
  · exact .of_forall fun _ _ _ _ => r.elim
  obtain ⟨T', ⟨r', d⟩, k, k'⟩ := ((b.frequently_run p' (Set.countable_iUnion fun j => (T j).countable)).and_eventually (k.and (k' w'' lt'))).exists
  obtain ⟨T'', ⟨r'', d'⟩, k'⟩ := ((b.frequently_run (α.mass_nonneg.trans_lt lt') (Set.countable_iUnion fun j => (T' j).countable)).and_eventually k').exists
  filter_upwards [k r r' d, k' r' r'' d', r'.ae_value S, r''.ae_value S] with x k k' ⟨U', u'⟩ ⟨U'', u''⟩ g mem _ _ A U l u
  exact ⟨U', l.mem r' u', U'', l.mem r'' u'', σ, σ', α, by rwa [u.sites, u'.sites], by rwa [u'.sites, u''.sites], by simp [u'.unit, u'.width, p'.ne'],
    u'.width ▸ lt, u''.width ▸ lt'', one_pos.trans_le (one 1 rfl), t'.trans (by simpa using dis.notMem_of_mem_right mem), by simpa using k A U U' l u u',
    by simpa using k' A U' U'' l u' u''⟩

end Bases
end Grand.Value
