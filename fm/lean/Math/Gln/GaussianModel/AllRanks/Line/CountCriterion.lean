import Gln.GaussianModel.AllRanks.Line.RankTransfer
import Gln.GaussianModel.AllRanks.Line.PolynomialLine
import Gln.GaussianModel.AllRanks.ShtukaField.Invariant

noncomputable section
namespace Grand.SameCounts
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Line Equiv Lin.Sub

variable {K k k' : Lin} [Tensor K] [Tensor k] [Tensor k'] [Complete k'] {B Λ J : Type} {j : SitedFieldEmbedding K k} {j' : SitedFieldEmbedding K k'} {M : B → Λ → k.Sub Unit} {M' : B → Λ → k'.Sub Unit}
  (h : SameCounts j M j' M')
include h

theorem rk_lattice {A : Type} [Fintype A] (frame : J → A) (kind : A → B) (label : J → Λ) (g g' : A → Perm Site)
    (i : ∀ a b, frame a ≠ frame b → Indep (perm (g (frame a)) (M (kind (frame a)) (label a))) (perm (g (frame b)) (M (kind (frame b)) (label b))) ∧
      Indep (perm (g' (frame a)) (M' (kind (frame a)) (label a))) (perm (g' (frame b)) (M' (kind (frame b)) (label b)))) {p}
    (m : p ∈ latticeClosure (Set.range fun a => (perm (g (frame a)) (M (kind (frame a)) (label a)), perm (g' (frame a)) (M' (kind (frame a)) (label a))))) :
    rk p.2 = rk p.1 := by
  obtain ⟨e, o, a, b⟩ : ∃ e : Formula K Unit J Unit, On ∅ e.rel ∧ p.1 = e.eval j (fun _ a => perm (g (frame a)) (M (kind (frame a)) (label a))) (fun _ => 1) ∧
      p.2 = e.eval j' (fun _ a => perm (g' (frame a)) (M' (kind (frame a)) (label a))) fun _ => 1 := by
    induction m using latticeClosure_sup_inf_induction with
    | mem p m =>
      obtain ⟨a, rfl⟩ := m
      refine ⟨⟨⟨Unit, Unit, id, id, fun _ => a⟩, relOfMat 1⟩, (On ∅).relOfMat, ?_, ?_⟩ <;> ext <;> simp [Formula.eval, spread, Layout.kernels, Unique.forall_iff]
    | sup _ _ _ _ a b =>
      obtain ⟨e, o, a, a'⟩ := a; obtain ⟨e', o', b, b'⟩ := b
      exact ⟨e.sup e', (On ∅).relComp (On ∅).relOfMat ((On ∅).relProd o o'),
        by rw [Formula.eval_sup, ← a, ← b]; rfl, by rw [Formula.eval_sup, ← a', ← b']; rfl⟩
    | inf _ _ _ _ a b =>
      obtain ⟨e, o, a, a'⟩ := a; obtain ⟨e', o', b, b'⟩ := b
      exact ⟨e.inf e', (On ∅).relComp ((On ∅).comap (On ∅).relOfMat) ((On ∅).relProd o o'),
        by rw [Formula.eval_inf, ← a, ← b]; rfl, by rw [Formula.eval_inf, ← a', ← b']; rfl⟩
  let f : Formula K B Λ Unit := ⟨⟨e.Slots, A, (frame <| e.label ·), kind, (label <| e.label ·)⟩, e.rel⟩
  have := h.gap_emb (invariants_const j M ⊥) f
  rw [h.emb_const, f.gap_eq_of_placed (S := ∅) (g := g') ⟨by simp, fun n => (i _ _ n).2⟩ Set.countable_empty (by simp) o,
    f.gap_eq_of_placed (S := ∅) (g := g) ⟨by simp, fun n => (i _ _ n).1⟩ Set.countable_empty (by simp) o] at this
  simpa [a, b, Formula.eval, spread, dist_of_le bot_le] using! this

theorem rk_one (b : B) {p} (m : p ∈ latticeClosure (Set.range fun l => (M b l, M' b l))) : rk p.2 = rk p.1 :=
  h.rk_lattice (fun _ => ()) (fun _ => b) id (fun _ => 1) (fun _ => 1) (by simp) (by simpa using m)

theorem rk_three (b l m n) : rk (M' b l ⊓ M' b m ⊓ M' b n) = rk (M b l ⊓ M b m ⊓ M b n) :=
  have i := (isSublattice_latticeClosure (s := Set.range fun l => (M b l, M' b l))).2
  h.rk_one b (i (i (subset_latticeClosure ⟨l, rfl⟩) (subset_latticeClosure ⟨m, rfl⟩)) (subset_latticeClosure ⟨n, rfl⟩))

theorem rk_kernel (b l) : rk (M' b l) = rk (M b l) := by simpa using h.rk_three b l l l

theorem excess_kernel (b l m) : exc (M' b l) (M' b m) = exc (M b l) (M b m) := by simpa [excess_eq_rank_sub_rank_inf₂, h.rk_kernel] using h.rk_three b l l m

theorem exists_sites {b} (s : TopologicalSpace.IsSeparable (Set.range (M b))) : ∃ S : Set Site, S.Countable ∧ ∀ l, On S (M' b l) := by
  obtain ⟨t, sub, c, d⟩ := s.exists_countable_dense_subset
  choose l e using fun x : t => sub x.2
  choose S n o using fun x => exists_on (M' b (l x))
  have := c.to_subtype
  refine ⟨⋃ x, S x, Set.countable_iUnion n, fun m => (On.closed _).of_dist fun ε p => ?_⟩
  obtain ⟨x, i, d⟩ := Metric.mem_closure_iff.1 (d ⟨m, rfl⟩) ε p
  exact ⟨_, On.mono (o ⟨x, i⟩) (Set.subset_iUnion S _), by simpa only [dist_eq_excess_add_excess, h.excess_kernel, e] using d⟩

variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {T T' : Flagged k G P} {U U' : Flagged k' G P} {b b' : B}

omit h in
variable (M M') in
structure Twin (b : B) (T : Flagged k G P) (U : Flagged k' G P) : Prop where
  width : U.width = T.width
  unit : U.unit = T.unit
  ker (a) : ∃ l, M b l = T.ker a ∧ M' b l = U.ker a

theorem exists_twin (s : TopologicalSpace.IsSeparable (Set.range (M b))) (c : ∀ a, ∃ l, M b l = T.ker a) : ∃ U, Twin M M' b T U := by
  choose l e using c
  obtain ⟨S, c, o⟩ := h.exists_sites s
  have le {a c} (i : T.ker a ≤ T.ker c) : M' b (l a) ≤ M' b (l c) := by rwa [← excess_eq_zero₂, h.excess_kernel, e, e, excess_eq_zero₂]
  refine ⟨⟨⟨fun E => M' b (l (.inl E)), T.width, T.unit, S, T.unit_pos, c, fun _ => o _, fun E => by rw [h.rk_kernel, e]; exact T.rk_K E, fun E E' => ?_⟩,
    fun t => M' b (l (.inr t)), fun _ _ i => le (T.anti i), fun _ => le (T.I_le _), fun _ => o _, fun p => by rw [h.rk_kernel, e]; exact T.rk_I p⟩,
    rfl, rfl, fun a => ⟨l a, e a, by cases a <;> rfl⟩⟩
  exact eq_of_le_of_rk_le (le_inf (le (T.K_anti le_sup_left)) (le (T.K_anti le_sup_right))) <| by
    simpa [h.rk_kernel, e, Flagged.ker, T.K_sup] using (h.rk_three b (l (.inl E)) (l (.inl E)) (l (.inl E'))).le

theorem matches_move_of_disjoint_sites (t : Twin M M' b T U) (t' : Twin M M' b' T' U') {g u u'} (d : Disjoint T.sites (T'.move g).sites)
    (d' : Disjoint (U.move u).sites (U'.move u').sites) : T.Matches (T'.move g) (U.move u) (U'.move u') := by
  choose l x y using t.ker; choose l' x' y' using t'.ker
  have i (a c) := And.intro (On.indep (T.on_ker a) ((T'.move g).on_ker c) d) (On.indep ((U.move u).on_ker a) ((U'.move u').on_ker c) d')
  refine ⟨d, d', t.width, t'.width, fun p m => congrArg₂ _ ?_ (congrArg₂ _ t.unit t'.unit)⟩
  refine h.rk_lattice (J := Bool × _) Prod.fst (cond · b b') (fun a => cond a.1 (l a.2) (l' a.2)) (cond · 1 g) (cond · u u') ?_ (latticeClosure_min ?_ isSublattice_latticeClosure m)
  · rintro ⟨_ | _, a⟩ ⟨_ | _, c⟩ n
    exacts [absurd rfl n, by simpa [x, y, x', y'] using (i c a).imp Indep.symm Indep.symm, by simpa [x, y, x', y'] using i a c, absurd rfl n]
  rintro _ ⟨⟨a, c⟩, rfl⟩
  exact isSublattice_latticeClosure.2 (a := (T.ker a, (U.move u).ker a)) (subset_latticeClosure (Set.mem_range.2 ⟨(true, a), by simp [x, y]⟩))
    (b := ((T'.move g).ker c, (U'.move u').ker c))
    (subset_latticeClosure ⟨(false, c), by simp [x', y']⟩)

theorem twin_eq (t : Twin M M' b T U) {l a c} (e : M b l = T.ker a ⊓ T.ker c) : M' b l = U.ker a ⊓ U.ker c := by
  obtain ⟨m, x, y⟩ := t.ker a; obtain ⟨n, x', y'⟩ := t.ker c
  have r := h.rk_three b m n l; have s := h.rk_three b m m n
  rw [x, x', y, y', ← e, inf_idem] at r; rw [inf_idem, inf_idem, x, x', y, y', ← e] at s
  exact (eq_of_le_of_rk_le inf_le_right (by rw [r, h.rk_kernel])).symm.trans (eq_of_le_of_rk_le inf_le_left (s.trans r.symm).le)

variable [Complete k] [IsRich k] [IsRich k']

theorem exists_line {C : Maass.Curve k G P} [C.IsLine] {o : P} (one : ∀ x, ∃ g : G, g • o = x) {T : B → Frame k G P} (mem : ∀ b, T b ∈ C.frames)
    (widths : ∀ w > 0, ∃ b, (T b).width = w) (range : ∀ b, Set.range (M b) = .range fun a : _ × _ => (T b).K a.1 ⊓ C.KernelAtInfinity (T b) a.2) :
    ∃ (C' : Maass.Curve k' G P) (U : B → Frame k' G P), C'.IsLine ∧ C'.IsFull ∧ ∀ b, U b ∈ C'.frames ∧ (U b).width = (T b).width ∧ (U b).unit = (T b).unit ∧
      ∀ l E e, M b l = (T b).K E ⊓ C.KernelAtInfinity (T b) e → M' b l = (U b).K E ⊓ C'.KernelAtInfinity (U b) e := by
  have sep (b) : TopologicalSpace.IsSeparable (Set.range (M b)) := by
    obtain ⟨_, _, e⟩ := exists_metric G
    have := (continuous_about e (T b) o).fst'.inf (Curve.lineFlaggedFrame (mem b)).continuous_I.snd'
    refine (TopologicalSpace.isSeparable_range this).mono ((range b).trans_subset ?_)
    rintro _ ⟨⟨E, e⟩, rfl⟩
    obtain ⟨ψ, rfl⟩ := E.exists_about (x := o) fun z _ => one z
    exact ⟨(ψ, e), rfl⟩
  have cover (b) : ∀ a, ∃ l, M b l = (Curve.lineFlaggedFrame (mem b)).ker a := Sum.forall.2
    ⟨fun E => (range b).ge ⟨(E, 0), inf_of_le_left (((T b).K_le E).trans (Curve.kernelAtInfty_of_nonpos (mem b) le_rfl).ge)⟩,
      fun e => (range b).ge ⟨(0, e), inf_of_le_right (Curve.kernelAtInfty_le (mem b) e)⟩⟩
  choose U t using fun b => h.exists_twin (sep b) (cover b)
  have wide (w : ℝ) : ∃ b, w ≤ (U b).width := (widths _ (lt_max_of_lt_right (b := w) one_pos)).imp fun b e => by simp [(t b).width, Curve.lineFlaggedFrame, e]
  obtain ⟨C', z, f, all⟩ := Line.exists_curve (J := {U // ∃ b T, T.toFrame ∈ C.full.frames ∧ Twin M M' b T U}) (·.1.toFrame)
    (fun w => let ⟨b, l⟩ := wide w; ⟨⟨_, b, _, ⟨_, mem b, .refl _⟩, t b⟩, l⟩) fun ⟨U, _, T, m, t⟩ ⟨U', _, T', m', t'⟩ =>
      (Site.exists_disjoint U'.countable U.countable).imp fun u d' E E' => let ⟨g, d⟩ := Site.exists_disjoint T'.countable T.countable
        (U.move_one ▸ h.matches_move_of_disjoint_sites t t' (u := 1) (u' := u) d (by rwa [U.move_one])).meet (Curve.meet (C.full.sub_mem m E) (C.full.sub_mem (C.full.move_mem m' g) E') d)
  have u (b) : (U b).toFrame ∈ C'.frames := all ⟨_, b, _, ⟨_, mem b, .refl _⟩, t b⟩
  have cross {V V'} (a : ∃ b g, (U b).move g = V) (a' : ∃ b g, (U b).move g = V') (s : Disjoint V.sites V'.sites) : V.Cross V' ∧ V.Bezout V' := by
    obtain ⟨b, _, rfl⟩ := a; obtain ⟨b', _, rfl⟩ := a'
    obtain ⟨g, d⟩ := Site.exists_disjoint (T b').countable (T b).countable
    have m := Curve.flagged_mem_lineFamily (mem b); have m' := C.lineFamily.move_mem (Curve.flagged_mem_lineFamily (mem b')) g
    exact (h.matches_move_of_disjoint_sites (t b) (t b') d s).transfer (C.lineFamily.cross m m' d) (Curve.bezout_lineFamily m m' d)
  let 𝓕 : Line.Family C' := ⟨{V | ∃ b g, (U b).move g = V}, fun ⟨b, g, e⟩ => e ▸ C'.move_mem (u b) g, fun ⟨b, g, e⟩ u => ⟨b, u * g, by rw [← e, Flagged.move_move]⟩,
    fun p => let ⟨b, e⟩ := widths _ p; ⟨_, ⟨b, 1, rfl⟩, (t b).width.trans e⟩, fun a a' s => (cross a a' s).1⟩
  have := Line.Family.Bezout.isAdditive (𝓕 := 𝓕) (fun _ _ a a' s => (cross a a' s).2) (Curve.IsAdditive.comm C) z
  refine ⟨C', fun b => (U b).toFrame, .of_wide o fun n _ e p pow w => ?_, f, fun b => ⟨u b, (t b).width, (t b).unit, fun l E e a =>
    𝓕.kernelAtInfinity_toFrame ⟨b, 1, (U b).move_one⟩ e ▸ h.twin_eq (t b) (a := .inl E) (c := .inr e) a⟩⟩
  obtain ⟨b, l⟩ := wide w
  obtain ⟨V, v, d, unit, sites⟩ := Curve.IsLine.exists_dilate p pow (mem b) o o
  have zero : V.K 0 = (T b).K 0 := by simpa [show (0 : Profile G).image e = 0 by ext; simp] using d.K 0
  obtain ⟨V', t'⟩ := h.exists_twin (T := ⟨V, C.KernelAtInfinity (T b), Curve.kernelAtInfty_antitone (mem b), zero ▸ Curve.kernelAtInfty_le (mem b), sites ▸ Curve.on_kernelAtInfty (mem b),
    fun p => by rw [unit, d.width, Curve.rk_kernelAtInfty (mem b) p]⟩) (sep b) <| Sum.forall.2 ⟨fun E => by
      obtain ⟨ψ, rfl⟩ := E.exists_about (x := o) fun z _ => one z
      exact (cover b (.inl _)).imp fun _ a => a.trans (d.K ψ).symm, fun e => cover b (.inr e)⟩
  refine ⟨_, u b, l, V'.toFrame, ⟨_, all ⟨_, b, _, v, t'⟩, .refl _⟩, t'.width.trans (d.width.trans (t b).width.symm), fun ψ => ?_⟩
  obtain ⟨l, x, y⟩ := t'.ker (.inl (ψ.about o))
  exact y.symm.trans ((h.twin_eq (t b) (a := .inl _) (c := .inl _) (x.trans ((d.K ψ).trans (inf_idem _).symm))).trans (inf_idem _))

end Grand.SameCounts
