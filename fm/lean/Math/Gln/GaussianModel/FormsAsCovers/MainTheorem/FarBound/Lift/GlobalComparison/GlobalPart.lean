import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Macaulay

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Filter Topology Worlds
open Hall (act act_comp)
open FormsAsCovers.Bound.Flat (Values)
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {F : 𝔸.Mod R} {γ η η' w : ℝ}

def widen (y : Axes.Form 𝒜) : Sym A → Sym A
  | .sec x => .sec (x * (y ^ ((numbers r).b - (r + 1))).x)
  | a => a

open Classical in
def prune (𝒰 : Set (Chart A)) : Sym A → Sym A
  | .frac q => if q.1 ∈ 𝒰 then .frac q else .row
  | a => a

theorem reads_prune (P : Part A) {𝒰} (sub : P.D.charts ⊆ 𝒰) : P.family.reads (prune 𝒰) = P.family := by
  unfold Family.reads Part.family
  congr 1; ext V X
  refine congrArg (fun f : Arrows P.D.charts → _ => (P.D.rule V.R).size (P.t V) (parallelFamily fun i => f i ≫ cokernel.π (𝟙 _ - X.e .row))) (funext ?_)
  rintro ⟨⟨x, l⟩, m⟩
  exact List.foldr_ext _ _ _ fun q i _ => by simp only [prune, sub (m q i), ite_true]

theorem widen_one : widen (A := A) 1 = id := by ext (_ | _ | _) <;> simp [widen, show (1 : Axes.Form 𝒜).x = 1 from rfl]

theorem Bridge.ApproximatingChartedClass.exists_near {β : Wider.Bridge A} {T w} (s : β.ApproximatingChartedClass (R := R) T w) (sub : s.D.charts ⊆ s.own) {X : Spaces R} {ω : Sym A → (X ⟶ X)} {e} (n : s.K.Near ω F e)
    (has : s.D.Has F) : ∃ m : s.D.Near (fun a => ω (widen s.y a)) F e, m.fst ≫ s.cross _ F = n.fst ∧ m.snd ≫ s.cross _ F = n.snd := by
  have inv : Inv s.charts F := s.inv_charts n.has.inv ⟨n.has.1, n.has.inv.mono s.sub', n.has.3, n.has.4⟩
  have := isIso_cross inv
  have onto {k} {f : X ⟶ _} (l : len (cokernel f) ≤ e) : len (cokernel (f ≫ CategoryTheory.inv (s.cross k F))) ≤ e := by
    rwa [len_cokernel, rank_comp_mono, len_congr (asIso (s.cross k F)), ← len_cokernel]
  refine ⟨⟨n.fst ≫ CategoryTheory.inv (s.cross _ F), n.snd ≫ CategoryTheory.inv (s.cross _ F), has, fun k m => irreg_far inv k ▸ n.reg k m,
    (reassoc_of% n.row) _, fun x => ((reassoc_of% n.sec _) _).trans ?_, fun f m => ?_, n.onto.imp onto onto, by rw [rank_comp_mono]; exact n.inj⟩, by simp, by simp⟩
  · rw [Category.assoc]; refine n.fst ≫= ?_
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    have e : (s.y ^ ((numbers r).b - (r + 1))).x * (s.y ^ (r + 1)).x = (s.y ^ (numbers r).b).x := congrArg (·.x) (pow_sub_mul_pow s.y (by have := (numbers r).wide; omega))
    rw [LocalClassWithCharts.cross, LocalClassWithCharts.cross, GrMod.act_comp _ (by simpa [s.eq] using (s.y ^ (r + 1)).mem), act_pass _ _ _ (by simp [s.eq]), mul_assoc, e]
  have k : ω (.frac f) ≫ n.fst = n.fst ≫ (cohMap (frac f F)).app _ := by
    have := inv f.1 (s.sub m); have := isIso_act (X := F) (y := f.1.u.cen) (g := f.1.u.g) ((r + 1) • β.far.h) 0
    exact (cancel_mono ((coh 0 F).act _ ((r + 1) • β.far.h + f.1.u.g) f.1.u.cen)).1 <| by
      rw [Category.assoc, Category.assoc]; exact (n.frac f (sub m)).trans (n.fst ≫= inv.frac_act (s.sub m) _).symm
  have c : (cohMap (frac f F)).app _ ≫ CategoryTheory.inv (s.cross (r + 1) F) = CategoryTheory.inv (s.cross (r + 1) F) ≫ (cohMap (frac f F)).app _ := by
    rw [IsIso.eq_inv_comp, cross_comm_assoc]; simp
  simp only [widen, Category.assoc]
  rw [reassoc_of% k, reassoc_of% c, inv.frac_act (s.sub m)]

variable {V V' : Values} {P P' Q : Part A} {y y' : Axes.Form 𝒜} {𝒰 𝒰' : Set (Chart A)} {Z : Ops (Sym A) (Spaces V.R)} {Z' : Ops (Sym A) (Spaces V'.R)}

variable (w P Q y 𝒰) in
structure Under : Prop where
  eq : Q.D.h = P.D.h + y.g
  sub : P.D.charts ⊆ 𝒰 ∧ Q.D.charts ⊆ 𝒰
  small : ∀ c ∈ 𝒰, Dom A ((huge r)⁻¹ • Q.D.h) c.u.g
  tiny : w ∈ Set.Icc 0 (huge r)⁻¹
  close (V : Values) {Y} : P.D.Has Y → Inv 𝒰 Y → Q.D.Has Y → |P.t V Y - Q.t V Y| ≤ w * size P.D.h Y
  roots : ∃ 𝒱 ⊇ P.D.charts, (∀ c ∈ 𝒱, Dom A ((huge r)⁻¹ • P.D.h) c.u.g ∧ Dom A ((huge r)⁻¹ • Q.D.h) c.u.g) ∧ (Flattens 𝒱 y ∨ y ∈ Submonoid.closure (Chart.u '' 𝒱)) ∧
    ∀ (V : Values) (Y : 𝔸.Mod V.R), (Inv 𝒱 Y → Inv 𝒰 Y) ∧ (Inv 𝒰 Y → Q.D.Has Y → Inv 𝒱 Y)

def HasRoots (c : Chart A) : Prop := ∃ᶠ n : ℕ in atTop, ∃ d : Chart A, d.u ^ n = c.u

namespace Under

theorem of_roots {𝒲 : Set (Chart A)} (eq : Q.D.h = P.D.h + y.g) (sub : P.D.charts ⊆ 𝒰 ∧ Q.D.charts ⊆ 𝒰) (small : ∀ c ∈ 𝒰, Dom A ((huge r)⁻¹ • Q.D.h) c.u.g) (tiny : w ∈ Set.Icc 0 (huge r)⁻¹)
    (close : ∀ (V : Values) {Y}, P.D.Has Y → Inv 𝒰 Y → Q.D.Has Y → |P.t V Y - Q.t V Y| ≤ w * size P.D.h Y) (more : ∀ c ∈ 𝒰, ∃ u ∈ Submonoid.closure (Chart.u '' 𝒲), c.u ∣ u)
    (inside : ∀ (V : Values) {Y : 𝔸.Mod V.R}, Inv 𝒰 Y → Q.D.Has Y → Inv 𝒲 Y) (roots : ∀ c ∈ 𝒲, HasRoots c) (flat : Flattens 𝒲 y) : Under w P Q y 𝒰 := by
  have key {h} (ample : IsAmple A h) (g : G) : ∀ᶠ n : ℕ in atTop, Dom A ((huge r)⁻¹ • h) ((n : ℝ)⁻¹ • g) := let ⟨K, d⟩ := exists_dom ample g
    ((tendsto_inv_atTop_nhds_zero_nat.mul_const K).eventually_le_const (by simpa using huge_pos)).mono fun n l =>
      ((d.smul (inv_nonneg.2 n.cast_nonneg)).congr (smul_smul ..) rfl).of_le ample.nef l
  have (c : 𝒲) := ((roots c c.2).and_eventually ((eventually_ne_atTop 0).and ((key P.D.ample c.1.u.g).and (key Q.D.ample c.1.u.g)))).exists
  choose n root pos dom using this
  choose d e using root
  have le : Submonoid.closure (Chart.u '' 𝒲) ≤ .closure (Chart.u '' (P.D.charts ∪ .range d)) := Submonoid.closure_le.2 <| Set.image_subset_iff.2 fun c m =>
    Set.mem_preimage.2 (e ⟨c, m⟩ ▸ Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_image_of_mem _ (.inr ⟨_, rfl⟩))) _)
  refine ⟨eq, sub, small, tiny, close, P.D.charts ∪ .range d, Set.subset_union_left, ?_, .inl (flat.imp fun _ => .imp_left (@le _)), fun V Y =>
    ⟨fun k c m => let ⟨_, i, d⟩ := more c m; isIso_sec.2 ((divides_of d).inverts (isIso_sec.1 (k.isIso (le i)))), fun k far => ?_⟩⟩ <;> rintro c (m | ⟨c, rfl⟩)
  · exact ⟨P.D.small _ (.inl ⟨c, m, rfl⟩), small c (sub.1 m)⟩
  · simpa [← e c, ← Nat.cast_smul_eq_nsmul ℝ, pos] using dom c
  · exact k c (sub.1 m)
  exact isIso_sec.2 ((divides_of (e c ▸ dvd_pow_self _ (pos c))).inverts (isIso_sec.1 (inside V k far c c.2)))

variable (h : Under w P Q y 𝒰)

variable (η Z) in
def Holds : Prop := ∃ F, Nonempty ((more Q.D h.sub.2 h.small).Near Z.e F η) ∧ P.D.Has F ∧ w * size P.D.h F ≤ η

abbrev localClassOfGlobalPart (U : Values) : (Wider.Bridge.mk Q.D).ApproximatingChartedClass (Q.t U) w :=
  have k := h.roots.choose_spec
  ⟨⟨P.D, y, h.eq, _, 𝒰, k.1, h.sub.2, (k.2.1 · · |>.1), fun c m => m.elim (k.2.1 c · |>.2) (h.small c), k.2.2.1⟩, P.t U, P.test U, (k.2.2.2 U _).1,
    (k.2.2.2 U _).2, fun x i => h.close U x ((k.2.2.2 U _).1 i)⟩

include h in
theorem self : Under w Q Q 1 𝒰 := ⟨(add_zero _).symm, ⟨h.sub.2, h.sub.2⟩, h.small, h.tiny, fun _ _ _ _ _ => by simpa using mul_nonneg h.tiny.1 (size_nonneg ..),
  𝒰, h.sub.2, fun c m => ⟨h.small c m, h.small c m⟩, .inr (one_mem _), fun _ _ => ⟨id, fun k _ => k⟩⟩

variable {h}

theorem Holds.self (x : h.Holds η Z) : h.self.Holds η Z := x.imp fun F ⟨⟨n⟩, _, l⟩ =>
  have far : Q.D.Has F := ⟨n.has.1, n.has.inv.mono h.sub.2, n.has.3, n.has.4⟩
  have e : size Q.D.h F = size P.D.h F := Bridge.size_far (s := (h.localClassOfGlobalPart V).toLocalClassWithCharts) ((h.localClassOfGlobalPart V).inv_charts n.has.inv far)
  ⟨⟨n⟩, far, by rwa [e]⟩

include h in
theorem abs_sub_le_mul_size {F : 𝔸.Mod V.R} (has : P.D.Has F) (inv : Inv 𝒰 F) (far : Q.D.Has F) : |P.expectedLength F - Q.expectedLength F| ≤ w * size P.D.h F := by
  have e : charge Q.D.h F = charge P.D.h F := Bridge.charge_far (s := (h.localClassOfGlobalPart V).toLocalClassWithCharts) ((h.localClassOfGlobalPart V).inv_charts inv far)
  unfold Part.expectedLength
  rw [e, add_sub_add_left_eq_sub]
  refine le_of_tendsto ((tendsto_test P.test has).sub (tendsto_test Q.test far)).abs ?_
  filter_upwards [eventually_copy F] with W c
  have k := h.close W.U (c.has has) (c.inv inv) (c.has far)
  rwa [c.size, NNReal.coe_one, one_mul] at k

theorem Holds.exists_near (x : h.Holds η Z) : ∃ F, Nonempty (P.D.Near ((reads (widen y) _).obj Z).e F η) ∧ Nonempty (Q.D.Near Z.e F η) ∧ |P.expectedLength F - Q.expectedLength F| ≤ η := by
  obtain ⟨F, ⟨n⟩, has, l⟩ := x
  have far : Q.D.Has F := ⟨n.has.1, n.has.inv.mono h.sub.2, n.has.3, n.has.4⟩
  obtain ⟨m, -⟩ := (h.localClassOfGlobalPart V).exists_near h.sub.1 n has
  exact ⟨F, ⟨m⟩, ⟨⟨n.fst, n.snd, far, n.reg, n.row, n.sec, fun f m => n.frac f (h.sub.2 m), n.onto, n.inj⟩⟩, (h.abs_sub_le_mul_size has n.has.inv far).trans l⟩

theorem Holds.eventually (x : h.Holds η Z) {s : NNReal} (pos : 0 < s) (le : s * η ≤ γ) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, h.Holds γ ((W.ops V s).obj Z) := by
  obtain ⟨F, ⟨n⟩, has, small⟩ := x
  filter_upwards [eventually_copy F s] with W c
  exact ⟨_, ⟨nearOf (c.near n) (𝟙 _) (by rwa [isoError_of_isIso, add_zero])⟩, c.has has, by grw [c.size, mul_left_comm, small, le]⟩

set_option maxHeartbeats 600000 in
theorem Holds.exists_good (x : h.Holds γ Z) : ∃ (g : (h.localClassOfGlobalPart V).Good (10 * γ) (widen y) Z) (n : (more Q.D h.sub.2 h.small).Near Z.e g.F (10 * γ)), g.fst = n.fst := by
  obtain ⟨F, ⟨n⟩, has, small⟩ := x
  have z := n.nonneg
  replace n := nearOf n (𝟙 _) (γ := 10 * γ) (by rw [isoError_of_isIso]; linarith only [z])
  obtain ⟨m, e, -⟩ := (h.localClassOfGlobalPart V).exists_near h.sub.1 n has
  have far : Q.D.Has F := ⟨n.has.1, n.has.inv.mono h.sub.2, n.has.3, n.has.4⟩
  refine ⟨⟨F, m, (h.localClassOfGlobalPart V).inv_charts n.has.inv far, far, small.trans (by linarith only [z]), fun f g => ?_⟩, n, e⟩
  have k := reach_graph_le (X := Z) (o := .row) (f := (n.fst ≫ (more Q.D h.sub.2 h.small).act F ·)) n.row (fun i => ⟨wordPoly i.1, by rw [act_wordPoly, n.word i]⟩) f g
  rw [e]
  exact le_add_of_le_of_nonneg (le_of_eq_of_le (congrArg reach (funext fun _ => congrArg₂ biprod.lift (Category.assoc ..) (Category.assoc ..))) k) (by linarith only [z])

set_option maxHeartbeats 600000 in
theorem Holds.joins {h' : Under w P' Q y' 𝒰'} {Z' : Ops (Sym A) (Spaces V.R)} {U} {p : U ⟶ _} {p'} (pos : 0 < γ) (x : h.Holds γ Z) (x' : h'.Holds γ Z')
    (tie : IsBond .univ γ p p' Z.e Z'.e) : Joins ((P.family.reads (widen y)).c V) ((P'.family.reads (widen y')).c V) Z Z' p p' γ (huge r * γ) := by
  obtain ⟨⟨g, n, e⟩, g', n', e'⟩ := And.intro x.exists_good x'.exists_good
  obtain ⟨K, k, big, le⟩ := exists_large (X := Z) (X' := Z') (o := .row) (𝓐 := .univ) (p := p) (p' := p') (s := n.snd) (s' := n'.snd)
    (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (n.fst ≫ Q.D.act g.F ·)))
    (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (n'.fst ≫ Q.D.act g'.F ·))) pos tie trivial n.row n'.row fun z => by
      induction z using Multiset.induction with
      | empty => exact ⟨0, by simp⟩
      | cons i z ih =>
        obtain ⟨a, -, u, v⟩ := ih
        refine ⟨wordPoly i.1 + a, trivial, ?_⟩
        simp only [← Multiset.singleton_add, map_add, u, v, Preadditive.add_comp, act_wordPoly]
        exact ⟨by simpa using (n.word ⟨i.1, (h.sub.2 <| i.2 · ·)⟩).symm, by simpa using (n'.word ⟨i.1, (h'.sub.2 <| i.2 · ·)⟩).symm⟩
  refine Wider.Bridge.joins_lifts_of_related (Q.test _) h.tiny pos g g' tie.1 tie.2 k (by linarith) (le_trans (Among.le fun _ _ z i => ?_) (le.trans (add_le_add le_rfl (by linarith))))
  rw [e, e']; simpa using z {i}

theorem Holds.bonds {h' : Under w P' Q y' 𝒰'} (x : h.Holds η Z) (x' : h'.Holds η' Z') : Bonds .univ (P.family.reads (widen y)) (P'.family.reads (widen y')) η η' Z Z' :=
  fun _ _ _ p p' pos l l' => ((x.eventually p l).and (x'.eventually p' l')).mono fun _ k _ _ _ => k.1.joins pos k.2

theorem Holds.bonds_far (x : h.Holds η Z) : Bonds .univ (P.family.reads (widen y)) Q.family η η Z Z := by
  have := x.bonds x.self; rwa [widen_one] at this

end Under

theorem bonds_self (x : ∃ F, Nonempty (P.D.Near Z.e F η)) (x' : ∃ F, Nonempty (P.D.Near Z'.e F η')) : Bonds .univ P.family P.family η η' Z Z' := by
  have small (c m) := P.D.small _ (.inl ⟨c, m, rfl⟩)
  have h : Under 0 P P 1 P.D.charts := ⟨(add_zero _).symm, ⟨le_rfl, le_rfl⟩, small, ⟨le_rfl, (inv_pos.2 huge_pos).le⟩, by simp, _, le_rfl, fun c m => ⟨small c m, small c m⟩,
    .inr (one_mem _), fun _ _ => ⟨id, fun k _ => k⟩⟩
  have key {V : Values} {Z : Ops (Sym A) (Spaces V.R)} {η} (x : ∃ F, Nonempty (P.D.Near Z.e F η)) : h.Holds η Z := x.imp fun _ ⟨n⟩ => ⟨⟨n⟩, n.has, (zero_mul _).trans_le n.nonneg⟩
  have := (key x).bonds (key x'); rwa [widen_one] at this

end FormsAsCovers.Summit.Far.Lift.Wider
