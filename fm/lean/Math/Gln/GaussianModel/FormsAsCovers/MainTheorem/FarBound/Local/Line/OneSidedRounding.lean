import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.RoundingRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] (A : Language.Rich 𝔸) (K N : ℕ) (h : G) (η : ℝ) (s : G → B) (M : GrMod 𝒜 (Spaces R)) (E : 𝔸.Mod R) {a b g o : G}

def upTo : Set G := {a | a ∈ A.nef ∧ K • h - a ∈ A.nef}

structure IsRounding : Prop where
  thick : Tendsto (fun θ : ℝ => loss h (θ • h) (s (θ • h)) E) (𝓝[>] 0) (𝓝 0)
  kill {y : Form 𝒜} : Dom A ((K : ℝ)⁻¹ • h) y.g → (∀ a b, M.act a b y.x = 0) → Kills y (𝟙 E.obj)
  near : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), ∀ a ∈ upTo A N h, IsIso (u.app a) ∧ isoError (v.app a) + irreg E a ≤ η

variable {A K N h η s M E}

theorem upTo_add (nef : h ∈ A.nef) {L} (u : a ∈ upTo A K h) (v : b ∈ upTo A N h) (l : K + N ≤ L) : a + b ∈ upTo A L h :=
  ⟨add_mem u.1 v.1, nef_trans (nef_sub nef l) (by convert add_mem u.2 v.2 using 1; module)⟩

theorem nsmul_upTo (nef : h ∈ A.nef) (l : N ≤ K) : N • h ∈ upTo A K h := ⟨nsmul_mem nef N, nef_sub nef l⟩

theorem upTo_mono (nef : h ∈ A.nef) (l : N ≤ K) : upTo A N h ⊆ upTo A K h := fun _ m => ⟨m.1, nef_trans (nef_sub nef l) m.2⟩

variable (r N) in
theorem exists_rounding [NeZero r] : ∃ C : ℕ, ∀ K ≥ C, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸] (M : l.Mod) (s) (m) {η}, 𝔸.h = l.h → (∀ a ∈ upTo l.A K l.h, koszulHomologyLength₃ 𝔸 M a ≤ η ∧
    len (M.obj a) ≤ m ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, isoError (M.act a (a + θ • l.h) ((s : l.G → _) (θ • l.h))) ≤ m * θ) → ∃ E, IsRounding l.A K N l.h (C * η) s M E := by
  obtain ⟨L, pos, bare⟩ := ((eventually_gt_atTop 0).and (exists_bare r N)).exists
  refine ⟨N + L, fun K far l 𝔸 _ M s m η e all => ?_⟩
  have nef := l.ample.nef
  have η0 := koszulHomologyLength_nonneg₂.trans (all _ (nsmul_upTo nef le_rfl)).1
  obtain ⟨E, q⟩ := bare l 𝔸 e M
  obtain ⟨Z, u, v, k⟩ := q.near
  refine ⟨E, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (loss_nonneg ..), fun ε p => ?_⟩,
    fun {y} dom z => Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) (q.kill y (dom.of_le nef (inv_anti₀ (Nat.cast_pos.2 pos) (Nat.cast_le.2 (by omega)))) fun _ _ => z ..)),
    Z, u, v, fun a i => (k a i.1 i.2).imp_right fun k => (k η fun n l => ⟨(all _ (nsmul_upTo nef (by omega))).1, (all _ (upTo_add nef i (nsmul_upTo nef l.le) far)).1⟩).trans
      (by gcongr; simp)⟩
  have thin c (w : c ∈ l.window L) := (all c (upTo_mono nef (by omega) ⟨sub_add_cancel c _ ▸ add_mem w.1 nef, w.2⟩)).2
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_mul_le (2 * L * m) (half_pos p)] with θ i small
  refine (q.loss (η := m * θ) (m := m) _ i.1.le i.2 (.of_abs nef (abs_of_pos i.1).le) (thin · · |>.1) fun c w _ => ?_).trans_lt (by linarith only [small, p])
  linarith only [(isoError_eq _).ge.trans ((thin c w).2 θ i), rank_le_src (M.act c (c + θ • l.h) (s (θ • l.h)))]

namespace IsRounding
variable (q : IsRounding A K N h η s M E)
include q

theorem len_le (i : a ∈ upTo A N h) : len (M.obj a) ≤ E.obj.chi a + η ∧ Tests.Mods.row E a ≤ len (M.obj a) + η := by
  obtain ⟨Z, u, v, k⟩ := q.near
  obtain ⟨_, k⟩ := k a i
  have := neg_le_of_abs_le (Frame.abs_chi_le E a)
  rw [isoError_eq, irreg] at k; rw [irreg] at this
  constructor <;> linarith only [k, len_congr (asIso (u.app a)), this, rank_le_src (v.app a), rank_le_tgt (v.app a)]

theorem twist (i : ∀ a, Dom A g a → a + o ∈ upTo A N h) : IsNear (M.twist o) ((tw _ _ o).obj E) g η A := by
  obtain ⟨⟨Z, u, v, k⟩, ⟨j⟩⟩ := And.intro q.near (Rate.Fast.rows_tw 0 o E)
  refine ⟨_, (GrMod.twistF _ _ o).map u, (GrMod.twistF _ _ o).map v ≫ j.inv, fun a d => ?_⟩
  obtain ⟨_, k⟩ := k _ (i a d)
  have : IsIso (j.inv.app a) := ((GrMod.eval _ _ a).mapIso j).isIso_inv
  change isoError (u.app _) + isoError (v.app _ ≫ j.inv.app a) + _ ≤ _
  grw [isoError_comp_le, isoError_of_isIso (u.app _), isoError_of_isIso (j.inv.app a), Frame.irreg_tw, zero_add, add_zero, k]

theorem thick_tw [Algebra ℚ R] (am : IsAmple A h) (o) : Tendsto (fun θ : ℝ => loss h (θ • h) (s (θ • h)) ((tw _ _ o).obj E)) (𝓝[>] 0) (𝓝 0) :=
  let ⟨x, dom⟩ := Lift.exists_dom am o; squeeze_zero (fun _ => loss_nonneg ..) (fun _ => loss_tw am.nef dom ..) (by simpa using q.thick.const_mul (cost r x))

end IsRounding
end

section
variable {P A A' : Type} [Ring A] [Ring A'] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} (F' : Tests.Filtration S d A') {H : S.Convex} {h a : S.under H}

theorem dom_same (k : Dom (F.rich H) h a) : Dom (F'.rich H) h a := ⟨k.1, k.2⟩

theorem upTo_same {K} (k : a ∈ upTo (F.rich H) K h) : a ∈ upTo (F'.rich H) K h := ⟨k.1, k.2⟩

theorem ample_same (k : IsAmple (F.rich H) h) : IsAmple (F'.rich H) h := k.imp fun _ => id

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' N K c : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {h a b g o : Deg H'} {m η ε : ℝ}
  {M : SecMod R X' H'} {E : (X'.self.all.axes H').Mod R}

local notation "𝐀" => X'.self.all.rich H'

variable (M o) in
def SecMod.twist : SecMod R X' H' where
  obj a := M.obj (a + o)
  act _ _ := M.act _ _
  one _ := M.one _
  add u v := M.add (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])
  mul u v := M.mul (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])

variable (M o) in
def SecMod.groundTwist : M.ground.twist o ≅ (M.twist o).ground := Hom.isoMk' (fun _ => .refl _) fun a b x m =>
  (Category.comp_id _).trans ((show M.ground.act (a + o) (b + o) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])).trans
    ((Category.id_comp _).trans (show (M.twist o).ground.act a b x = _ from GrMod.mk'_act m)).symm)

variable (M o) in
def SecMod.sharpTwist {U : Ultrafilter _} (r : IsRetraction X' U) (J : Power R U) : (M.sharp r J).twist o ≅ (M.twist o).sharp r J := Hom.isoMk' (fun _ => .refl _) fun a b x m =>
  (Category.comp_id _).trans ((show (M.sharp r J).act (a + o) (b + o) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])).trans
    ((Category.id_comp _).trans (show ((M.twist o).sharp r J).act a b x = _ from GrMod.mk'_act m)).symm)

theorem SecMod.ground_one (pos : 0 ≤ g.1) : M.ground.act a (a + g) (X'.self.all.of g 1) = M.act a (a + g) 1 :=
  (GrMod.mk'_act (by rw [add_sub_cancel_left]; exact of_mem ..)).trans (by rw [value_of (X'.self.all.one pos), map_one X'.self.fn])

variable (M h K m η) in
structure IsEven : Prop where
  ample : IsAmple 𝐀 h
  nonneg : 0 ≤ h.1
  len_le : ∀ j ≤ d', len (M.obj (j • h)) ≤ m
  flaw_le (𝔸) [Same (X'.self.all.axes H') 𝔸] : 𝔸.h = h → ∀ a ∈ upTo (X'.self.all.rich H') K h, koszulHomologyLength₃ 𝔸 M.ground a ≤ η
  thin : ∃ A, ∀ a ∈ upTo (X'.self.all.rich H') K h, len (M.obj a) ≤ A ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, isoError (M.act a (a + θ • h) 1) ≤ A * θ

set_option maxHeartbeats 600000 in
variable (d' N) in
theorem exists_roundings : ∃ C : ℕ, ∀ K ≥ C, ∀ {P' R : Type} [Divisors P'] [Ring R] [Algebra ℚ R] [BigLength R] {X' : Summit.Model P' d'} {H'} {M : SecMod R X' H'} {h m η}
    {U : Ultrafilter _} (r : IsRetraction X' U) (J : Power R U), IsEven K h m η M → (∃ E, IsRounding (X'.self.all.rich H') K N h (C * η) (X'.self.all.of · 1) M.ground E) ∧
      ∃ Q, IsRounding (X'.self.wide.rich H') K N h (C * η) (X'.self.wide.of · 1) (M.sharp r J) Q := by
  refine (exists_rounding d' N).imp fun C round K far => ?_
  intro P' R _ _ _ _ X' H' M h m η U r J e
  obtain ⟨𝔸, same, rfl⟩ : ∃ 𝔸, Same (X'.self.all.axes H') 𝔸 ∧ 𝔸.h = h := ⟨e.ample.axes, inferInstance, rfl⟩
  obtain ⟨A, thin⟩ := e.thin
  have pos {θ : ℝ} (i : θ ∈ Set.Ioc 0 1) : 0 ≤ (θ • 𝔸.h).1 := smul_nonneg i.1.le e.nonneg
  have wide := ample_same X'.self.wide e.ample
  let 𝔹 := wide.axesOf (fun i => (Diagonal.PartialClassEmbedding.termMap X' H').alg (𝔸.x i)) (fun i => (Diagonal.PartialClassEmbedding.termMap X' H').alg_mem _ _ (𝔸.mem i)) fun i => term_commute (𝔸.mem i) (𝔸.central i)
  have : Same (X'.self.wide.axes H') 𝔹 := IsAmple.same (𝔸' := 𝔹) wide (noZero_image (termAxes X' H') same.left (Set.forall_mem_range.2 fun i => Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨round K far ⟨⟨X'.self.all.rich H', ⟨R⟩⟩, Frame.moves _ _, 𝔸.h, e.ample, ∅, ∅, ∅⟩ 𝔸 M.ground (X'.self.all.of · 1) A rfl fun a i =>
    ⟨e.flaw_le 𝔸 rfl a i, (thin a i).imp_right fun k θ l => (congrArg isoError (M.ground_one (pos l))).trans_le (k θ l)⟩,
    round K far ⟨⟨X'.self.wide.rich H', ⟨J.S⟩⟩, wideMoves _ _, 𝔸.h, wide, ∅, ∅, ∅⟩ 𝔹 (M.sharp r J) (X'.self.wide.of · 1) A rfl fun a i => ?_⟩
  replace i := upTo_same (F := X'.self.wide) X'.self.all i
  refine ⟨((flaw_eq_flaw_restrict (𝔹 := 𝔸) _ (Diagonal.PartialClassEmbedding.termMap X' H').alg_mem rfl fun _ => rfl).trans ((koszulHomologyLength_eq_of_iso (M.groundIso r J)).trans (J.defect_map₂ ..))).trans_le (e.flaw_le 𝔸 rfl a i),
    (J.len_obj _).trans_le (thin a i).1, fun θ l => ?_⟩
  have := (M.by_one r J (by rw [add_sub_cancel_left]; exact pos l)).trans_le ((thin a i).2 θ l)
  rwa [by', add_sub_cancel_left] at this

theorem IsEven.eventually_le (e : IsEven (K + 2) h m η M) (pos : 0 ≤ g.1) (le : ∃ x : ℝ, g.1 ≤ x • h.1) (p : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, a - h ∈ upTo (X'.self.all.rich H') K h → ∀ b, b - a = θ • g → isoError (M.act a b 1) ≤ ε := by
  have nef := e.ample.nef
  obtain ⟨⟨x, le⟩, ⟨y, dom⟩, A, thin⟩ := And.intro le (And.intro (Lift.exists_dom e.ample g) e.thin)
  obtain ⟨c, c0, u, v⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop x).and (eventually_ge_atTop y))).exists
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le (c + c) one_pos, eventually_mul_le (2 * A * c) p] with θ (z : 0 < θ) room small a i b eq
  have step : θ * c ∈ Set.Ioc 0 1 := ⟨by positivity, by linarith only [room, mul_pos z c0]⟩
  have back : Dom 𝐀 ((1 : ℝ) • h) (b - a - (θ * c) • h) := ((((dom.of_le nef v).sub (.of_abs nef (abs_of_pos c0).le)).smul z.le).congr
    (a := ((c + c) * θ) • h) (by module) (by rw [eq]; module)).of_le nef room
  have x := (thin a (by simpa using upTo_add nef i (nsmul_upTo nef one_le_two) le_rfl)).2 _ step
  have y := (thin (b - (θ * c) • h) ⟨by convert add_mem i.1 back.1 using 1; module, by convert add_mem i.2 back.2 using 1; module⟩).2 _ step
  have one := Diagonal.one_mem_secs_of_nonneg (X := X') (D := (b - a).1) (eq ▸ smul_nonneg z.le pos)
  have rest := Diagonal.one_mem_secs_of_nonneg (X := X') (D := ((θ * c) • h - (b - a)).1) (sub_nonneg.2 <| by
    rw [eq, mul_smul]; exact smul_le_smul_of_nonneg_left (le.trans (smul_le_smul_of_nonneg_right u e.nonneg)) z.le)
  rw [← one_mul (1 : X'.self.Fn), M.mul (b := b) one (by rwa [show a + (θ * c) • h - b = (θ * c) • h - (b - a) by abel])] at x
  rw [sub_add_cancel, ← one_mul (1 : X'.self.Fn), M.mul (b := a) (by rwa [show a - (b - (θ * c) • h) = (θ * c) • h - (b - a) by abel]) one] at y
  exact (isoError_le_outer ..).trans ((add_le_add y x).trans (by linarith only [small]))

end FormsAsCovers.Summit.Far.Line
