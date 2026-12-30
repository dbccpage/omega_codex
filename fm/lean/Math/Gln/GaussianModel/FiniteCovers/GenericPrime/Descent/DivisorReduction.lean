import Gln.GaussianModel.FiniteCovers.Probes.Defs
import Gln.GaussianModel.FiniteCovers.Square.SubspaceSections
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Main

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Graphs MeasureTheory Filter Topology
open Set hiding pair_comm

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

theorem in_add [CompleteSpace α] {P : α → Prop} (c : IsClosed {a | P a}) (bot : P ⊥) (sup : ∀ a b, P a → P b → P (a ⊔ b)) {y z : GaussianFoundations.Flag α}
    (h : ∀ a b, P (y a ⊓ z b)) : (y + z).In P := by
  refine in_of_ae _ c ((meas_le_ae_eq_meas_lt (joint y z) volume fun p => p.1 + p.2).mono fun t e => ?_)
  have l := tendsto_lub fun a : ℚ => y a ⊓ z (t - a)
  rw [← eq_of_le_of_rk_le (b := (y + z) t) (lub_le (Y := fun a : ℚ => y a ⊓ z (t - a)) fun a => inf_le_add y z (by simp))]
  · exact c.mem_of_tendsto l (.of_forall fun s => Finset.sup_induction bot (fun a p b => sup a b p) fun _ _ => h ..)
  rw [rk_add, measureReal_def, show joint y z _ = _ from e, ← measureReal_def]
  refine (measureReal_mono (s₂ := {p : ℝ × ℝ | ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2}) fun p (h : t < p.1 + p.2) => ?_).trans (tendsto_nhds_unique ?_ (tendsto_rk l)).le
  · obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show t - p.2 < p.1 by linarith)
    exact ⟨a, h2.le, by linarith⟩
  simp only [← joint_finsetSup]
  refine tendsto_real _ (fun _ => by measurability) fun p => ?_
  by_cases h : ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2
  · exact (eventually_ge_atTop {h.choose}).mono fun s m => iff_of_true ⟨h.choose, m (Finset.mem_singleton_self _), h.choose_spec⟩ h
  · exact .of_forall fun _ => iff_of_false (fun ⟨a, _, k⟩ => h ⟨a, k⟩) h

theorem pair_le_pair {y z : GaussianFoundations.Flag α} {y' z' : GaussianFoundations.Flag β} (a : y'.law = y.law) (b : z'.law = z.law)
    (l : ∀ s t, rk (y s ⊓ z t) ≤ rk (y' s ⊓ z' t)) : pair y z ≤ pair y' z' := by
  refine (integrates_pair y z).le (integrates_pair y' z') fun t => sub_le_sub ((integrates_meanOn ..).le (integrates_meanOn ..) fun s => ?_) ?_
  · rw [← law_Ici z, ← law_Ici z', b]; linarith [l s t]
  · rw [Flag.mean, a, Flag.mean]

theorem pair_sub_le [CompleteSpace α] (m m' R A : GaussianFoundations.Flag α) :
    pair A m' + pair R m' - ‖A‖ ^ 2 / 2 - d2 (m + R) (m' + R) * (‖A‖ + ‖R‖) ≤ pair (A + R) m := by
  have a := (abs_le.1 (abs_pair_sub_le (m + R) m (A + R))).2
  have b := (abs_le.1 (abs_pair_sub_le (m + R) (m' + R) (A + R))).1
  have c := le_pair_add_left m' R (A + R)
  have d := le_pair_add_right m' A R
  have e := d2_sq (R + A) R
  have f := mul_le_mul_of_nonneg_left (Flag.norm_add_le A R) (d2_nonneg (m + R) (m' + R))
  rw [d2_add_self] at a e
  rw [add_comm R, pair_comm] at e
  rw [pair_comm A, pair_comm R, pair_comm (A + R)]
  nlinarith [sq_nonneg (‖A + R‖ - ‖R‖)]
end

variable {L : Lin} [World L] {x : ℝ} {X Y N : L.Sub Unit}

def Ample (x : ℝ) (X : L.Sub Unit) : Prop := ∀ Y, Bdl Y → Bdl (X ⊔ Y) ∧ ht (X ⊔ Y) ≤ ht Y + x * exc X Y

theorem isClosed_ample (x : ℝ) : IsClosed {X : L.Sub Unit | Ample x X} := by
  refine IsSeqClosed.isClosed fun A X h t Y b => ?_
  have k (c) (l : ht Y + x * exc X Y < c) : Bdl (X ⊔ Y) ∧ ht (X ⊔ Y) ≤ c :=
    (Degrees.closed c).mem_of_tendsto (t.sup_nhds tendsto_const_nhds) <|
      ((((by fun_prop : Continuous fun X => ht Y + x * exc X Y).tendsto X).comp t).eventually_le_const l).mono fun n l =>
        ⟨(h n Y b).1, (h n Y b).2.trans l⟩
  exact ⟨(k _ (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun c l => (k c l).2⟩

theorem ample_iff : Ample x X ↔ Bdl X ∧ h0 ⊥ X x ≤ x * rk X - ht X := by
  refine ⟨fun h => ?_, fun ⟨b, h⟩ Y y => ⟨Bdl.sup b y, ?_⟩⟩
  · have b : Bdl X := by simpa using (h ⊥ Bdl.bot).1
    refine ⟨b, h0_le ⟨Bdl.bot, b, bot_le⟩ fun Y y _ l => ?_⟩
    have := (h Y y).2
    rw [sup_eq_left.2 l, excess_of_ge₂ l] at this
    simp only [ht_bot, rk_bot]; linarith
  · have := le_h0 ⟨Bdl.bot, b, bot_le⟩ (Bdl.inf b y) bot_le inf_le_left x
    simp only [ht_bot, rk_bot] at this
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [ht_sup_add_inf b y]

namespace Ample
theorem isBundle_of_ample (h : Ample x X) : Bdl X := (ample_iff.1 h).1

theorem mono {x'} (h : Ample x X) (l : x ≤ x') : Ample x' X := fun Y b => ⟨(h Y b).1, (h Y b).2.trans (by gcongr; simp)⟩

theorem h0_eq (h : Ample x X) : h0 ⊥ X x = x * rk X - ht X :=
  (ample_iff.1 h).2.antisymm (by simpa [neg_add_eq_sub] using le_h0 ⟨Bdl.bot, h.isBundle_of_ample, bot_le⟩ h.isBundle_of_ample bot_le le_rfl x)

theorem sup (h : Ample x X) (k : Ample x Y) : Ample x (X ⊔ Y) := fun A a => by
  obtain ⟨b, l⟩ := k A a
  obtain ⟨c, m⟩ := h _ b
  simp only [exc, sup_assoc] at *
  exact ⟨c, by linarith⟩

theorem inf (p : SmoothingHypothesisPrice L) (h : Ample x X) (n : Neutral N) (i : Indep N X) : Ample x (X ⊓ N) := by
  have := p.h0_le (X := X ⊓ N) ⟨Bdl.bot, n.1, bot_le⟩ (by indep) i bot_le inf_le_right (by simp) 0 x
  rw [h0_neutral Neutral.bot n bot_le, h.h0_eq] at this
  refine ample_iff.2 ⟨Bdl.inf h.isBundle_of_ample n.1, ?_⟩
  rw [i.symm.ht_inf h.isBundle_of_ample n.1, i.symm.rk_inf, n.2]
  simp only [zero_add, max_self, rk_bot] at this; linarith
end Ample

variable [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

structure Gen (x : ℝ) (X : L.Sub Unit) : Prop where
  rat : P.Rat X
  inW : P.IsSubspaceOfW X
  ample : Ample x X

structure Spot (x : ℝ) where
  J : L.Place → ℝ
  w : ℕ
  regular : P.c.Regular J
  pos : 0 < ∫ v, J v
  w_pos : 0 < w
  le : x ≤ w - ∫ v, J v

variable {P} {A B R : L.SubspaceFlag} {U : Set Site}

theorem gen_add (a : A.In (Gen P x)) (r : R.In P.ConstW) (o : A.In (On U ·)) (o' : R.In (On Uᶜ ·)) : (A + R).In (Gen P x) := fun t =>
  ⟨In.add (fun t => (a t).rat) (fun t => P.rat_of_const (r t).1) (isLat_class P.Rat) (P.c.closed_alg _) t,
    In.add (fun t => (a t).inW) (fun t => (r t).2) (isLat_class (On _)) (On.closed _ _) t,
    in_add (isClosed_ample x) (fun Y b => by simpa [exc] using b) (fun _ _ => .sup)
      (fun s t => (a s).ample.inf P.c.square.prices (P.neutral_of_const (r t).1) (On.indep_compl (o s) (o' t)).symm) t⟩

namespace Spot
variable (s : Spot P x)

abbrev μ : ℝ := ∫ v, s.J v
abbrev K : L.Sub Unit := P.van s.w s.J

theorem mul_jetCorank_K (p : 0 ≤ x) : s.w * cork s.K = s.μ := by
  rw [cork, mul_sub, P.rk_van s.w_pos s.regular, max_eq_left (p.trans s.le)]; simp

theorem mul_sh (p : 0 ≤ x) (X) : s.μ * sh s.K X = s.w * exc X s.K := by rw [← s.mul_jetCorank_K p, mul_assoc, corank_mul_share]

theorem sh_Γ (p : 0 ≤ x) (h : Gen P x X) : sh s.K (P.Γ s.w X) = rk X := by
  have e := P.rk_sections s.w_pos h.rat h.inW s.regular (.zero (Z := Z)) le_rfl
  simp only [P.K_zero, P.T_width s.w_pos, inf_top_eq, mass, Pi.zero_apply, integral_zero, sub_zero] at e
  refine mul_left_cancel₀ s.pos.ne' ?_
  rw [s.mul_sh p, excess_eq_rank_sub_rank_inf₂, mul_sub, e, P.rk_Γ s.w_pos h.rat h.inW, (h.ample.mono s.le).h0_eq,
    (h.ample.mono (s.le.trans (sub_le_self _ s.pos.le))).h0_eq]
  ring

theorem excMod_eq (p : 0 ≤ x) (h : Gen P x X) (n : P.ConstW N) :
    excMod s.J X N = s.μ * (rk X - rk (jet s.K (P.Γ s.w X) ⊓ jet s.K N)) := by
  rw [← s.sh_Γ p h, ← rk_jet, ← excess_eq_rank_sub_rank_inf₂, exc, ← jet_sup, rk_jet, rk_jet, mul_sub, s.mul_sh p, s.mul_sh p, ← mul_sub,
    show exc (P.Γ s.w X ⊔ N) s.K - exc N s.K = exc (P.Γ s.w X) (N ⊔ s.K) by simp [exc, sup_assoc]]
  refine le_antisymm ?_ (P.excess_sections_le_excessMod s.w_pos h.rat h.inW h.ample.isBundle_of_ample s.regular n.1 n.2)
  have o := P.off s.w h.rat h.inW
  have l : excMod s.J X N ≤ _ + h1 ⊥ X (_ - s.μ) :=
    (P.F s.w).length_le_excess o.reg h.ample.isBundle_of_ample o.on n.1 (P.off s.w (P.rat_of_const n.1) n.2).on ⟨s.J, s.regular⟩
  rw [P.width s.w_pos, ← P.van_eq] at l
  have := h0_sub_h1 ⊥ X (s.w - s.μ)
  rw [(h.ample.mono s.le).h0_eq, ht_bot, rk_bot] at this
  linarith

theorem rk_top (p : 0 ≤ x) : rk (⊤ : Jets s.K) = 1 :=
  Jets.rk_top fun e => s.pos.ne (by simpa [e] using s.mul_jetCorank_K p)

open Classical in
def red (A : L.SubspaceFlag) : GaussianFoundations.Flag (Jets s.K) :=
  if h : 0 ≤ x ∧ A.In (Gen P x) then
    ofVar (fun t => jet s.K (P.Γ s.w (A t))) (fun _ _ l => (jet _).mono ((P.F _).Γ_mono (A.antitone l))) A.memLp (by simp [s.rk_top h.1])
      fun t => by rw [rk_jet, s.sh_Γ h.1 (h.2 t)]; exact A.law_Ici t
  else 0

variable (p : 0 ≤ x)
include p

theorem red_apply (a : A.In (Gen P x)) (t) : s.red A t = jet s.K (P.Γ s.w (A t)) := by rw [red, dite_eq_left ⟨p, a⟩]; rfl

theorem law_red (a : A.In (Gen P x)) : (s.red A).law = A.law := by rw [red, dite_eq_left ⟨p, a⟩]; exact (law_ofVar ..).trans Measure.map_id'

theorem mean_red (a : A.In (Gen P x)) : (s.red A).mean = A.mean := by rw [Flag.mean, s.law_red p a, Flag.mean]

theorem norm_red (a : A.In (Gen P x)) : ‖s.red A‖ = ‖A‖ := congrArg (fun μ => √(∫ x, x ^ 2 ∂μ)) (s.law_red p a)

theorem pair_le (a : A.In (Gen P x)) (b : B.In (Gen P x)) : pair A B ≤ pair (s.red A) (s.red B) := by
  refine pair_le_pair (s.law_red p a) (s.law_red p b) fun t u => ?_
  have l : rk (s.red A t ⊔ s.red B u) ≤ rk (A t ⊔ B u) := by
    rw [s.red_apply p a, s.red_apply p b, ← jet_sup, rk_jet]
    refine (sh_mono (sup_le ((P.F _).Γ_mono le_sup_left) ((P.F _).Γ_mono le_sup_right))).trans (le_of_mul_le_mul_left ?_ s.pos)
    rw [s.mul_sh p]
    simpa [mul_comm] using
      P.excess_sections_van_le s.w_pos (P.Rat.sup (a t).rat (b u).rat) ((On _).sup (a t).inW (b u).inW) s.regular P.Const.bot (On _).bot
  have e := rk_sup_add_inf (s.red A t) (s.red B u)
  rw [← law_Ici, ← law_Ici, s.law_red p a, s.law_red p b, law_Ici, law_Ici] at e
  linarith [rk_sup_add_inf (A t) (B u)]

theorem d2_le (a : A.In (Gen P x)) (b : B.In (Gen P x)) : d2 (s.red A) (s.red B) ≤ d2 A B := by
  refine le_of_sq_le_sq ?_ (d2_nonneg ..)
  rw [d2_sq, d2_sq, s.norm_red p a, s.norm_red p b]; linarith [s.pair_le p a b]

omit s in
theorem gen_const (n : P.ConstW N) : Gen P x N :=
  have k := P.neutral_of_const n.1
  ⟨P.rat_of_const n.1, n.2, ample_iff.2 ⟨k.1, by simpa [k.2] using h0_bot_le k.1 p⟩⟩

theorem red_const (r : R.In P.ConstW) : s.red R = R.map (jet s.K) :=
  GaussianFoundations.Flag.ext fun t => by rw [s.red_apply p fun t => gen_const p (r t), P.Γ_const _ (r t).1 (r t).2]; rfl

omit p in
theorem gen_smul {ε : ℝ} (e : 0 < ε) (a : A.In (Gen P x)) : (ε • A).In (Gen P x) := fun t => by rw [Flag.smul_apply _ e]; exact a _

theorem red_smul {ε : ℝ} (e : 0 < ε) (a : A.In (Gen P x)) : s.red (ε • A) = ε • s.red A :=
  GaussianFoundations.Flag.ext fun t => by rw [s.red_apply p (gen_smul e a), Flag.smul_apply _ e, Flag.smul_apply _ e, s.red_apply p a]

theorem red_add (a : A.In (Gen P x)) (r : R.In P.ConstW) (o : A.In (On U ·)) (o' : R.In (On Uᶜ ·)) : s.red (A + R) = s.red A + s.red R := by
  have g := gen_add a r o o'
  have c : R.In (Gen P x) := fun t => gen_const p (r t)
  refine (add_eq (fun t u => ?_) (by simp [s.mean_red p, g, a, c])).symm
  have i {X : L.Sub Unit} (h : On (U ∪ P.sites) X) : Indep X (R u) := On.indep_compl h (by rw [compl_union]; exact On.inter (o' u) (r u).2)
  rw [s.red_apply p a, s.red_apply p g, s.red_const p r]
  refine le_trans ?_ ((jet _).mono ((P.F _).Γ_mono (inf_le_add A R le_rfl)))
  rw [(P.F _).Γ_inf, show (P.F s.w).Γ (R u) = _ from P.Γ_const _ (r u).1 (r u).2]
  change (_ ⊔ s.K) ⊓ (R u ⊔ s.K) ≤ _ ⊔ s.K
  rw [← inf_sup_assoc_of_le _ le_sup_right, Indep.sup_inf (i ((P.F _).on_Γ ((P.sites_le _).trans subset_union_right)
    (On.mono (o t) subset_union_left))) (i (On.mono (P.on_van ..) subset_union_right))]
  exact sup_le (sup_le_sup_left inf_le_left _) le_sup_right

theorem jet_add (a : A.In P.ConstW) (r : R.In P.ConstW) :
    (A + R).In P.ConstW ∧ A.map (jet s.K) + R.map (jet s.K) = (A + R).map (jet s.K) := by
  have c : (A + R).In P.ConstW := fun t => ⟨In.add (fun t => (a t).1) (fun t => (r t).1) (isLat_class P.Const) (P.c.closed_const _) t,
    In.add (fun t => (a t).2) (fun t => (r t).2) (isLat_class (On _)) (On.closed _ _) t⟩
  have m {A : L.SubspaceFlag} (a : A.In P.ConstW) : (A.map (jet s.K)).mean = A.mean := by rw [← s.red_const p a, s.mean_red p fun t => gen_const p (a t)]
  refine ⟨c, add_eq (fun t u => le_trans ?_ ((jet _).mono (inf_le_add A R le_rfl))) (by simp [m, a, r, c])⟩
  change (A t ⊔ s.K) ⊓ (R u ⊔ s.K) ≤ A t ⊓ R u ⊔ s.K
  simpa using (inf_sup_pow (On.indep_compl (P.on_van s.w s.J) (a t).2).symm (On.indep_compl (P.on_van s.w s.J) (r u).2).symm).ge

theorem d2_jet_add_le (a : A.In P.ConstW) (b : B.In P.ConstW) (r : R.In P.ConstW) :
    d2 (A.map (jet s.K) + R.map (jet s.K)) (B.map (jet s.K) + R.map (jet s.K)) ≤ d2 (A + R) (B + R) := by
  obtain ⟨c, e⟩ := s.jet_add p a r
  obtain ⟨d, f⟩ := s.jet_add p b r
  rw [e, f, ← s.red_const p c, ← s.red_const p d]
  exact s.d2_le p (fun t => gen_const p (c t)) fun t => gen_const p (d t)

theorem le_pair_jet (a : A.In P.ConstW) (b : B.In P.ConstW) : pair A B ≤ pair (A.map (jet s.K)) (B.map (jet s.K)) := by
  rw [← s.red_const p a, ← s.red_const p b]
  exact s.pair_le p (fun t => gen_const p (a t)) fun t => gen_const p (b t)

end Spot
end FiniteCoverTheory.Generic.Descent
