import Gln.GaussianModel.FiniteCovers.Square.LatticeLengths
import Gln.GaussianModel.FiniteCovers.Square.SubspaceSections
import Gln.GaussianModel.Foundations.Existence.Flags.SupermodularFlag

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Sheaf GaussianFoundations.Places FiniteCoverTheory.Square Lin.Sub Filter Topology MeasureTheory Set
open Nullstellensatz (IsShadow shadowOf)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Fintype ι]

structure Lat (P : Plane L Z) (ι : Type) where
  J : ι → L.Place → ℝ
  N : ι → L.Sub Unit
  regular (i) : P.c.Regular (J i)
  coprime : Pairwise fun i j => Coprime (J i) (J j)
  rat (i) : P.Rat (N i)
  bdl (i) : Bdl (N i)
  off (i) : On P.sitesᶜ (N i)

namespace Lat
variable {P : Plane L Z} (Λ : P.Lat ι) {B X Y : L.Sub Unit} {J : L.Place → ℝ} {a x x' : ℝ} {w : ℕ}

def size : ℝ := ∑ i, ∫ v, Λ.J i v

def deg (X : L.Sub Unit) : ℝ := -ht X - ∑ i, excMod (Λ.J i) X (Λ.N i)

def h0 (B : L.Sub Unit) (x : ℝ) : ℝ := ⨆ X : {X : L.Sub Unit // Bdl X ∧ X ≤ B}, Λ.deg X + x * rk X.1

def flag : GaussianFoundations.Flag (L.Sub Unit) := shadowOf (Bdl ·) Λ.deg

def sections (w : ℕ) : L.Sub Unit := inter fun i => P.van w (Λ.J i) ⊔ P.Γ w (Λ.N i)

structure IsStep (x : ℝ) (B : L.Sub Unit) : Prop where
  bdl : Bdl B
  eq : Λ.h0 ⊤ x = Λ.deg B + x * rk B

def sdeg (G : L.Sheaf Unit) : ℝ := -height G - ∑ i, (lenMod (Λ.J i) (G ⊔ sheaf (Λ.N i)) - lenMod (Λ.J i) (sheaf (Λ.N i)))

theorem deg_eq (b : Bdl X) : Λ.deg X = Λ.sdeg (sheaf X) := by
  simp only [deg, sdeg, height_sheaf b, fun i => excMod_eq (Λ.regular i).integrable (Λ.regular i).nonneg b (Λ.bdl i),
    fun i => lenMod_sheaf (Λ.regular i).nonneg (Λ.bdl i)]

theorem sectionDeg_le (G) : Λ.sdeg G ≤ Λ.deg (sat G) := by
  simp only [Λ.deg_eq (isBundle_sat G), sdeg, Finset.sum_sub_distrib, height_sheaf (isBundle_sat G)]
  linarith [ht_sat_add_le (fun i => (Λ.regular i).integrable) (fun i => (Λ.regular i).nonneg) Λ.coprime G fun i => sheaf (Λ.N i)]

theorem deg_supermodular (x : Bdl X) (y : Bdl Y) : Λ.deg X + Λ.deg Y ≤ Λ.deg (X ⊔ Y) + Λ.deg (X ⊓ Y) := by
  have a := Λ.sectionDeg_le (sheaf X ⊔ sheaf Y)
  have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (add_le_add le_rfl (lenMod_mono (Λ.regular i).integrable
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)))).trans
      (lenMod_sup_add_inf (Λ.regular i).integrable (sheaf X ⊔ sheaf (Λ.N i)) (sheaf Y ⊔ sheaf (Λ.N i)))
  rw [Hom.map_sup, sat_sheaf x, sat_sheaf y] at a
  rw [Λ.deg_eq x, Λ.deg_eq y, Λ.deg_eq (Bdl.inf x y), sheaf_inf x y]
  simp only [sdeg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sup_sup_distrib_right] at a b ⊢
  linarith [height_sup_add_inf (sheaf X) (sheaf Y)]

theorem deg_top : Λ.deg ⊤ = -∑ i, (∫ v, Λ.J i v) * (1 - rk (Λ.N i)) := by
  simp [Λ.deg_eq Bdl.top, sdeg, fun i => lenMod_sheaf (Λ.regular i).nonneg (Λ.bdl i), lenMod_top (Λ.regular _).nonneg, mul_sub, mul_comm]

@[simp] theorem deg_bot : Λ.deg ⊥ = 0 := by simp [Λ.deg_eq Bdl.bot, sdeg]

theorem deg_le (X) : Λ.deg X ≤ -ht X := sub_le_self _ (Finset.sum_nonneg fun _ _ => excMod_nonneg ..)

theorem deg_nonpos (b : Bdl X) : Λ.deg X ≤ 0 := (Λ.deg_le X).trans (neg_nonpos.2 (Degrees.ht_nonneg b))

theorem gain : Existence.Flags.Gain (Bdl ·) Λ.deg (-Λ.size) 0 where
  lat := ⟨Bdl.bot, Bdl.top, Bdl.inf, Bdl.sup⟩
  bot := Λ.deg_bot
  add_le := Λ.deg_supermodular
  closed c := IsSeqClosed.isClosed fun x X m t => by
    have k : Continuous fun X => -c - ∑ i, excMod (Λ.J i) X (Λ.N i) := continuous_const.sub (continuous_finsetSum _ fun i _ =>
      continuous_excMod (Λ.regular i).integrable (Λ.regular i).nonneg continuous_id continuous_const)
    have h a (l : _ < a) := (Degrees.closed a).mem_of_tendsto t ((((k.tendsto X).comp t).eventually_le_const l).mono fun n h =>
      ⟨(m n).1, .trans (by have := (m n).2; dsimp [deg] at this ⊢; linarith) h⟩)
    exact ⟨(h _ (lt_add_one _)).1, by unfold deg; linarith [le_of_forall_gt_imp_ge_of_dense fun a l => (h a l).2]⟩
  le b := by simpa using Λ.deg_nonpos b
  ge {A} b := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => excMod_le (Λ.regular i).integrable (Λ.regular i).nonneg ⊤ (Λ.N i) A (Λ.N i)
    simp only [excess_self₃, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, excess_of_ge₂ (le_top (a := A))] at this
    simp only [deg, size, Degrees.ht_top]; linarith [Degrees.ht_nonneg b]

theorem isShadow : IsShadow (Bdl ·) Λ.deg Λ.flag := Λ.gain.isShadow

theorem lawSupportedIn_flag_Icc_neg_size : Λ.flag.LawSupportedIn (Icc (-Λ.size) 0) := Λ.gain.shadowOf_lawSupportedIn

theorem on_flag {S} (h : ∀ i, On S (Λ.N i)) (a) : On S (Λ.flag a) := by
  choose T le c e using h
  refine On.mono (?_ : On (⋃ i, T i) _) (iUnion_subset le)
  refine ⟨_, le_rfl, countable_iUnion c, fun g k => ?_⟩
  have d {X} (b : Bdl X) : Λ.deg (perm g X) = Λ.deg X := by
    refine congrArg₂ (-· - ·) (Invariant.ht_perm g b) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← excMod_perm (Λ.regular i).integrable (Λ.regular i).nonneg g X, e i g fun s m => k s (mem_iUnion_of_mem i m)]
  have b := Λ.isShadow.mem a
  refine eq_of_le_of_rk_le (ge_of_tendsto ((Λ.flag.tendsto_left a).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self))
    (eventually_nhdsWithin_of_forall fun s (l : s < a) => excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)))) (by simp)
  exact nonpos_of_mul_nonpos_right (Λ.gain.mul_exc_le_of_near_max Λ.isShadow (fun _ _ _ _ _ => le_rfl) (Invariant.bdl_perm g b)
    fun B p => by simpa [d b] using Λ.isShadow.max a p) (sub_pos.2 l)

theorem le_h0 (b : Bdl X) (l : X ≤ B) (x) : Λ.deg X + x * rk X ≤ Λ.h0 B x :=
  le_ciSup (f := fun X : {X : L.Sub Unit // Bdl X ∧ X ≤ B} => Λ.deg X + x * rk X.1)
    ⟨Λ.deg (Λ.flag (-x)) + x * rk (Λ.flag (-x)), forall_mem_range.2 fun X => by simpa using Λ.isShadow.max (-x) X.2.1⟩ ⟨X, b, l⟩

theorem h0_le (h : ∀ X, Bdl X → X ≤ B → Λ.deg X + x * rk X ≤ a) : Λ.h0 B x ≤ a :=
  have : Nonempty {X : L.Sub Unit // Bdl X ∧ X ≤ B} := ⟨⟨⊥, Bdl.bot, bot_le⟩⟩
  ciSup_le fun X => h X X.2.1 X.2.2

theorem h0_mono (l : X ≤ B) (l' : x ≤ x') : Λ.h0 X x ≤ Λ.h0 B x' := Λ.h0_le fun Y b k => .trans (by gcongr; simp) (Λ.le_h0 b (k.trans l) x')

theorem isStep (x) : Λ.IsStep x (Λ.flag (-x)) :=
  ⟨Λ.isShadow.mem _, (Λ.h0_le fun _ b _ => by simpa using Λ.isShadow.max (-x) b).antisymm (Λ.le_h0 (Λ.isShadow.mem _) le_top x)⟩

theorem h0_top (x) : Λ.h0 ⊤ x = ∫ s, max (s + x) 0 ∂Λ.flag.law := by
  have e s : max (s + x) 0 = (Ici (-x)).indicator (· + x) s := by simp only [indicator, mem_Ici]; grind
  simp only [e]
  rw [(Λ.isStep x).eq, Λ.isShadow.eq, Flag.meanOn_step, Flag.joint_self, setIntegral_map (measurableSet_le measurable_const measurable_snd)
    (by fun_prop) (by fun_prop), integral_indicator measurableSet_Ici, integral_add Λ.flag.integrable.restrict (integrable_const x),
    setIntegral_const, Flag.law_Ici, mul_comm]; rfl

variable {Λ} in
theorem IsStep.h0_of_ge (h : Λ.IsStep x B) (l : x ≤ x') : Λ.h0 B x' = Λ.h0 ⊤ x + (x' - x) * rk B :=
  (Λ.h0_le fun X b k => by nlinarith [Λ.le_h0 b le_top x, rk_mono k]).antisymm (by linarith [Λ.le_h0 h.bdl le_rfl x', h.eq])

variable {Λ} in
theorem IsStep.h0_of_le (h : Λ.IsStep x B) (l : x' ≤ x) : Λ.h0 B x' = Λ.h0 ⊤ x' :=
  (Λ.h0_mono le_top le_rfl).antisymm <| Λ.h0_le fun X b _ => by
    nlinarith [Λ.le_h0 (Bdl.sup b h.bdl) le_top x, Λ.le_h0 (Bdl.inf b h.bdl) inf_le_right x', Λ.deg_supermodular b h.bdl, h.eq,
      congrArg (x * ·) (rk_sup_add_inf X B), rk_mono (inf_le_left : X ⊓ B ≤ X)]

theorem exists_ideals (X Y : L.Sub Unit) : ∃ (S : Set Site) (I : ι → ℕ → L.Sheaf Unit), P.sites ⊆ S ∧ On S X ∧ On S Y ∧ (∀ i, On S (Λ.N i)) ∧
    (∀ i n, P.c.σ.Dom (I i n)) ∧ (∀ i, TendsTo (I i) (Λ.J i)) ∧ ∀ i n, Lies Sᶜ (I i n) := by
  choose T c e using fun X : L.Sub Unit => Sited.exists_fixed X
  choose I d t l using fun i => Vanishing.exists_dom P.c.σ (Λ.regular i)
    (P.countable_sites.union ((c X).union ((c Y).union (countable_iUnion fun i => c (Λ.N i)))))
  exact ⟨_, I, subset_union_left, ⟨_, by grind, c X, e X⟩, ⟨_, by grind, c Y, e Y⟩,
    fun i => ⟨_, fun s m => .inr (.inr (.inr (mem_iUnion_of_mem i m))), c _, e _⟩, d, t, l⟩

theorem neg_height_le {I : ι → L.Sheaf Unit} {G} (h : G ≤ Finset.univ.inf fun i => sheaf (Λ.N i) ⊔ I i) :
    -height G ≤ Λ.deg (sat G) + ∑ i, lenMod (Λ.J i) (I i) := by
  have := Finset.sum_le_sum fun i m => sub_le_iff_le_add'.2 ((lenMod_mono (Λ.regular i).integrable
    (sup_le (Finset.le_inf_iff.1 h i m) le_sup_left)).trans (lenMod_sup_le (Λ.regular i).integrable ..))
  linarith [show _ - _ ≤ _ from Λ.sectionDeg_le G]

theorem exists_rat (b : P.Rat B) (o : On P.sitesᶜ B) (lt : a < Λ.h0 B x) :
    ∃ Y, P.Rat Y ∧ On P.sitesᶜ Y ∧ Bdl Y ∧ Y ≤ B ∧ a < Λ.deg Y + x * rk Y := by
  obtain ⟨a', l, l'⟩ := exists_between lt
  obtain ⟨X, f, le, near⟩ : ∃ X, Bdl X ∧ X ≤ peak B x ∧ a' < Λ.deg X + x * rk X := by
    contrapose! l'
    refine Λ.h0_le fun X f le => .trans ?_ (l' _ (Bdl.inf f (subbundle_peak B x)) inf_le_right)
    have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      excMod_mono (Λ.regular i).integrable (Λ.regular i).nonneg (inf_le_left : X ⊓ peak B x ≤ X) (le_refl (Λ.N i))
    have m : -ht (X ⊔ peak B x) + x * rk (X ⊔ peak B x) ≤ -ht (peak B x) + x * rk (peak B x) := le_of_not_gt fun h => h.ne
      (by rw [le_antisymm (le_peak (Bdl.sup f (subbundle_peak B x)) (sup_le le (peak_le B x)) ((h0_eq_peak B x).trans_le h.le)) le_sup_right])
    have d := ht_sat_le (sheaf X ⊔ sheaf (peak B x))
    rw [height_sheaf_sup f (subbundle_peak B x), Hom.map_sup, sat_sheaf f, sat_sheaf (subbundle_peak B x)] at d
    unfold deg; linarith [congrArg (x * ·) (rk_sup_add_inf X (peak B x))]
  obtain ⟨S, I, sub, oX, -, oN, d, t, li⟩ := Λ.exists_ideals X X
  obtain ⟨n, big, small⟩ := ((eventually_le_H0 t li f Λ.bdl oX oN near).and
    ((tendsto_finsetSum Finset.univ fun i _ => (t i).lenMod).eventually_lt_const (Finset.sum_const_zero.trans_lt (sub_pos.2 l)))).exists
  let F := sheaf (peak B x) ⊓ Finset.univ.inf fun i => sheaf (Λ.N i) ⊔ I i n
  have dom : P.c.C.sheavesOff P.c.A P.sites F := Class.inf _ (Constants.sheavesOff_sheaf (P.c.reg_of_alg (P.c.square.alg_peak b x)) (on_peak o x))
    (Class.finsetInf _ fun i _ => Class.sup _ (Constants.sheavesOff_sheaf (P.c.reg_of_alg (Λ.rat i)) (Λ.off i))
      ⟨(d i n).1, Lies.mono (li i n) (compl_subset_compl.2 sub)⟩)
  have s := Step_le (bot_le : ⊥ ≤ F) (-x)
  refine ⟨sat (Step ⊥ F (-x)), P.c.reg_le_alg (Constants.regular_sat (images_Step (fun s h k => Constants.regular_step s h k _) bot_le
    (by simpa using Class.bot _) dom.1)), Lies.on_sat (Lies.Step (Class.bot _) dom.2 _), isBundle_sat _,
    ((le_sheaf_iff (subbundle_peak B x)).1 (s.trans inf_le_left)).trans (peak_le B x), ?_⟩
  have e := H0_Step (bot_le : ⊥ ≤ F) (-x)
  simp only [neg_neg, height_bot, Lax.map_bot, rk_bot] at e
  linarith [Λ.neg_height_le (s.trans inf_le_right), big.trans_le (H0_sub_le (F := F) bot_le (inf_le_inf_right _ (sheaf_mono (subbundle_peak B x) le)) x)]

theorem rat_flag (a) : P.Rat (Λ.flag a) := by
  refine (P.c.closed_alg Unit).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨δ, p, near⟩ := Metric.tendsto_nhdsWithin_nhds.1 (Λ.flag.tendsto_left a) _ (half_pos pos)
  obtain ⟨Y, r, -, b, -, l⟩ := Λ.exists_rat (x := δ / 4 - a) (Class.top _) (Class.top _) (sub_lt_self _ (by positivity : 0 < δ / 4 * (ε / 4)))
  have h := Λ.gain.mul_exc_le_of_near_max (s := a - δ / 2) (η := δ / 4) (ε := δ / 4 * (ε / 4)) Λ.isShadow (fun _ _ _ _ _ => le_rfl) b
    fun X f => by linarith [Λ.le_h0 f le_top (δ / 4 - a)]
  have f := Λ.isShadow.mem a
  have k : δ / 4 * exc (Λ.flag a) Y ≤ δ / 4 * (ε / 4) := by
    unfold exc
    linarith [Λ.deg_supermodular f b, Λ.isShadow.max a (Bdl.inf f b), Λ.le_h0 (Bdl.sup f b) le_top (δ / 4 - a),
      congrArg (a * ·) (rk_sup_add_inf (Λ.flag a) Y)]
  rw [mul_le_mul_iff_right₀ (by positivity)] at h k
  have := (excess_le_dist₂ ..).trans_lt (@near (a - δ / 2) (sub_le_self _ (half_pos p).le) (by simpa [abs_of_pos p]))
  exact ⟨Y, r, by rw [dist_eq_excess_add_excess]; linarith [excess_triangle₄ Y (Λ.flag (a - δ / 2)) (Λ.flag a)]⟩

theorem rk_le (n : 0 < w) (l : x ≤ w) (b : P.Rat B) (o : On P.sitesᶜ B) : w * rk (Λ.sections w ⊓ P.Γ w B ⊓ P.T w x) ≤ Λ.h0 B x := by
  let f := P.frame w
  obtain ⟨X, ⟨g, le⟩, e : P.Γ w B = _⟩ := f.exists_Γ B
  obtain ⟨S, I, sub, -, -, -, d, t, li⟩ := Λ.exists_ideals X X
  have lim : Tendsto (fun n => inter fun i => f.sec (I i n) ⊔ P.Γ w (Λ.N i)) atTop (𝓝 (Λ.sections w)) :=
    Tendsto.finset_inf_nhds_apply fun i _ => ((continuous_pack.tendsto _).comp (Vanishing.tendsto_van (d i) (t i) f.k)).sup_nhds tendsto_const_nhds
  refine (le_of_tendsto_of_tendsto' (((by fun_prop : Continuous fun Y => w * rk (Y ⊓ P.Γ w B ⊓ P.T w x)).tendsto _).comp lim)
    ((tendsto_finsetSum Finset.univ fun i _ => (t i).lenMod).const_add (Λ.h0 B x)) fun k => ?_).trans (by simp)
  have dI i : f.Dom (I i k) := ⟨(d i k).1, Lies.mono (li i k) (compl_subset_compl.2 ((P.sites_le w).trans sub))⟩
  have dN i := f.dom_sheaf (P.frame_good w (Λ.rat i) (Λ.off i) (Λ.bdl i))
  have ds i := Class.sup _ (dN i) (dI i)
  have dom (s : Finset ι) := Class.finsetInf (s := s) _ fun i _ => ds i
  refine .trans ?_ ((P.rk_sec_T n (Class.inf _ (dom .univ) (f.dom_sheaf g)) l).trans_le (H0_le bot_le fun G _ h => ?_))
  · rw [Function.comp, sec, f.sec_inf (dom _) (f.dom_sheaf g), e]; gcongr
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => rw [Finset.inf_empty, ← sheaf_top, f.sec_const (Class.top _) (Class.top _)]; exact le_top
    | cons i s _ h =>
      rw [Finset.inf_cons, f.sec_inf (ds i) (dom s)]
      exact le_inf (le_trans (fun _ m => mem_inter.1 m i) (sup_le (f.sec_mono (dI i) (ds i) le_sup_right)
        ((P.Γ_eq_sec w (Λ.rat i) (Λ.off i) (Λ.bdl i)).trans_le (f.sec_mono (dN i) (ds i) le_sup_left)))) h
  · simp only [height_bot, Lax.map_bot, rk_bot]
    linarith [Λ.neg_height_le (h.trans inf_le_left), Λ.le_h0 (isBundle_sat G) (((le_sheaf_iff g.2).1 (h.trans inf_le_right)).trans le) x]

theorem le_rk (n : 0 < w) (l : x ≤ w) (b : P.Rat B) (o : On P.sitesᶜ B) (c : ∀ i, P.Const (Λ.N i)) :
    Λ.h0 B x ≤ w * rk (Λ.sections w ⊓ P.Γ w B ⊓ P.T w x) := by
  refine le_of_forall_lt fun a lt => ?_
  obtain ⟨Y, r, k, f, le, near⟩ := Λ.exists_rat b o lt
  have a := (P.F w).rk_Γ_T Y (P.le_width n l) (P.off w r k)
  have s : w * exc (P.Γ w Y ⊓ P.T w x) (Λ.sections w) ≤ ∑ i, excMod (Λ.J i) Y (Λ.N i) := by
    have (X : L.Sub Unit) (K : ι → L.Sub Unit) : exc X (inter K) ≤ ∑ i, exc X (K i) :=
      (excess_mono₃ (fun _ m => mem_inter.2 fun _ => m) le_rfl).trans (excess_inter_le_sum (fun _ => X) K)
    grw [sections, this, Finset.mul_sum]; gcongr with i
    grw [← P.excess_sections_le_excessMod n r k f (Λ.regular i) (c i) (Λ.off i), P.Γ_const w (c i) (Λ.off i), sup_comm, inf_le_left]
  have m : w * rk (P.Γ w Y ⊓ P.T w x ⊓ Λ.sections w) ≤ w * rk (Λ.sections w ⊓ P.Γ w B ⊓ P.T w x) := by
    rw [inf_comm, ← inf_assoc]; gcongr; exact (P.F w).Γ_mono le
  have h := GaussianFoundations.le_h0 (isSubbundlePair_bot f) f bot_le le_rfl x
  rw [excess_eq_rank_sub_rank_inf₂] at s; rw [P.width n] at a; rw [ht_bot, rk_bot] at h; rw [deg] at near
  linarith

def twist (r : P.c.Regular J) (d : ∀ i, Coprime (Λ.J i) J) : P.Lat (Option ι) where
  J i := i.elim J Λ.J
  N i := i.elim ⊥ Λ.N
  regular := Option.forall.2 ⟨r, Λ.regular⟩
  coprime | none, none, h => (h rfl).elim | none, some i, _ => (d i).symm | some i, none, _ => d i | some _, some _, h => Λ.coprime (ne_of_apply_ne _ h)
  rat := Option.forall.2 ⟨Class.bot _, Λ.rat⟩
  bdl := Option.forall.2 ⟨Class.bot _, Λ.bdl⟩
  off := Option.forall.2 ⟨Class.bot _, Λ.off⟩

theorem h0_twist (r : P.c.Regular J) (d B x) : (Λ.twist r d).h0 B x = Λ.h0 B (x - ∫ v, J v) := iSup_congr fun X => by
  simp [deg, twist, excMod_eq r.integrable r.nonneg X.2.1 Bdl.bot, lenMod_sheaf r.nonneg X.2.1]; ring

theorem sections_twist (r : P.c.Regular J) (d w) : (Λ.twist r d).sections w = Λ.sections w ⊓ P.van w J := by
  ext; simp [sections, twist, Option.forall, and_comm]

variable (n : 0 < w) (l : x ≤ w) (r : P.c.Regular J) (d : ∀ i, Coprime (Λ.J i) J) (b : P.Rat B) (o : On P.sitesᶜ B)
include n l r d b o

theorem rk_sections_le : w * rk (Λ.sections w ⊓ P.Γ w B ⊓ P.van w J ⊓ P.T w x) ≤ Λ.h0 B (x - ∫ v, J v) := by
  rw [inf_right_comm (Λ.sections w), ← Λ.sections_twist r d, ← Λ.h0_twist r d]; exact rk_le _ n l b o

theorem rk_sections (c : ∀ i, P.Const (Λ.N i)) : w * rk (Λ.sections w ⊓ P.Γ w B ⊓ P.van w J ⊓ P.T w x) = Λ.h0 B (x - ∫ v, J v) := by
  refine (Λ.rk_sections_le n l r d b o).antisymm ?_
  rw [inf_right_comm (Λ.sections w), ← Λ.sections_twist r d, ← Λ.h0_twist r d]; exact le_rk _ n l b o (Option.forall.2 ⟨Class.bot _, c⟩)

theorem sections_le (c : ∀ i, P.Const (Λ.N i)) (s : Λ.IsStep (x - ∫ v, J v) B) : Λ.sections w ⊓ P.van w J ⊓ P.T w x ≤ P.Γ w B := by
  have := (Λ.rk_sections_le n l r d (Class.top _) (Class.top _)).trans ((Λ.rk_sections n l r d b o c).trans (s.h0_of_le le_rfl)).ge
  rw [mul_le_mul_iff_right₀ (Nat.cast_pos.2 n), Γ, Factor.Γ_top, inf_top_eq] at this
  exact (eq_of_le_of_rk_le (by gcongr; exact inf_le_left) this).ge.trans fun _ m => m.1.1.2

end Lat
end FiniteCoverTheory.Plane
