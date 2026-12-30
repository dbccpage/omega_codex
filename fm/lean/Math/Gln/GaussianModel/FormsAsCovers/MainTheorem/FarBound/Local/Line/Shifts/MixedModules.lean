import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.LineCoordinate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.ModuleSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.GroundField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Summit.Model.Over (wideSec_mono)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η C : ℝ}
  {J : Finset ι} {θ : ι → ℚ} {D : Deg H'} {i : ι}

local notation "𝐀" => X'.self.all.rich H'

namespace Product
variable (f Y)

def steps : Shifts Y.C (ι → ℚ) := shifts ι (f.hom.under Y)

def moving (J : Finset ι) : Moving (Y := f.hom.under Y) f (f.steps Y) (f.powerOn Y J) := Classical.arbitrary _

def shift : Shift f.lines (f.hom.under Y) := (f.moving Y ∅).toShift (f.powerOn_empty Y)

theorem shift_ring (s) : (f.shift Y).ring s = byTerms (f.hom.under Y) (f.lower (X'.self.fn s)) := by
  rw [shift, Moving.toShift_ring]; exact Moving.ring_eq (Y := f.hom.under Y) (f.moving Y ∅) (f.powerOn_empty Y) s

theorem shift_eq : f.shift Y = f.shiftOf (f.hom.under Y) := by
  have e : (f.shift Y).ring = (f.shiftOf (f.hom.under Y)).ring := RingHom.ext fun s => (f.shift_ring Y s).trans (f.shiftOf_ring _ s).symm
  exact (Shift.mk.injEq ..).mpr ⟨e, rfl⟩

open GaussianFoundations.Laurent Grand.Variety in
def pull : X.self.Fn →ₒ X'.self.Fn := UltraPower.map late (UltraPower.map late f.hom.change.hom)

theorem byTerms_under (a) : byTerms (f.hom.under Y) a = byTerms Y (f.pull a) := by
  obtain ⟨a, rfl⟩ := mk₂_surjective a
  simp only [byTerms, pull, mk₂_apply, GaussianFoundations.Laurent.UltraPower.map_mk, Function.comp_def]; rfl

theorem ring_pull {s} (c : s ∈ Subring.center X'.self.Ring) : X'.self.fn s ∈ Set.range f.pull → (f.moving Y J).ring s = byTerms Y (X'.self.fn s) := by
  rintro ⟨a, e⟩
  rw [Moving.ring_eq_byTerms_ev _ e.symm, byTerms_under, Grand.Variety.map_ev f.pull, e, ev_central (Y := X'.self) ⟨X'.self.fn s, Subring.mem_center_iff.2 <|
    (GaussianFoundations.Laurent.UltraPower.mk_surjective _).forall.2 fun _ => Commute.map (Subring.mem_center_iff.1 c _) _⟩]

theorem byTerms_action_eq_zero_of_le {y : Form (X'.self.all.deg H')} {a b : Deg H'} (old : X'.self.fn (X'.self.all.value y.x) ∈ Set.range f.pull) (le : y.g.1 ≤ (b - a).1)
    (k : by' W a (a + y.g) (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0) : by' W a b (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0 := by
  have mem := (f.moving Y univ).mem_all (value_mem y.mem)
  rw [f.ring_pull Y (Frame.value_central y.central) old] at mem
  rw [← one_mul (byTerms Y _), ← by_by W (b := a + y.g) (by rwa [add_sub_cancel_left]) (Y.wide.one (by rw [← sub_sub]; exact sub_nonneg.2 le)), k, zero_comp]

theorem le_part_of (pos : 0 ≤ D.1) (le : D.1 ≤ D.1 ∘ (f.pair · 0) ∘ f.fst) (J) : D.1 ≤ f.part J D := le_add_of_le_of_nonneg le
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ => smul_nonneg (by simpa using f.slope_le convex_zero pos _) le_sup_right)

def coord (i : ι) : AddChar ℚ (Subring.center Y.Fn) := (f.power Y).compAddMonoidHom (.single (fun _ => ℚ) i)

variable {f} (k : f.lines.Fits H H')

theorem isCoord (i) : IsCoord (f.steps Y) (k.tip (i, true)) (k.tip (i, false)) (f.coord Y i) := fun A x y g h e => by
  replace e p : g.1 p = (y - x) * max (f.υ i p) 0 + x * f.υ i p := by
    rw [e]; change y * max (f.υ i p) 0 - x * max (-f.υ i p) 0 = _; linear_combination x * max_zero_sub_max_neg_zero_eq_self (f.υ i p)
  obtain l | l := lt_or_ge y x
  · rw [show A = 0 from funext fun v => (h v).resolve_right fun ⟨_, m, _⟩ => l.not_ge (m.1.trans m.2), map_zero]; exact zero_mem _
  have mem v : (A v).1 ∈ Y.secs g := by
    obtain z | ⟨q, m, z⟩ := h v <;> rw [z]
    · exact zero_mem _
    refine ⟨_, Y.sec_le (fun p => ?_) (f.fixed_mem Y (Pi.single i q)), rfl⟩
    rw [e, Fintype.sum_eq_single i fun j n => by simp [n]]
    obtain o | o := le_total (f.υ i p) 0 <;> simp [o] <;> nlinarith [m.1, m.2]
  have this (q : ℕ × ℕ × ℕ) : ∑ v, Grand.Variety.emb Y.C Y.Fn (Grand.Variety.od ((f.steps Y).κ q.2.2 (.single v v 1))) * (A v.1).1 ∈ Y.secs g :=
    sum_mem fun v _ => Subring.mem_center_iff.1 (A v.1).2 _ ▸ Submodule.smul_mem _ (MulOpposite.op _) (mem _)
  choose s m o using this
  exact .inr ⟨g, Set.mem_of_eq_of_mem (funext e) (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 l) (f.lines.convex_pole (i, true))) (f.convex_unit x i)), le_rfl, _,
    (congrArg _ (funext o)).trans (weights_eq ..).symm, Summit.Model.Over.nearby_sec (.of_forall m)⟩

def partDeg (J : Finset ι) : Deg H' →ₗ[ℝ] Deg H' := k.up ∘ₗ k.mid + ∑ i ∈ J, ∑ b, (LinearMap.proj (i, b) ∘ₗ f.slope ∘ₗ Submodule.subtype _).smulRight (k.tip (i, b))

theorem partDeg_eq (J D) : partDeg k J D = k.up (k.mid D) + ∑ i ∈ J, ∑ b, f.slope D.1 (i, b) • k.tip (i, b) := by
  simp only [partDeg, LinearMap.add_apply, LinearMap.sum_apply]; rfl

theorem coe_partDeg (J D) : (partDeg k J D).1 = f.part J D.1 := by simp only [partDeg_eq, Submodule.coe_add, Submodule.coe_sum]; rfl

theorem le_partDeg (J) (p : 0 ≤ D.1) : (k.up (k.mid D)).1 ≤ partDeg k J D := (coe_partDeg k J D).symm ▸ le_add_of_nonneg_right
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ => smul_nonneg (by simpa using f.slope_le convex_zero p _) le_sup_right)

def back (θ : ι → ℚ) : Deg H' := -∑ i, (θ i : ℝ) • k.tip (i, true)

@[simps] def piece (T : ℕ+) (J : Finset ι) (θ x : ι → ℚ) : Piece H' (f.steps Y) where
  ring := (f.moving Y J).ring
  deg D := partDeg k J D + back k θ
  set D := cellOn Jᶜ T ((fun e : ι × Bool => (bif e.2 then x e.1 else -x e.1 - θ e.1 : ℝ)) + f.slope D)
  mem m := by rw [add_sub_add_right_eq_sub, ← map_sub, coe_partDeg]; exact (f.moving Y J).mem_part m
  keeps {a b _} m := by
    rw [show f.slope b = f.slope a + f.slope ↑(b - a) by simp, ← add_assoc]; exact (f.moving Y J).keeps_cellOn T.pos m ..

theorem breadth_le {a b : Deg H'} {s} (m : s ∈ X'.self.all.sec ↑(b - a)) (i) : s = 0 ∨ f.lines.breadth i a ≤ f.lines.breadth i b := m.imp_right fun ⟨_, _, q, l, _⟩ =>
  sub_nonneg.1 (((f.lines.width i q.1).trans (add_le_add (f.slope_le q.1 l _) (f.slope_le q.1 l _))).trans_eq (map_sub (f.lines.breadth i) b a))

end Product

open Product

theorem scalar_comm {Z : Shifts Y.C (ι → ℚ)} (u q x) : Commute (scalar Z u q) x := by
  rw [show scalar Z u q = Summit.Model.diag₃ (u q).1 from congrArg Y.flat.embed (spread_const Z (u q))]
  exact (Subring.mem_center_iff.1 (Summit.Model.diag₃_central _) x).symm

structure Windows (m : ℕ) where
  N : ℕ
  M : ℕ+
  le : N + m ≤ M

def Windows.period {m} (z : Windows m) (n : ℕ) : ℕ+ := 16 * z.M * 4 ^ n

theorem Windows.cast_period {m} (z : Windows m) : ((z.period n : ℕ) : ℝ) = 16 * (z.M : ℕ) * 4 ^ n := by simp [period]

variable (f H H') in
structure Scale (n : ℕ) where
  fits : f.lines.Fits H H'
  pol : Deg H'
  kill : Set (Form (X'.self.all.deg H'))
  ample : IsAmple 𝐀 pol
  nonneg : 0 ≤ pol.1
  nef : pol - (4 ^ n : ℝ) • fits.ends ∈ (𝐀).nef
  breadth (i : ι) : 2 * 4 ^ n ≤ f.lines.breadth i pol ∧ f.lines.breadth i pol ≤ 3 * 4 ^ n
  old : ∀ y ∈ kill, (∀ J, y.g.1 ≤ f.part J y.g) ∧ X'.self.fn (X'.self.all.value y.x) ∈ Set.range f.pull

namespace Scale
variable (L : Scale f H H' n) (z : Windows (Fintype.card ι * (d' + 1)))

variable (R) in
abbrev stage : Stage d' := ⟨⟨𝐀, ⟨R⟩⟩, Frame.moves X'.self H', L.pol, L.ample, {s | X'.self.all.value s = 1}, L.kill, ∅⟩

def wide : Deg H' := L.pol + L.fits.up (L.fits.mid L.pol)

def rows : Set (Deg H') := {a | Dom 𝐀 ((21 * (z.M : ℕ) : ℝ) • L.wide) a}

structure IsPlain (W : WideMod Y H' R) (m η : ℝ) : Prop where
  nonneg : 0 ≤ m ∧ 0 ≤ η
  len_le {a : Deg H'} : a ∈ L.rows z → len (W.obj a) ≤ m
  straight (i : ι) : Straight W (L.fits.tip (i, true)) η (L.rows z) fun t => byTerms Y (X'.self.fn (f.unit (Pi.single i t)))
  thick {g : Deg H'} {ε : ℝ} : 0 ≤ g.1 → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a ∈ L.rows z, ∀ b, b - a = θ • g → isoError (by' W a b 1) ≤ ε
  kill {a b : Deg H'} {y} : y ∈ L.kill → b - a = y.g → by' W a b (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0

theorem convex_up : L.fits.up (L.fits.mid L.pol) ∈ (𝐀).nef := f.hom.isPull.convex (f.convex L.ample.nef)

theorem nef_wide : L.wide ∈ (𝐀).nef := add_mem L.ample.nef L.convex_up

theorem dom_tips (J : Finset ι) (c : ι → Bool → ℝ) (p : 0 ≤ C) (l : ∀ i b, |c i b| ≤ C * 4 ^ n) : Dom 𝐀 (C • L.wide) (∑ i ∈ J, ∑ b, c i b • L.fits.tip (i, b)) := by
  have k (e : ι × Bool) : Dom 𝐀 ((C * 4 ^ n) • L.fits.tip e) ((if e.1 ∈ J then c e.1 e.2 else 0) • L.fits.tip e) :=
    .of_abs (f.lines.convex_pole e) (by split; exacts [l .., by simpa])
  have : Dom 𝐀 (∑ e, (C * 4 ^ n) • L.fits.tip e) (∑ e : ι × Bool, (if e.1 ∈ J then c e.1 e.2 else 0) • L.fits.tip e) :=
    ⟨by rw [← sum_add_distrib]; exact sum_mem fun e _ => (k e).1, by rw [← sum_sub_distrib]; exact sum_mem fun e _ => (k e).2⟩
  refine (this.mono ?_).congr rfl (by simp [Fintype.sum_prod_type, -Fintype.univ_bool])
  convert (𝐀).nef.smul_mem p (add_mem L.nef L.convex_up) using 1
  rw [← smul_sum, wide, Lines.Fits.ends]; module

variable {L z}

theorem slope_pol (e) : 0 ≤ f.slope L.pol e := by simpa using f.slope_le convex_zero L.nonneg e

theorem dom_window {N} (le : N ≤ (z.M : ℕ)) (h : D ∈ (L.stage R).window N) : Dom 𝐀 (((z.M : ℕ) : ℝ) • L.pol) D :=
  .of_nef (sub_add_cancel D _ ▸ add_mem h.1 L.ample.nef) (Nat.cast_smul_eq_nsmul ℝ _ L.pol ▸ (window_mono le h).2)

theorem mem_rows (J) (small : ∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (dom : Dom 𝐀 (((z.M : ℕ) : ℝ) • L.pol) D) {g} (k : Dom 𝐀 ((16 * (z.M : ℕ) : ℝ) • L.wide) g) :
    partDeg L.fits J D + back L.fits θ + g ∈ L.rows z := by
  have cv {D : Deg H'} (c : D ∈ (𝐀).nef) : partDeg L.fits J D ∈ (𝐀).nef := (congrArg IsConvex (coe_partDeg L.fits J D)).mpr (f.convex_part J c)
  have a : Dom 𝐀 (((z.M : ℕ) : ℝ) • partDeg L.fits J L.pol) (partDeg L.fits J D) := ⟨by simpa using cv dom.1, by simpa using cv dom.2⟩
  have b := (Dom.of_nef (A := 𝐀) (h := L.wide) L.convex_up (by simpa [wide] using L.ample.nef)).add
    (L.dom_tips J (fun i b => f.slope L.pol (i, b)) three_pos.le fun i b => by
      rw [abs_of_nonneg (slope_pol _)]; cases b <;> linarith [L.breadth i, f.lines.breadth_eq i L.pol, L.slope_pol (i, true), L.slope_pol (i, false)])
  rw [← partDeg_eq] at b
  have c := L.dom_tips univ (fun i b => bif b then θ i else 0) (z.M : ℕ).cast_nonneg fun i b => by
    have : (4 : ℝ) ^ n ≤ (z.M : ℕ) * 4 ^ n := le_mul_of_one_le_left (by simp) (mod_cast z.M.pos)
    cases b <;> simp only [cond, abs_le] <;> constructor <;> linarith [(small i).1, (small i).2]
  exact ((((b.smul (z.M : ℕ).cast_nonneg).trans a).add c.neg).add k).congr (by module) (by simp [back])

theorem mem_rows' (J) (small : ∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (dom : Dom 𝐀 (((z.M : ℕ) : ℝ) • L.pol) D) : partDeg L.fits J D + back L.fits θ ∈ L.rows z :=
  Set.mem_of_eq_of_mem (add_zero _).symm (mem_rows J small dom (.zero ((𝐀).nef.smul_mem (by positivity) L.nef_wide)))

theorem IsPlain.mixedModule_nearlyRegular (h : L.IsPlain z W m η) (J x) (small : ∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (δ)
    (k : ∀ j ∈ Icc 1 z.N, koszulHomologyLength₃ L.ample.axes ((piece Y L.fits (z.period n) J θ x).mod W) (j • L.pol) ≤ δ) :
    IsNearlyRegularModule (L.stage R) z.N ((piece Y L.fits (z.period n) J θ x).mod W) δ := by
  have le : z.N ≤ z.M := by have := z.le; omega
  have row {c} (o : c ∈ (L.stage R).window z.N) := mem_rows' J small (dom_window le o)
  refine ⟨?_, fun ε p => ?_, ⟨m, fun c o => (rank_of_mono (Piece.incl ..)).ge.trans ((rank_le_tgt _).trans (h.len_le (row o)))⟩, k⟩
  · intro y m j _
    obtain ⟨below, old⟩ := L.old y m
    have mem : y.x ∈ X'.self.all.deg H' (j • L.pol + y.g - j • L.pol) := by rw [add_sub_cancel_left]; exact y.mem
    refine (cancel_mono (Piece.incl ..)).1 ((congrArg (GrMod.act _ _ _ · ≫ _) (of_value mem).symm).trans ((Piece.act_incl W _ (value_mem mem)).trans ?_))
    rw [piece_ring, f.ring_pull Y (Frame.value_central y.central) old, f.byTerms_action_eq_zero_of_le Y old ?_ (h.kill m (add_sub_cancel_left ..)), comp_zero, zero_comp]
    rw [piece_deg, piece_deg, add_sub_add_right_eq_sub, map_add, add_sub_cancel_left, coe_partDeg]; exact below J
  have near : ∀ᶠ y : ℝ in 𝓝 0, (∑ i, y * f.lines.breadth i L.pol / (z.period n : ℕ)) * m ≤ ε / 2 :=
    (Continuous.tendsto (by fun_prop) 0).eventually_le_const (by simpa)
  filter_upwards [h.thick (g := partDeg L.fits J L.pol) (fun p => (L.nonneg (f.pair (f.fst p) 0)).trans (le_partDeg L.fits J L.nonneg p))
    (div_pos p four_pos), nhdsWithin_le_nhds near, self_mem_nhdsWithin]
    with y thick (near : _ ≤ _) (y0 : 0 < y) s u mem (c : Deg H') first second
  obtain ⟨b, e⟩ : ∃ b, c + y • L.pol = b := ⟨_, rfl⟩
  obtain rfl : s = X'.self.all.of (y • L.pol) 1 := (of_value mem).symm.trans (congrArg _ u)
  change len (GrMod.obj _ (c + y • L.pol)) ≤ rank (GrMod.act _ c (c + y • L.pol) (X'.self.all.of (y • L.pol) 1)) + ε
  replace second : b ∈ (L.stage R).window z.N := e ▸ second
  have eq : y • L.pol = b - c := eq_sub_of_add_eq' e
  have wide {c} (o : c ∈ (L.stage R).window z.N) i : f.lines.breadth i c - θ i ∈ Set.Icc (0 : ℝ) (z.period n : ℕ) := by
    have : 0 ≤ f.lines.breadth i (c - L.pol) := f.lines.width i o.1
    have top : 0 ≤ f.lines.breadth i (((z.M : ℕ) : ℝ) • L.pol - c) := f.lines.width i (dom_window le o).2
    rw [map_sub] at this top; grw [map_smul, smul_eq_mul, (L.breadth i).2] at top; rw [z.cast_period]
    constructor <;> linarith only [this, top, L.breadth i, (small i).1, (small i).2]
  have norm {c} (o : c ∈ (L.stage R).window z.N) : ‖weights (f.steps Y) (((piece Y L.fits (z.period n) J θ x).set c).indicator 1)‖ =
      ∏ i ∈ Jᶜ, (f.lines.breadth i c - θ i) / (z.period n : ℕ) := (norm_cellOn _ (PNat.pos _) fun i _ => by convert wide o i using 1; simp [Lines.breadth_eq]; ring).trans
    (prod_congr rfl fun i _ => by simp [Lines.breadth_eq]; ring)
  have share {c} o i : _ / _ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (wide (c := c) o i).1 (Nat.cast_nonneg _), div_le_one_of_le₀ (wide o i).2 (by simp)⟩
  have grow := (le_of_abs_le (abs_prod_sub Jᶜ (share second) (share first))).trans ((sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans_eq
    (sum_congr rfl fun i _ => show _ = y * f.lines.breadth i L.pol / (z.period n : ℕ) by
      have : 0 ≤ f.lines.breadth i L.pol := le_trans (by simp) (L.breadth i).1
      rw [← sub_div, sub_sub_sub_cancel_right, ← map_sub, ← eq, map_smul, smul_eq_mul, abs_of_nonneg (by positivity)]))
  rw [← norm first, ← norm second] at grow
  specialize thick ((piece Y L.fits (z.period n) J θ x).deg c) (row first) ((piece Y L.fits (z.period n) J θ x).deg b) (by simp [← e])
  have top := h.len_le (a := (piece Y L.fits (z.period n) J θ x).deg c) (row first)
  generalize piece Y L.fits (z.period n) J θ x = q at grow thick top ⊢
  rw [e, eq, ← rank_comp_mono _ (q.incl W b), q.act_incl W (X'.self.all.one (eq ▸ smul_nonneg y0.le L.nonneg)), map_one]
  have l := rank_sylvester (q.incl W c) (by' W _ (q.deg b) 1)
  have k := abs_len_le (by' W (q.deg c) (q.deg b) 1)
  rw [rank_of_mono, q.len_mod] at l; rw [q.len_mod]
  have one := (mul_le_mul_of_nonneg_left (abs_sub_le_iff.1 k).2 (norm_nonneg (weights (f.steps Y) ((q.set b).indicator 1)))).trans
    (mul_le_of_le_one_left ((abs_nonneg _).trans k) (GaussianFoundations.Laurent.rank_le_one _))
  have two := (mul_le_mul grow top (len_nonneg _) (sum_nonneg fun i _ => have : 0 ≤ f.lines.breadth i L.pol := le_trans (by simp) (L.breadth i).1; by positivity)).trans near
  linarith only [l, one, two, thick, isoError_eq_sub (by' W (q.deg c) (q.deg b) 1), rank_le_tgt (by' W (q.deg c) (q.deg b) 1)]

end Scale
end FormsAsCovers.Summit.Far.Line
