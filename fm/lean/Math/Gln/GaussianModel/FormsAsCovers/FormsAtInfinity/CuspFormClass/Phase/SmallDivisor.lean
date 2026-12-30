import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.LowerBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.LatticeBalls
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.VanishingBand
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.ComplexDeterminant
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.ToricScaling
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.FibreComparison

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Chain Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tube Filter Topology Set NumberField
open Patch (Complexify)
open Real (exp)
open FormsAsCovers.Graph.Horoball (move move_move dual)
open FormsAsCovers.Near.Cross (horizontal fibreMeets isUnits_pair)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P] {F : ℝ → P → P}
  {K : Complexify n (frank n)} {K' : Complexify (base n) 1} {a : Bases n}

structure IsScalarDilation (F : ℝ → P → P) : Prop where
  chain (t p) : (pair (F t p)).chain = stretch n t • (pair p).chain
  det (t p) : (pair (F t p)).det = stretch (base n) (frank n * t) • (pair p).det
  inv (t) : F (-t) ∘ F t = id
  scales (t) : Scales (F t) ((exp t ^ n) ^ frank n)⁻¹

variable (P K K') in
def Seen (a : Bases n) : Prop := ∀ U ∈ 𝓝 a, ∃ᶠ p in horizontal P, ∃ g ∈ U, Shows K K' (pair p) g

theorem Seen.mem (h : Seen P K K' a) {S} (c : IsClosed S) (all : ∀ᶠ p in horizontal P, ∀ g, Shows K K' (pair p) g → g ∈ S) : a ∈ S :=
  by_contra fun no => h _ (c.compl_mem_nhds no) (all.mono fun _ k ⟨g, m, s⟩ => m (k g s))

theorem Seen.comm (h : Seen P K K' a) : Commute a.1.1 K.J ∧ Commute a.2.1 K'.J :=
  h.mem (S := {a | a.1.1 * K.J = K.J * a.1.1 ∧ a.2.1 * K'.J = K'.J * a.2.1}) ((isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop)))
    (.of_forall fun _ _ s => ⟨s.1, s.2⟩)

theorem horizontal_le : horizontal P ≤ almost P := fun S m H q => by
  obtain ⟨K, all, e⟩ := Near.Cross.exists_cons (by have := fieldRank_pos n; omega) pole H
  refine (m K (all _ Near.Cross.isPoly_pole q)).imp fun D ⟨a, b, c, l, t⟩ => ⟨a, b, c, fun k => le_of_eq_of_le ?_ (l k), t⟩
  rw [e, mul_left_comm]; rfl

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two rot'

theorem Shows.graph_eq {p g} (s : Shows K K' p g) : graph p.det (-Real.log |g.2.1.det|) = duration (move (view p.det 1) g.2) := by
  rw [← absDet_reframe_join, ← position, graph_position p.det_fixed (join_mem (n := base n) hi two rot' s.comm') ((view_join p.det g.2).symm ▸ s.stays'), view_join]

include rot

variable (P) in
theorem horizontal_shows : ∀ᶠ p in horizontal P, ∀ g, Shows K K' (pair p) g →
    |g.1.1.det| = |g.2.1.det| ∧ duration (move (view (pair p).chain 1) g.1) ≤ duration (move (view (pair p).det 1) g.2) := by
  have pole := (convex_pole (P := P)).isDivisor
  have div (v) : IsDivisor (Graph.leg v : P → ℝ) := ((IsDivisor.of_unit (unit_leg v)).add (pole.const_mul _)).congr fun _ => sub_add_cancel ..
  filter_upwards [horizontal_le (duration_le_order P), eventually_countable_forall.2 fun v =>
    Near.Cross.horizontal_zero (div v) (leg_nonneg v) (cl_mul_cl pole (div v) (Near.Cross.leg_or_pole v · |>.symm))] with p le none g s
  replace le := le ⟨_, join_mem hi two rot s.comm⟩ (by simpa only [Graph.seen, view_join] using s.stays)
  simp only [Graph.seen, Graph.order, view_join, position, absDet_reframe_join] at le
  have e := s.graph_eq hi two rot'
  obtain ⟨v, pos, -⟩ | ⟨-, only⟩ := graph_cases (pair p).det_fixed (e.trans_ne s.stays'.duration_pos.ne')
  · cases (mul_pos (pos.trans_eq (Pair.zFin_det (n := n) v _)) (step_pos' (n := n) v)).ne' (none v)
  have same := not_not.1 (mt (only _) (s.stays.duration_pos.trans_le le).ne')
  exact ⟨Real.log_injOn_pos (abs_pos.2 g.1.det_ne_zero) (abs_pos.2 g.2.det_ne_zero) (neg_injective same), e ▸ same ▸ le⟩

theorem Seen.norm_ratio (h : Seen P K K' a) : ‖ratio K K' a‖ = 1 := by
  have : |a.1.1.det| = |a.2.1.det| := h.mem (S := {a | |a.1.1.det| = |a.2.1.det|}) (isClosed_eq (by fun_prop) (by fun_prop))
    ((horizontal_shows P hi two rot rot').mono fun _ k g s => (k g s).1)
  simp [Phase.norm_ratio h.comm.1 h.comm.2, this, a.2.det_ne_zero]

theorem Seen.exists_divisor_eq_duration (h : Seen P K K' a) {U : Set (Bases n)} (m : U ∈ 𝓝 1) : ∃ D : P → ℝ, IsDivisor D ∧ (∀ p, 0 ≤ D p) ∧
    (∀ p, pole p = 0 → 0 < D p → ∃ g ∈ U, Shows K K' (pair p) (a * g) ∧ D p ≤ duration (move (view (pair p).chain 1) (a.1 * g.1))) ∧
    (∃ C > 0, ∀ p, 0 < pole p → 0 < D p → pole p ≤ C * pole' p ∧ pole' p ≤ C * pole p) ∧
    ∃ (l : _) (T : @Local _ P (fibreMeets P) l D) (H : P → ℝ), l ≤ horizontal P ∧ Graph.IsPoly H ∧ 0 < @Local.B _ P (fibreMeets P) l D T D (cl H ^ (2 * (frank n - 1)) :) ∧
      ∀ᶠ p in l, 0 < D p → ∃ g ∈ U, Shows K K' (pair p) (a * g) ∧ D p = duration (move (view (pair p).chain 1) (a.1 * g.1)) := by
  have linear {n k} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify n k} {i} (rot : K.rot = GraphBandOrders.acting n i) {a : GL (Fin n) ℝ} (comm : Commute a.1 K.J) :
      ∀ᶠ g in 𝓝 1, ∀ c : Chain n, c.IsFixed → Stays (move (view c 1) (a * g)) → Commute (a * g).1 K.J := by
    rw [Complexify.J, rot] at comm ⊢
    exact ((Continuous.tendsto' (f := fun g => (a * g).1) (by fun_prop) 1 a (by simp)).eventually (eventually_linear a.det_ne_zero comm)).mono fun g h c => h _ c rfl
  obtain ⟨N, hN, N', hN', sub⟩ := mem_nhds_prod_iff.1 <| inter_mem m <| Metric.tendsto_nhds.1
    (ContinuousAt.log (f := fun g : Bases n => |(a * g).2.1.det|) (a := 1) (by fun_prop) (abs_ne_zero.2 (a * 1).2.det_ne_zero)).neg 1 one_pos
  obtain ⟨A, g, ε, hA, lab, tube, near⟩ := exists_depth (c := fun p : P => move (view (pair p).chain 1) a.1) (((isUnits_pair P).smul _).smul _)
    (inter_mem hN (linear rot h.comm.1))
  obtain ⟨A', g', ε', hA', lab', tube', near'⟩ := exists_depth (c := fun p : P => move (view (pair p).det 1) a.2)
    (.smul (.smul ⟨(PairPlaces.dets P).unit, (PairPlaces.dets P).bound⟩ _) _) (inter_mem hN' (linear rot' h.comm.2))
  obtain ⟨B, hB, band, C, pC, cut⟩ := exists_band_with_comparable_poles P hi two (-Real.log |(a * 1).2.1.det|)
  simp only [move_move] at tube near tube' near'
  simp only [smul_z, view_z, fun p : P => z_eq_of_fieldAnomaly (pair p).first] at lab tube lab' tube'
  obtain ⟨D, e⟩ : ∃ D : P → ℝ, ∀ p, max (min (A p) (min (A' p) (B p))) 0 = D p := ⟨_, fun _ => rfl⟩
  have hD := ((hA.min (hA'.min hB)).max .zero).congr e
  have D₀ (p) : 0 ≤ D p := by simp [← e]
  have pos {p} : 0 < D p ↔ 0 < A p ∧ 0 < A' p ∧ 0 < B p := by simp [← e]
  have wide {p u} (m : u ∈ N ×ˢ N') (s : Shows K K' (pair p) (a * u)) : duration (move (view (pair p).det 1) (a.2 * u.2)) ≤ B p :=
    have e := s.graph_eq hi two rot'
    e.ge.trans (band p _ (le_of_lt (sub m).2) (e.trans_ne s.stays'.duration_pos.ne'))
  have sharp := Near.Cross.horizontal_pole (P := P)
  have seen : ∃ᶠ p in horizontal P, dist (g p) Tests.Flat.std < ε ∧ dist (g' p) Tests.Flat.std < ε' ∧ 0 < D p := by
    refine (h _ (map_mul_left_nhds_one a ▸ image_mem_map (prod_mem_nhds (inter_mem hN near) (inter_mem hN' near')))).mono ?_
    rintro p ⟨_, ⟨u, ⟨x, y⟩, rfl⟩, s⟩
    exact ⟨(x.2 p s.stays).2, (y.2 p s.stays').2, pos.2 ⟨(x.2 p s.stays).1, (y.2 p s.stays').1, s.stays'.duration_pos.trans_le (wide ⟨x.1, y.1⟩ s)⟩⟩
  have le (p) : D p ≤ 1 * max (A p) 0 ∧ D p ≤ 1 * max (A' p) 0 := by rw [← e, one_mul, one_mul]; constructor <;> gcongr <;> simp
  obtain ⟨l, T, H, fine, ball, poly, big⟩ := letI := fibreMeets P
    exists_local hD D₀ (lab.times D₀ (le · |>.1) sharp).some (lab'.times D₀ (le · |>.2) sharp).some seen
  have shows (p) (z : pole p = 0) (l : 0 < D p) : ∃ u ∈ N ×ˢ N', Shows K K' (pair p) (a * u) ∧ D p ≤ duration (move (view (pair p).chain 1) (a.1 * u.1)) ∧
      (dist (g p) Tests.Flat.std < ε ∧ dist (g' p) Tests.Flat.std < ε' →
        A p = duration (move (view (pair p).chain 1) (a.1 * u.1)) ∧ A' p = duration (move (view (pair p).det 1) (a.2 * u.2))) := by
    obtain ⟨⟨u, x, s, k, i⟩, u', y, s', -, j⟩ := And.intro (tube p z (pos.1 l).1) (tube' p z (pos.1 l).2.1)
    exact ⟨(u, u'), ⟨x.1, y.1⟩, ⟨x.2 _ (pair p).fixed s, y.2 _ (pair p).det_fixed s', s, s'⟩, e p ▸ max_le (min_le_of_left_le k) s.duration_pos.le, .imp i j⟩
  refine ⟨D, hD, D₀, fun p z l => (shows p z l).imp fun _ k => ⟨(sub k.1).1, k.2.1, k.2.2.1⟩, ⟨C, pC, fun p z l => cut p z (pos.1 l).2.2⟩, l, T, H, fine, poly, big, ?_⟩
  filter_upwards [ball, fine sharp, fine (horizontal_shows P hi two rot rot')] with p ball z longer l
  obtain ⟨u, m, s, -, k⟩ := shows p z l
  refine ⟨u, (sub m).1, s, ?_⟩
  rw [← e, (k ball).1, (k ball).2]
  exact (congrArg (max · 0) (min_eq_left (le_min (longer _ s).2 ((longer _ s).2.trans (wide m s))))).trans (max_eq_left s.stays.duration_pos.le)

local notation "m" => frank n - 1

theorem Seen.exists_spot (h : Seen P K K' a) (f : IsScalarDilation F) {U} (mem : U ∈ 𝓝 a) : ∃ D : P → ℝ, IsDivisor D ∧ (∀ p, 0 ≤ D p) ∧
    (∀ p, pole p = 0 → 0 < D p → ∃ g ∈ U, Shows K K' (pair p) g) ∧ (∃ C > 0, ∀ p, 0 < pole p → 0 < D p → pole p ≤ C * pole' p ∧ pole' p ≤ C * pole p) ∧
    ∃ M₀, IsConvex M₀ ∧ ∃ c > 0, ∃ c' > 0, ∀ M, IsConvex (M - M₀) → ∀ t ≥ 0,
      c ≤ dot (cl M ^ m * cl (M ∘ F t) ^ m) pole D ∧ c' * (exp t ^ n) ^ m ≤ dot (cl M ^ m * cl (M ∘ F (-t)) ^ m) D pole' := by
  have rank : frank n = m + 1 := (Nat.sub_add_cancel (fieldRank_pos n)).symm
  obtain ⟨c, hc⟩ : ∃ c : P → Chain n, (fun p => move (view (pair p).chain 1) a.1) = c := ⟨_, rfl⟩
  have units : Tests.Flat.IsUnits c := hc ▸ ((isUnits_pair P).smul _).smul _
  have moves (t p) : c (F t p) = stretch n t • c p := by simp only [← hc, f.chain, view, smul_smul, stretch_comm, mul_assoc]
  obtain ⟨X, S, y, hX, flat, ends, half⟩ := exists_half units (e := fun i => (Tube.coords n).vec (Pi.single i 1)) (by simp)
  obtain ⟨X', S', y', hX', flat', ends', half'⟩ := exists_half units.mirror (e := fun i => (Tube.coords n).covec (Pi.single i 1)) (by simp)
  replace half' := (Continuous.tendsto' (f := dual (n := n)) (Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose,
    Units.continuous_val.matrix_transpose⟩) 1 1 (Units.ext Matrix.transpose_one)).eventually half'
  obtain ⟨Z, aff, on⟩ : ∃ Z, Graph.IsAffine Z ∧ ∀ᶠ g in 𝓝 1, ∀ p, Stays (move (c p) g) → p ∈ Z := by
    obtain ⟨ε, pε, aff⟩ := (eventually_mem_nhdsWithin.and (isAffine_near (P := P) (reframe (join a.1 1)))).exists
    simp only [view_join, hc] at aff
    choose! g x y using fun p (k : p ∈ {p | ∃ g, dist g Tests.Flat.std ≤ ε ∧ Stays (Tests.Flat.seen (c p) g)}) => k
    exact ⟨_, aff _ g ⟨x _, y _⟩, (eventually_columns pε).mono fun g d p s => ⟨_, d.le, by rwa [seen_columns]⟩⟩
  obtain ⟨C, pC, lo, up⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_zero.eventually_lt_const (abs_pos.2 a.1.det_ne_zero)).and
    (eventually_gt_atTop |a.1.1.det|))).exists
  have size (a : GL (Fin n) ℝ) : Tendsto (fun g => |(a * g).1.det|) (𝓝 1) (𝓝 |a.1.det|) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have one : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, |g.1.det| ∈ Icc 2⁻¹ 2 := by simpa only [one_mul] using (size 1).eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨D, hD, D₀, tube, cut, l, T, H, fine, poly, big, exact⟩ := h.exists_divisor_eq_duration hi two rot rot' (inter_mem ((map_mul_left_nhds_one a).le mem)
    (continuous_fst.tendsto 1 (((size a.1).eventually_mem (Icc_mem_nhds lo up)).and (one.and (on.and (half.and half'))))))
  have both : ∀ᶠ p in l, 0 < D p → p ∈ Z ∧ (Ends (c p) (X p) ∧ p ∈ S ∧ IsLeast (range (y · p)) (D p + -X p)) ∧
      Ends (c p).mirror (X' p) ∧ p ∈ S' ∧ ∃ E, IsLeast (range (y' · p)) (E + -X' p) ∧ D p ≤ 2 * E ∧ E ≤ 2 * D p := by
    filter_upwards [exact, fine (eventually_countable_forall.2 (Near.Cross.eventually_horizontal_zp_eq_zero (P := P)))] with p k (none : ∀ N, _) pos
    obtain ⟨g, ⟨-, -, one, on, half, half'⟩, shows, e⟩ := k pos
    have s := (view_join (pair p).chain _).symm ▸ shows.stays
    obtain ⟨⟨i, x⟩, j, x'⟩ := And.intro (s.exists_left (pair p).fixed (join_mem hi two rot shows.comm)) (s.exists_right (pair p).fixed (join_mem hi two rot shows.comm))
    simp only [Tube.left, Tube.right, view_join, Prod.fst_mul, ← move_move, congrFun hc p] at s x x' e
    replace none (N) : (c p).zp N = 0 := by simpa [← hc] using none N
    obtain ⟨s', dur, ages⟩ := s.mirror.dualGL_inv_smul_mirror
    simp only [Horoball.join_dual, Horoball.absDet_join, s.duration_mirror] at s' dur ages
    obtain ⟨u, v, w⟩ := half p s fun N _ => none N
    obtain ⟨u', v', w'⟩ := half' p s' fun N o => (Horoball.mirror_fibreWeight _ o).1 ((s.mirror_zp_eq_of_min_lt_duration o (min_lt_of_left_lt (by simpa [none] using s.duration_pos))).trans (by simp [none]))
    rw [← ages, mul_eq_zero_iff_left (abs_ne_zero.2 g.1.det_ne_zero)] at x'
    have := s'.duration_pos
    refine ⟨on p s, ⟨u, v, ⟨i, (w i).trans (by rw [x, e, add_zero])⟩, forall_mem_range.2 fun i => ?_⟩, u', v', _,
      ⟨⟨j, (w' j).trans (by rw [x', add_zero])⟩, forall_mem_range.2 fun i => w' i ▸ le_add_of_nonneg_right (s'.age_nonneg _)⟩, ?_, ?_⟩
    · exact w i ▸ e ▸ le_add_of_nonneg_right (s.age_nonneg _)
    · linarith [mul_le_mul_of_nonneg_right one.2 this.le]
    · linarith [mul_le_mul_of_nonneg_right one.1 this.le]
  obtain ⟨M₁, h₁, c₁, p₁, first⟩ := letI := fibreMeets P
    exists_lower (S := S ∩ Z) T hD D₀ poly big hX rank (fun i => (flat i).mono inter_subset_left) (aff.mono inter_subset_right) <| both.mono fun p k pos =>
      have ⟨w, ⟨_, s, e⟩, _⟩ := k pos; ⟨⟨s, w⟩, _, e, by linarith, by linarith⟩
  obtain ⟨M₂, h₂, c₂, p₂, second⟩ := letI := fibreMeets P
    exists_lower (S := S' ∩ Z) T hD D₀ poly big hX' rank (fun i => (flat' i).mono inter_subset_left) (aff.mono inter_subset_right) <| both.mono fun p k pos =>
      have ⟨w, _, _, s, e⟩ := k pos; ⟨⟨s, w⟩, e⟩
  refine ⟨D, hD, D₀, fun p z pos => (tube p z pos).elim fun g k => ⟨_, k.1.1, k.2.1⟩, cut, _, (h₁.add h₂).add (hX.add hX'), c₁, p₁, _, div_pos p₂ pC, fun M hM t pt => ?_⟩
  have parts : IsConvex M ∧ IsConvex (M - M₁) ∧ IsConvex (M - M₂) ∧ IsConvex (M - (-X ·)) ∧ IsConvex (M - (-X' ·)) := by
    refine ⟨(hM.add ((h₁.add h₂).add (hX.add hX'))).congr ?_, (hM.add (h₂.add (hX.add hX'))).congr ?_, (hM.add (h₁.add (hX.add hX'))).congr ?_,
      (hM.add ((h₁.add h₂).add hX')).congr ?_, (hM.add ((h₁.add h₂).add hX)).congr ?_⟩ <;> intro p <;> simp only [Pi.sub_apply] <;> ring
  obtain ⟨hM, m₁, m₂, m₃, m₄⟩ := parts
  constructor
  · refine le_trans (by simp) (first (r := 1) (A'' := M ∘ F t) ((f.scales t).convex hX) ((f.scales t).convex m₃) m₁ (units.unit ((stretch n t)⁻¹ • origin n)) ?_)
    filter_upwards [both] with p k pos
    rw [Function.comp_apply, ends (moves t p ▸ (k pos).2.1.1.smul pt)]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀' pC]
  refine le_trans (second (A'' := M ∘ F (-t)) ((f.scales _).convex hX') ((f.scales _).convex m₄) m₂ (units.mirror.unit ((stretch n t)⁻¹ • origin n)) ?_)
    (pole_le_mirror ((Made.pow hM m).mul (.pow ((f.scales (-t)).convex hM) m)) pC hD D₀ fun p z pos => ?_)
  · filter_upwards [both] with p k pos
    have := Ends.ends_inv_smul_mirror (g := stretch n t) (by simpa only [dual_stretch, inv_inv] using (k pos).2.2.1.smul pt)
    rw [← stretch_neg, ← moves] at this
    rw [Function.comp_apply, ends' this, absDet_stretch, stretch_neg]; ring
  · obtain ⟨g, k, s, le⟩ := tube p z pos
    exact ⟨⟨_, join_mem hi two rot s.comm⟩, by simp only [Graph.seen, view_join, absDet_reframe_join]; exact ⟨s.stays, le, k.2.1⟩⟩

end FormsAsCovers.Infinity.Phase
