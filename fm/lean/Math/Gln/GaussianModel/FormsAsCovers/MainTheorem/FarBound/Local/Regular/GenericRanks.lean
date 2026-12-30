import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Flow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MonomialMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Koszul

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Submodule (span subset_span)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {D E L : P → ℝ} {γ δ ε r s θ : ℝ}

theorem isSystem_empty (p : 0 < ε) : X.IsSystem ε D ∅ := let ⟨_, σ, m, y, a, b, _⟩ := isSystem_one (X := X) p; ⟨finite_empty, σ, m, y, a, b, by simp⟩

theorem exists_comb [Fintype ι] {a : ι → ℕ × ℕ → X.F} {D : ι → _} (c : IsConvex L) (cv : ∀ j, IsConvex (D j)) (m : ∀ j, mk₂ (a j) ∈ secs X L) :
    ∃ E, IsConvex E ∧ ∀ U ∈ X.systems E, ∃ ε > 0, ∀ᶠ i in iteratedPairUltrafilter, ∀ V : ι → _, (∀ j, X.IsSystem ε (D j) (V j)) → comb (a · i) V ∈ U := by
  obtain ⟨n, le⟩ := (eventually_all.2 fun j => Pairing.eventually_le_majorant (Divisors.add_mem c (cv j))).exists
  refine ⟨_, Pairing.convex_majorant n, fun U u => ?_⟩
  obtain ⟨δ, p, u⟩ := (hasBasis_systems _).mem_iff.1 u
  obtain ⟨ε, z, l⟩ := exists_pos_mul_lt p (2 * Fintype.card ι + 1)
  refine ⟨ε, z, (eventually_all.2 fun j => tendsto_systems.1 ((mk_mem_secs_iff_tendsto c).1 (m j)) ε z).mono fun i h V k => u (.mono ?_ l.le)⟩
  suffices ∀ s : Finset ι, X.IsSystem ((2 * s.card + 1) * ε) ((n : ℝ) • majorant) (⋃ j ∈ s, tens {a j i} (V j)) by simpa [comb] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using isSystem_empty z
  | cons j s _ ih => exact ((((h j).tens (k j)).mono le_rfl (le j)).union ih).mono (by simp; linarith) |>.subset (by simp only [Finset.mem_cons, iUnion_iUnion_eq_or_left]; rfl)

def Long (b : ℕ) (δ η ε κ : ℝ) (N : Set X.F) : Prop :=
  ∀ r > 0, HasFewFunctions B.L δ (r * κ) N → ∀ᶠ i in late, HasFewFunctions X.k η (((1 + ε) * r + ε) * κ * B.count b i) (tens N (B.pad b i))

abbrev generic {κ : ℕ → ℕ} (p : ∀ m, 0 < κ m) : Terms := ⟨ℕ, late, (κ ·), fun m => mod_cast p m⟩

namespace Germ

variable {B} (g : Germ B γ)

def Y (m : ℕ) : Set X.F := tens (monos B 1 m) (g.A m)
def M (t b : ℚ) (q : ℕ × ℕ) : Set X.F := tens (tens (monos B t q.1) (g.A q.1)) (basePad B b q.2)
abbrev rank : (P → ℝ) → ℝ := (generic g.pos).rank B.L g.Y

theorem M_eq (b : ℕ) (q) : g.M 1 b q = tens (g.Y q.1) (B.pad b q.2) := by simp [M, Y, basePad, Fibration.pad]

theorem finite_Y (m) : (g.Y m).Finite := finite_tens (finite_monos ..) (g.finite m)

theorem tendsto_Y : Tendsto g.Y late (X.systems (polar B)) := by simpa using! systems_tens (tendsto_monos B zero_le_one) g.narrow

theorem family : (terms B g.pos).Family (polar B) B.Z g.M where
  big := isBig_chart X _
  convex := by simpa using B.isConvex_Z 1
  nonneg := B.Z_nonneg
  tendsto {t b} p q := by
    refine systems_tens ((add_zero ((t : ℝ) • polar B) ▸ systems_tens (tendsto_monos B p.le) g.narrow).comp tendsto_fst_pairFilter) (.comp (g := basePad B b) ?_ tendsto_snd_pairFilter)
    have maps : (B.chart.map (.same _ B.tower)).Maps (X.chart B.stage) id B.exp := ⟨B.maps.x, by simpa using! B.maps.base⟩
    rw [← box_val]
    exact ((maps.tendsto_pad ((b : ℝ) • B.cube)).mono_right (sections_le_systems (isPolytope_box B q.le))).congr (B.chart.pad_map (K := X.k) (K' := X.k) (emb B.Ω X.F) _)
  one := by rw [show g.M 1 1 = _ from funext (g.M_eq 1)]; exact g.row
  moves t b t' b' p q := by
    obtain ⟨f, same, near⟩ := exists_pushes X B.stage
    have poly := (X.chart B.stage).polytope.ratCast_smul p; have side := isPolytope_box B q
    replace near := near (poly.add side)
    rw [Pi.add_comp, box_val] at near
    refine ⟨_, near, same.mono fun n same _ m => ?_⟩
    obtain ⟨_, k, rfl⟩ := points_comp (poly.add side) (f n) m
    obtain ⟨φ, u, _, j, rfl⟩ := Toric.points_add poly side ▸ k
    obtain ⟨ψ, v, rfl⟩ := points_comp (B.isPolytope_cube.ratCast_smul q) B.exp j
    filter_upwards [tendsto_fst_pairFilter.eventually ((X.chart B.stage).mem_grid φ), tendsto_snd_pairFilter.eventually (B.chart.mem_grid ψ)] with i a c
    rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨χ, ⟨grid, le⟩, rfl⟩, rfl⟩, _, ⟨z, mem, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨w, pad, rfl⟩, rfl⟩, rfl⟩
    refine mem_tens.2 ⟨_, mul_mem_tens ⟨φ + χ, ⟨add_mem a grid, by rw [Rat.cast_add, add_smul]; exact Toric.add_mem_points u le⟩, rfl⟩ mem,
      _, ⟨B.chart.x ψ * w, B.chart.variety.x_mul_mem c pad fun G => by rw [Rat.cast_add, add_smul]; exact add_le_add_left (v G) _, rfl⟩, ?_⟩
    have e (φ) : ev ((X.chart B.stage).x φ) = (X.chart B.stage).x φ := (X.chart B.stage).variety.ev_x φ
    have o (φ) : od ((X.chart B.stage).x φ) = (X.chart B.stage).x φ := (X.chart B.stage).variety.oddEmbedding_variety_scalar φ
    rw [map_mul (emb B.Ω X.F), B.maps.x, map_mul od, ev_left_comm, same]
    simp only [add_comm φ (B.exp ψ), AddChar.map_add_eq_mul, map_mul, e, o, mul_assoc]
  under {t b t' b'} p q p' _ := by
    obtain ⟨⟨n, l⟩, S, sub, net⟩ := And.intro (exists_lt_nsmul q b') ((X.chart B.stage).variety.exists_cover ((t' : ℝ) • (X.chart B.stage).H) (Rat.cast_pos.2 p))
    obtain ⟨W, w, tiles⟩ := base_tiles B q.le n.succ_pos
    have poly := (X.chart B.stage).polytope.ratCast_smul p'.le
    refine ⟨_, _, Divisors.add_mem (X.isConvex poly) (Divisors.smul_mem (show (0 : ℝ) ≤ n.succ * b by positivity) (show IsConvex B.Z by simpa using B.isConvex_Z 1)),
      fun ε z => ((isSystem_scalars poly S.finite_toSet sub (half_pos z)).tens (w _ (half_pos z))).mono (add_halves ε).le le_rfl, ?_⟩
    filter_upwards [tendsto_fst_pairFilter.eventually (S.eventually_all.2 fun φ _ => (X.chart B.stage).mem_grid φ), tendsto_snd_pairFilter.eventually tiles] with i grid tiles
    have one : Under X.k 0 (monos B t' i.1) (tens ((X.chart B.stage).x '' S) (monos B t i.1)) := (Under.under_move_image TestsBoundedBy.odd (finite_monos ..)).left <| .of_subset <| by
      rw [tens_scalars]
      refine image_mono (image_subset_iff.2 fun ψ m => ?_)
      obtain ⟨φ, k, l⟩ := net ψ m.2
      exact ⟨_, ⟨φ, k, rfl⟩, _, ⟨ψ - φ, ⟨sub_mem m.1 (grid φ k), l⟩, rfl⟩, (AddChar.map_add_eq_mul ..).symm.trans (by rw [add_sub_cancel])⟩
    have two : Under X.k 0 (basePad B b' i.2) _ := .left (.of_subset (image_mono (B.chart.variety.pad_mono (smul_le_smul_of_nonneg_right
      (by rw [nsmul_eq_mul] at l; norm_cast; push_cast; linarith) (Finset.sum_nonneg fun _ _ => Toric.seg_nonneg _))))) tiles
    exact ((((one.tens_right _).left (.assoc' ..)).tens_right _).left (two.tens_left _)).left ((Under.assoc' ..).left (((under_left_comm ..).tens_left _).left (.assoc ..)))

theorem row_of_length {b : ℕ} (z : 0 < b) (c : IsConvex D) (l : (terms B g.pos).rank X.k (g.M 1 b) D < r * (b ^ B.e * B.chart.variety.vol B.cube)) (p : 0 < δ) :
    (generic g.pos).Row B.L g.Y δ r D := by
  have w0 : 0 < b ^ B.e * B.chart.variety.vol B.cube := mul_pos (by positivity) B.vol_box
  obtain ⟨s, l, lt⟩ := exists_between ((div_lt_iff₀ w0).2 l)
  filter_upwards [(g.family.finite one_pos (Nat.cast_pos.2 z)).row c ((div_lt_iff₀ w0).1 l) p, systems_finite D] with V h f
  refine (eventually_pair_iff_eventually_eventually.1 h).mono fun m h => (few_of_eventually_few_tens_pad B z (finite_tens f (g.finite_Y m)) (mul_lt_mul_of_pos_right lt ((generic g.pos).pos m)) (h.mono fun i h => ?_)).up B.le
  exact ((g.M_eq b _ ▸ h).of (.assoc' ..)).weaken le_rfl (le_of_eq (by simp only [Fibration.count]; ring))

theorem isFinite : (generic g.pos).IsFinite B.L g.Y := fun _ c =>
  ((tendsto_id.atTop_mul_const (mul_pos (by simp) B.vol_box)).eventually_gt_atTop _).exists.imp fun _ l _ => g.row_of_length one_pos c l

theorem rank_le {b : ℕ} (z : 0 < b) (c : IsConvex D) : g.rank D * (b ^ B.e * B.chart.variety.vol B.cube) ≤ (terms B g.pos).rank X.k (g.M 1 b) D :=
  have w0 : 0 < b ^ B.e * B.chart.variety.vol B.cube := mul_pos (by positivity) B.vol_box
  (le_div_iff₀ w0).1 (Terms.rank_le fun _ l _ => g.row_of_length z c ((div_lt_iff₀ w0).1 l))

theorem long (c : IsConvex D) (p : 0 < ε) : ∃ δ > 0, ∃ b > 0, ∀ η > 0, ∀ᶠ V in X.systems D, ∀ᶠ m in late,
    ∀ N : Set X.F, N.Finite → N ⊆ span X.kᵐᵒᵖ V → Long B b δ η ε (g.κ m) (tens N (g.Y m)) := by
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (mul_pos p B.vol_box) (X.vol (D + polar B + B.Z))
  obtain ⟨⟨β, β0, whole⟩, cH, z, -⟩ := And.intro (g.family.integrable one_pos θ0) g.family.big
  obtain ⟨δ, δ0, b, b0, slopes⟩ := B.slopes_seed (Divisors.sup_mem c cH) (le_sup_of_le_right z) (lt_min β0 p)
  refine ⟨δ, δ0, b, b0, fun η η0 => ?_⟩
  filter_upwards [whole (b := b) (mod_cast b0) c η η0, eventually_isSystem D δ0] with V whole v
  filter_upwards [eventually_pair_iff_eventually_eventually.1 whole, tendsto_systems.1 g.tendsto_Y δ δ0] with m whole y N f sub r r0 few
  have κ0 := g.pos m
  replace y := y.mono le_rfl (le_sup_right (a := D))
  filter_upwards [whole, slopes ((v.of_span f sub).mono le_rfl le_sup_left)
    ⟨g.Y m, 1, 0, ⟨mul_zero 1, 1, 0, by simp⟩, y, y.of_span (finite_singleton 0) (by simp), by simp⟩ _ (by positivity) few] with i whole few
  rw [M_eq] at whole
  refine ((whole f sub ((few.of ((Under.comm y.1 (B.finite_pad b i)).tens_left N)).weaken (min_le_left ..) le_rfl)).of (.assoc' ..)).weaken le_rfl ?_
  have := B.count_pos b0 i; have tiles := B.vol_tiles (Divisors.add_mem c cH) 1 b0
  simp only [mul_one, Nat.cast_one, Rat.cast_one, Rat.cast_natCast, one_smul, ← add_assoc] at tiles ⊢
  grw [min_le_right, tiles, mul_left_comm θ, mul_comm θ, small]; exact le_of_eq (by rw [Fibration.count]; ring)

theorem le_image [Fintype ι] {a : ι → _} {D : ι → _} {Q : ι → _} {w : ℝ} (c : IsConvex L) (mem : ∀ j, mk₂ (a j) ∈ secs X L) (near : ∀ j, X.Near (D j) (Q j)) (r0 : 0 < r) (w0 : 0 ≤ w)
    (spans : ∀ ⦃U R⦄, X.Near U R → ∀ ρ > 0, ρ < w * ∑ j, X.vol (D j + U) → Spans a (Q · + R) ρ) (h : ∀ δ > 0, (generic g.pos).Image B.L g.Y a δ r D)
    {E : ι → _} (cv : ∀ j, IsConvex (E j)) (θ0 : 0 ≤ θ) (le : ∀ j U, IsConvex U → θ * X.vol (E j + U) ≤ X.vol (D j + U)) : w * ∑ j, θ * g.rank (E j) ≤ r := by
  refine le_of_forall_pos_le_add fun β β0 => ?_
  obtain ⟨⟨ε, ε0, small⟩, U, u, system⟩ := And.intro (exists_pos_mul_lt β0 (r + 1)) (exists_comb c (near · |>.1) mem)
  obtain ⟨δ, δ0, b, b0, long⟩ := g.long u ε0
  have v0 : 0 < b ^ B.e * B.chart.variety.vol B.cube := mul_pos (by positivity) B.vol_box
  have q : (0 : ℚ) < b := mod_cast b0
  refine le_trans (b := (1 + ε) * r + ε) (le_of_mul_le_mul_right (le_trans ?_ (g.family.le_image one_pos q near (by positivity) w0 spans fun η η0 => ?_)) v0) (by linarith)
  · rw [mul_assoc, Finset.sum_mul, mul_left_comm _ w, Finset.mul_sum _ _ g.family.density]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) w0
    grw [mul_assoc, g.rank_le b0 (cv j), g.family.rank_eq one_pos q (cv j), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le j _ (g.family.isBig one_pos q).1) g.family.density_nonneg
  obtain ⟨⟨x, x0, long⟩, y, y0, h⟩ := And.intro (system _ ((systems_finite U).and (long η η0))) (h δ δ0)
  refine ⟨_, lt_min x0 y0, (long.and h).mono fun i ⟨long, h⟩ V v => eventually_pair_iff_eventually_eventually.2 ?_⟩
  obtain ⟨f, long⟩ := long V fun j => (v j).mono (min_le_left ..)
  refine (long.and (h V fun j => (v j).mono (min_le_right ..))).mono fun m h => (h.1 _ f subset_span r r0 h.2).mono fun i h => ?_
  rw [M_eq]; exact (h.of (.assoc ..)).weaken le_rfl (le_of_eq (by simp only [Fibration.count]; ring))

theorem shrink (c : IsConvex D) (e : IsConvex E) (p : 0 ≤ θ) (l : θ ≤ 1) : θ ^ d * g.rank (D + E) ≤ g.rank (D + θ • E) := le_of_forall_gt_imp_ge_of_dense fun r lt => by
  obtain ⟨Q, q⟩ := X.exists_near (Divisors.add_mem c (Divisors.smul_mem p e))
  simpa using g.le_image (a := fun (_ : Unit) _ => 1) (Near.zero (X := X)).1 (fun _ => mem_of_eq_of_mem (map_one mk₂) (one_mem_secs_of_nonneg le_rfl)) (fun _ => q)
    (Terms.rank_nonneg.trans_lt lt) zero_le_one (fun _ _ k _ z l => spans_one (q.add k) z (by simpa using l)) (fun _ z => (g.isFinite.row q.1 lt z).image)
    (fun _ => Divisors.add_mem c e) (pow_nonneg p d) fun _ U u => by
      simpa only [add_right_comm D U] using vol_shrink (X := X) (Divisors.add_mem c u) e (Divisors.smul_mem p e) p l le_rfl

end FormsAsCovers.Summit.Far.Regular.Germ
