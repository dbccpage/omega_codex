import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RuzsaCovering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FibredModel

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Toric (seg)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d e n : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) {D R U : P → ℝ} {r s ε : ℝ}

theorem exists_effective (cv : IsConvex D) (big : X.IsBig U) : ∃ c > (0 : ℝ), ∀ t > (0 : ℝ), X.Effective ((c * t) • U - t • D) := by
  have up : IsConvex (D ⊔ 0) := Divisors.sup_mem cv convex_zero
  obtain ⟨s, z, l⟩ := exists_pos_mul_lt big.pos (X.vol (U + D ⊔ 0))
  obtain ⟨q, pos, lt⟩ := exists_rat_btwn (lt_min z one_pos)
  rw [lt_min_iff] at lt
  have le := X.vol_add_smul_le big.convex up (t := q) (mod_cast pos.le) (mod_cast lt.2.le)
  refine ⟨(d + 1) / q, by positivity, fun t p => ?_⟩
  have k := div_pos p pos
  refine (Effective.of_vol (X := X) (Divisors.smul_mem p.le up) convex_zero (big.smul k).1 ?_).mono fun x => ?_
  · rw [sup_eq_left.2 (smul_nonneg p.le le_sup_right), zero_add, show t • (D ⊔ 0) + (t / q) • U = (t / q) • (U + (q : ℝ) • (D ⊔ 0)) by match_scalars <;> field_simp,
      X.vol_smul (Divisors.add_mem big.1 (Divisors.smul_mem pos.le up)) k.le, X.vol_smul big.1 k.le, ← mul_add]
    gcongr; nlinarith [Free.vol_nonneg X (Divisors.add_mem big.1 up)]
  · exact sub_le_sub (le_of_eq (by simp; ring)) (le_sup_of_le_left (by simpa using mul_le_mul_of_nonneg_left (le_max_left (D x) 0) p.le))

theorem scalar_mem (ψ : X.E n) : X.self.embed ((X.chart n).x ψ) ∈ X.self.secs (X.val n · ψ) :=
  ⟨_, Over.mem_of_chart (Y := X.self) (n := n) (Q := fun G => G ψ) (by fun_prop) ((X.self.variety n).unit_mem fun _ => le_rfl), rfl⟩

theorem isSystem_of_finite_sections {N : Set X.F} (f : N.Finite) (h : ∀ a ∈ N, X.self.embed a ∈ X.self.secs D) (p : 0 ≤ ε) : X.IsSystem ε D N :=
  IsSystem.mono ⟨f, 1, by simpa using Over.emb_const_mem_sections (Y := X.self) 1, 0, by simp, by simp,
    forall_mem_image.2 fun a m => Submodule.mem_sup_left (by simpa using! Over.move_mem_sections_of_mem TestsBoundedBy.even (h a m))⟩ p

theorem bare_scalars (S : Set (X.E n)) : Bare ((X.chart n).x '' S) := forall_mem_image.2 fun _ _ => .of_fixed ((X.chart n).smul_x · _)

theorem isConvex_cube [Fintype ι] (φ : ι → X.E n) : IsConvex (cube X φ) := by
  convert X.isConvex (n := n) (Q := ∑ i, seg (φ i)) (by fun_prop) using 1; ext p; simp [cube, seg]

def RankLe₂ (D : P → ℝ) (r : ℝ) : Prop := ∀ η > 0, ∀ᶠ V in X.systems D, ∀ᶠ m in late, HasFewFunctions B.L η (r * Z.κ m) (tens V (Z.A m))

def size (D : P → ℝ) : ℝ := sInf {r | 0 ≤ r ∧ RankLe₂ Z D r}

theorem size_nonneg : 0 ≤ size Z D := Real.sInf_nonneg fun _ => And.left

theorem le_of_size (cv : IsConvex D) (lt : size Z D < r) : RankLe₂ Z D r := by
  have mono {r s} (l : r ≤ s) (h : RankLe₂ Z D r) : RankLe₂ Z D s := fun η p => (h η p).mono fun _ h => h.mono fun _ h => h.weaken le_rfl (by gcongr)
  obtain ⟨s, h⟩ := Z.exists_eventually_few_tensor cv
  obtain ⟨s, h, l⟩ := exists_lt_of_csInf_lt (s := {r | 0 ≤ r ∧ RankLe₂ Z D r}) ⟨_, abs_nonneg s, mono (le_abs_self s) h⟩ lt
  exact mono l.le h.2

theorem size_le (z : 0 ≤ r) (h : ∀ s > r, RankLe₂ Z D s) : size Z D ≤ r := le_of_forall_gt_imp_ge_of_dense fun s l => csInf_le ⟨0, fun _ => And.left⟩ ⟨z.trans l.le, h s l⟩

theorem size_mono (cv : IsConvex R) (l : D ≤ R) : size Z D ≤ size Z R := size_le Z (size_nonneg Z) fun _ lt η p => systems_mono l (le_of_size Z cv lt η p)

theorem size_cover (cD : IsConvex D) (cR : IsConvex R) (big : 0 < X.vol R) : size Z D ≤ X.vol (D + R) / X.vol R * size Z R := by
  have z := div_nonneg (Free.vol_nonneg X (Divisors.add_mem cD cR)) big.le
  refine size_le Z (mul_nonneg z (size_nonneg Z)) fun t lt η p => ?_
  obtain ⟨δ, δ0 : 0 < δ, lt⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0) (((by fun_prop : Continuous fun δ : ℝ =>
    (X.vol (D + R) / X.vol R + δ) * (size Z R + δ)).tendsto 0).eventually_lt_const (u := t) (by simpa)))).exists
  obtain ⟨ν, ν0, h⟩ := (hasBasis_systems R).eventually_iff.1 (le_of_size Z cR (lt_add_of_pos_right _ δ0) _ (half_pos p))
  filter_upwards [eventually_cover X cD cR big ((div_lt_iff₀ big).1 (lt_add_of_pos_right _ δ0)) (lt_min ν0 (half_pos p))] with V ⟨N, u, sys, few, under⟩
  filter_upwards [h (sys.mono (min_le_left ..))] with m h
  exact (((few.up B.ground_le).tens h).under (((under.tens_right _).right (.assoc' ..)).up B.ground_le)).weaken (by linarith [min_le_right ν (η / 2)])
    (by grw [← mul_assoc, lt])

theorem le_of_pads {Q T} (q : X.Near D Q) (t : X.Near R T) (big : 0 < X.vol R)
    (h : ∀ η > 0, ∀ᶠ i in iteratedPairUltrafilter, ∀ᶠ m in late, HasFewFunctions B.L η (r * Z.κ m) (tens (X.tailChartSectionSet (Q + T) i) (Z.A m))) : RankLe₂ Z D r := fun η p => by
  filter_upwards [systems_frac q t big (half_pos p), systems_finite D] with V frac f
  obtain ⟨i, frac, h⟩ := (frac.and (h _ (half_pos p))).exists
  obtain ⟨C, -, sub, under, -⟩ := frac.exists_part f
  exact h.mono fun _ h => add_halves η ▸ h.under (((under.right (.of_span sub)).tens_right _).up B.ground_le)

theorem bare_mono (b k) : Bare (range (B.mono b k)) := forall_mem_range.2 fun _ => (emb ..).lies_iff.2 (.of_fixed (B.chart.smul_x · _))

variable (B) in
theorem isConvex_box : IsConvex B.Z := by simpa using B.isConvex_Z 1

variable (B) in
def margin : P → ℝ := X.first + B.Z

variable (B) in
theorem isConvex_margin : IsConvex (margin B) := Divisors.add_mem X.isConvex_first (isConvex_box B)

theorem size_base (cv : IsConvex D) (b : ℝ) : size Z (D + b • B.Z) ≤ size Z (D + margin B) := by
  obtain ⟨k, pos, l⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop b)).exists
  obtain ⟨⟨N, z, tiles⟩, ⟨Q, q⟩, T, t⟩ := And.intro B.exists_tiles (And.intro (X.exists_near cv) (X.exists_near X.isConvex_first))
  refine (size_mono Z (q.add (z.nat (k * 1))).1 (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by simpa) B.Z_nonneg))).trans <|
    size_le Z (size_nonneg Z) fun r lt => le_of_pads Z (q.add (z.nat _)) t X.vol_first fun η p => ?_
  filter_upwards [tiles (q.add t) 1 pos, (((q.add t).add (z.nat 1)).tendsto_pad.mono_right (systems_mono (by simp [margin, add_assoc]))).eventually
    (le_of_size Z (Divisors.add_mem cv (isConvex_margin B)) lt η p)] with i sub h
  rw [add_right_comm]
  refine h.mono fun _ h => h.of ((Under.of_span (sub.trans (mul_subset_iff.2 fun a m x j => ?_))).tens_right _)
  obtain ⟨c, e⟩ := B.le (let ⟨_, e⟩ := m; ⟨_, e⟩)
  exact mem_of_eq_of_mem (((bare_mono 1 k).commute m x).eq.trans (congrArg _ e.symm)) (Submodule.smul_mem _ (MulOpposite.op c) (subset_span j))

def NearlyContainsRichSystem : Prop := ∃ C > (0 : ℝ), ∀ᶠ m in late, ∀ η > 0, ∃ (R : _) (μ : ℝ), X.IsSystem η X.first R ∧ Z.κ m ≤ C * μ ∧ 0.98 ≤ excess B.L μ R ∅ ∧ Under X.k 0.02 R (Z.A m)

theorem exists_nearlyContainsRichSystem {Q} (G : B.Grows Q) : ∃ Z : B.Seed, NearlyContainsRichSystem Z := by
  obtain ⟨T, t⟩ := X.exists_near X.isConvex_first
  have p : (0 : ℝ) < 0.01 := by norm_num
  obtain ⟨Z, C, pos, h⟩ := G.exists_seed (systems_frac .zero t X.vol_first p) p
  refine ⟨Z, C, pos, h.mono fun m ⟨R, frac, f, μ, _, le, rich, under, _⟩ η z => ?_⟩
  obtain ⟨i, frac, pad⟩ := (Eventually.and (f := iteratedPairUltrafilter.toFilter) frac (tendsto_systems.1 t.tendsto_pad η z)).exists
  obtain ⟨A, fA, sub, a, b⟩ := frac.exists_part f
  rw [zero_add] at sub
  have μ0 : 0 < μ := pos_of_mul_pos_right (lt_of_lt_of_le (mod_cast Z.pos m) le) pos.le
  refine ⟨A, μ, pad.of_span fA sub, le, not_lt.1 fun lt => ?_, (b.trans under).weaken (by norm_num)⟩
  obtain ⟨y, s, s0, rank, lt⟩ := exists_of_excess_lt lt
  have := (HasFewFunctions.under (K := B.L) (r := μ * s) ⟨by positivity, y, le_rfl, by simpa using rank⟩ (a.up B.ground_le)).excess_le μ0
  rw [mul_div_cancel_left₀ _ μ0.ne'] at this
  linarith

set_option maxHeartbeats 800000 in
theorem NearlyContainsRichSystem.exists_le {Z : B.Seed} (h : NearlyContainsRichSystem Z) (dim : e + B.e = d) : ∃ c > 0, ∃ R, IsConvex R ∧ ∀ k : ℕ, 0 < k → c * k ^ e ≤ size Z ((k : ℝ) • X.first + R) := by
  obtain ⟨⟨C, C0, rich⟩, ⟨c, c0, big⟩, s, ne, eq⟩ := And.intro h (And.intro B.big (X.chart 0).polytope)
  have le : (X.chart 0).H ≤ ∑ φ : s, seg φ.1 := eq.le.trans fun G => Finset.sup'_le _ _ fun φ m =>
    (le_max_left ..).trans (Finset.single_le_sum (fun (φ : s) _ => Toric.seg_nonneg φ.1) (Finset.mem_univ ⟨φ, m⟩) G)
  obtain ⟨⟨N, R, n, r, tiles⟩, T, t, base⟩ := And.intro (exists_tiles X (X.chart 0).polytope le) B.exists_tiles
  have vol := X.vol_first.trans_le (Free.vol_mono X n.1 (r.add (t.nat 1)).1 (le_add_of_le_of_nonneg (fun p => by simpa [cube, seg, first] using le (X.val 0 p))
    (by simpa using B.Z_nonneg)))
  have sum := (n.add (t.nat 1)).add (r.add (t.nat 1))
  have δ0 : (0 : ℝ) < 0.01 := by norm_num
  have few := sum.eventually_few_tailChartSectionSet δ0
  have v0 := Free.vol_nonneg X sum.1
  generalize X.vol (_ + (cube X (fun φ : s => φ.1) + _)) = v at few v0
  obtain ⟨ν, ν0, defect⟩ := (hasBasis_systems _).eventually_iff.1 (systems_defect (n.add (t.nat 1)) (r.add (t.nat 1)) vol δ0)
  refine ⟨c / (768 * (4 * v + 1) * C), by positivity, _, isConvex_cube (-fun φ : s => φ.1), fun k k0 => le_of_forall_gt_imp_ge_of_dense fun ρ lt => ?_⟩
  have ρ0 := (size_nonneg Z).trans_lt lt
  have cv := Divisors.add_mem (n.nat k).1 (isConvex_cube (-fun φ : s => φ.1))
  obtain ⟨S, fS, deg, tiles⟩ := tiles k k0
  replace fS := fS.image (X.chart 0).x
  have sys {η} (p : 0 < η) := isSystem_of_finite_sections (D := (k : ℝ) • X.first + cube X (-fun φ : s => φ.1)) fS
    (forall_mem_image.2 fun ψ m => Over.IsCleared.sections_le_of_le (deg ψ m).2 (scalar_mem ψ)) p.le
  obtain ⟨⟨θ, θ0, up⟩, ζ, ζ0, down⟩ := And.intro ((hasBasis_systems _).eventually_iff.1 (le_of_size Z cv lt _ δ0))
    ((hasBasis_systems _).eventually_iff.1 (B.descends (Divisors.add_mem cv X.isConvex_first) δ0))
  obtain ⟨m, up, rich⟩ := ((up (sys θ0)).and rich).exists
  obtain ⟨A, μ, a, κ, rich, under⟩ := rich _ (lt_min (half_pos ν0) (half_pos ζ0))
  have κ0 : (0 : ℝ) < Z.κ m := mod_cast Z.pos m
  have μ0 : 0 < μ := pos_of_mul_pos_right (κ0.trans_le κ) C0.le
  have zero {N : Set X.F} : insert 0 N ⊆ span X.kᵐᵒᵖ N := insert_subset (zero_mem _) subset_span
  replace up := ((up.under ((under.tens_left _).up B.ground_le)).of ((Under.of_span zero).up B.ground_le)).excess_le (by positivity : 0 < ρ * Z.κ m * 100)
  replace down := down ((((sys (half_pos ζ0)).tens (a.mono (min_le_right ..))).of_span ((finite_tens fS a.1).insert 0) zero).mono (add_halves ζ).le) 0 (.inl rfl)
    (ρ * Z.κ m * 100) (by positivity)
  have bot {K} [OpField K] [Consts K X.F] (Λ) (N : Set X.F) : excess K Λ N (ideal K (0 : X.F)) = excess K Λ N ∅ := by simp [excess]
  rw [div_mul_cancel_left₀ (by positivity)] at up
  rw [bot, bot] at down
  replace up := ((bare_scalars S).few_tens_iff_few_mul fS a.1).1 ((HasFewFunctions.of_excess (K := B.Ω) (ε := 0.06) (by positivity) (down.trans_lt (by linarith))).of (.of_subset (subset_insert ..)))
  have b0 : 0 < B.chart.variety.vol B.cube := B.vol_box
  obtain ⟨b, long, pos⟩ := (((tendsto_id.const_mul_atTop' k0).eventually (up.eventually_long (r' := 12 * ρ * Z.κ m * B.chart.variety.vol B.cube) B.tower B.chart B.ratio (fS.mul a.1) δ0
    B.isPolytope_cube (by linarith [mul_pos (mul_pos ρ0 κ0) b0]))).and (eventually_gt_atTop 0)).exists
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (mul_pos μ0 δ0) A.ncard
  obtain ⟨i, long, pad, sub, even⟩ := (long.and <| (tendsto_systems.1 (B.tendsto_pad 1) _ (half_pos ν0)).and <| (B.eventually_mono_mul 1 le_rfl (k * b)).and
    (Robustness.Bridge.eventually_one_sub_le_excess B one_pos η0)).exists
  have count := B.count_pos one_pos i
  have W := (a.mono (min_le_left ..)).tens pad
  have full : 3 / 4 ≤ excess X.k (B.count 1 i * (μ / 8)) (tens A (B.pad 1 i)) ∅ := not_lt.1 fun lt => by
    have := ((HasFewFunctions.of_long B.tower (B.chart.variety.finite_pad ..) a.1 count even (mul_assoc (B.count 1 i) .. ▸
      (HasFewFunctions.of_excess (by positivity) lt).of (.comm (B.finite_pad 1 i) a.1))).up B.le).excess_le μ0
    grw [tiny, show (μ / 8 * (3 / 4) + μ * 0.01) / μ = 3 / 32 + 0.01 by field_simp; norm_num] at this
    linarith
  have bare := (bare_scalars S).mul (bare_mono (B := B) 1 (k * b))
  have fM := fS.mul (finite_range (B.mono 1 (k * b)))
  replace long := (bare.few_tens_iff_few_mul fM W.1).2 (long.of (.of_subset (by
    rintro _ ⟨_, ⟨x, i, _, ⟨j, rfl⟩, rfl⟩, _, m, rfl⟩
    obtain ⟨u, mu, w, mw, rfl⟩ := mem_tens.1 m
    refine mem_tens.2 ⟨_, mul_mem_mul i mu, _, by simpa only [mul_one] using! sub j w mw, ?_⟩
    simp only [map_mul, show ev x = _ from (bare_scalars S).move i _, show od (B.mono 1 (k * b) j) = _ from (bare_mono 1 (k * b)).move ⟨j, rfl⟩ _, mul_assoc,
      ((bare_mono 1 (k * b)).commute ⟨j, rfl⟩ (ev u)).left_comm])))
  have large : c * k ^ d * b ^ B.e / 2 < X.vol (((k * b * 1 : ℕ) : ℝ) • B.Z + (k : ℝ) • X.first) := by
    grw [show ((k * b * 1 : ℕ) : ℝ) • B.Z + (k : ℝ) • X.first = (k : ℝ) • (X.first + (b : ℝ) • B.Z) by push_cast; module,
      X.vol_smul (Divisors.add_mem X.isConvex_first (B.isConvex_Z b)) k.cast_nonneg, ← show _ ≤ X.vol (X.first + (b : ℝ) • B.Z) from big b]
    linarith [show 0 < c * k ^ d * b ^ B.e by positivity]
  obtain ⟨j, defect, few, tiles, base, top⟩ := ((defect (W.mono (add_halves ν).le)).and <| few.and <| (tiles (t.nat (k * b * 1))).and <| (base r 1 (Nat.mul_pos k0 pos)).and
    (((t.nat _).add (n.nat k)).eventually_le_excess_tailChartSectionSet (by positivity) large δ0)).exists
  have u0 := tailChartUnit_pos (X := X) j
  have fin (Q) : (X.tailChartSectionSet Q j).Finite := (X.chart j.1).variety.finite_pad ..
  rw [add_comm _ R] at tiles
  have := top.trans ((((bare.few_tens_iff_few_mul fM (fin _)).1 (few_tens_of_covering (s := X.tailChartUnit j * (4 * v + 1) / (B.count 1 i * (μ / 8))) W.1 (fin _)
    ((few.of (.move TestsBoundedBy.odd (fin _))).close (.of_excess u0.le defect)) (by positivity) full (by rw [div_mul_cancel₀ _ (by positivity)]; linarith) (add_pos δ0 δ0) long)).of
    (.of_subset (tiles.trans ((mul_subset_mul_left base).trans (mul_assoc ..).ge)))).excess_le (by positivity))
  have κ₁ := B.chart.κ_pos i
  suffices 1 / 2 ≤ 384 * (4 * v + 1) * ρ * Z.κ m / (μ * c * k ^ e) by
    grw [κ] at this; field_simp at this ⊢; linarith
  refine le_of_le_of_eq (le_trans (by norm_num) (sub_le_iff_le_add.2 this)) ?_
  simp only [Fibration.count, id, Nat.cast_mul, mul_pow, show (k : ℝ) ^ d = k ^ e * k ^ B.e by rw [← pow_add, dim], Nat.cast_one, one_pow]
  field_simp; ring

theorem size_le_pow (dim : e + B.e = d) (big : X.IsBig U) (cv : IsConvex D) (one : 1 ≤ s) (h : X.Effective (s • U - (D + U))) : size Z D ≤ s ^ e * size Z (U + margin B) := by
  have s0 := one_pos.trans_le one
  have box {b : ℝ} (z : 0 ≤ b) : IsConvex (b • B.Z) := Divisors.smul_mem z (isConvex_box B)
  obtain ⟨⟨c, c0, low⟩, k, k0, le⟩ := And.intro B.big (exists_effective X.isConvex_first big)
  have key {A s b} (c : IsConvex A) (p : (0 : ℝ) < s) (z : (0 : ℝ) ≤ b) (h : X.Effective (s • (U + b • B.Z) - A)) : X.vol A ≤ s ^ d * X.vol (U + b • B.Z) :=
    have u := Divisors.add_mem big.1 (box z); (h.vol_le c (Divisors.smul_mem p.le u)).trans_eq (X.vol_smul u p.le)
  have pos (b : Ici k⁻¹) : 0 < b.1 := (inv_pos.2 k0).trans_le b.2
  let f (b : Ici k⁻¹) := X.vol (U + b.1 • B.Z) / b.1 ^ B.e
  replace low (b) : c * (k / 2) ^ B.e / k ^ d ≤ f b := by
    have p := pos b
    have := (low ⌊k * b⌋₊).trans (key (Divisors.add_mem X.isConvex_first (B.isConvex_Z _)) k0 p.le ((le 1 one_pos).mono fun x => by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos k0 p).le) (B.Z_nonneg x); change _ ≤ _ - (X.first x + _ * B.Z x); dsimp; linarith))
    grw [← (Nat.div_two_lt_floor ((inv_le_iff_one_le_mul₀' k0).1 b.2)).le, mul_div_right_comm, mul_pow] at this
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  refine le_of_mul_le_mul_right ?_ (lt_of_lt_of_le (by positivity) (le_ciInf low))
  have z := size_nonneg Z (D := U + margin B)
  rw [Real.mul_iInf_of_nonneg (by positivity : 0 ≤ s ^ e * size Z (U + margin B))]
  refine le_ciInf fun b => ?_
  have p := pos b
  have cR := Divisors.add_mem big.1 (box (mul_pos s0 p).le)
  have v := big.pos.trans_le (Free.vol_mono X big.1 cR (le_add_of_nonneg_right (smul_nonneg (mul_pos s0 p).le B.Z_nonneg)))
  refine (mul_le_mul_of_nonneg_left (ciInf_le ⟨_, forall_mem_range.2 low⟩ ⟨s * b, le_trans b.2 (le_mul_of_one_le_left p.le one)⟩) (size_nonneg Z)).trans ?_
  have := Free.vol_nonneg X (Divisors.add_mem cv cR)
  dsimp only [f]
  grw [size_cover Z cv cR v, size_base Z big.1, key (Divisors.add_mem cv cR) s0 p.le (h.mono (le_of_eq (by module))), show s ^ d = s ^ e * s ^ B.e by rw [← pow_add, dim], mul_pow]
  apply le_of_eq; field_simp

theorem NearlyContainsRichSystem.exists_limit {Z : B.Seed} (h : NearlyContainsRichSystem Z) (dim : e + B.e = d) (cv : IsConvex D) {K : ℝ} (big : X.IsBig (D + K • B.Z)) :
    ∃ m > 0, (∀ t > (0 : ℝ), m * t ^ e ≤ size Z (t • D + margin B + margin B)) ∧ ∀ ⦃R⦄, IsConvex R → ∀ r > m, ∀ᶠ t : ℝ in atTop, size Z (t • D + R) < r * t ^ e := by
  have C := isConvex_margin B
  have row {t : ℝ} (p : 0 < t) := Divisors.add_mem (Divisors.smul_mem p.le cv) C
  have U : X.IsBig (D + |K| • B.Z) :=
    have c := Divisors.add_mem cv (Divisors.smul_mem (abs_nonneg K) (isConvex_box B))
    have l : D + K • B.Z ≤ D + |K| • B.Z := add_le_add le_rfl (smul_le_smul_of_nonneg_right (le_abs_self K) B.Z_nonneg)
    ⟨c, big.2.trans l, big.3.trans_le (Free.vol_mono X big.1 c l)⟩
  let f (t : ℝ) := size Z (t • D + margin B + margin B) / t ^ e
  have key {A} {t T : ℝ} (c : IsConvex A) (p : 0 < t) (z : 0 ≤ T) (h : X.Effective (T • (D + |K| • B.Z) - A)) : size Z A ≤ (T + t) ^ e * f t := by
    grw [size_le_pow Z dim (U.smul p) c (s := (T + t) / t) (by rw [one_le_div p]; linarith) (h.mono (le_of_eq (by match_scalars <;> field_simp <;> ring))),
      smul_add, add_right_comm, smul_smul, size_base Z (row p), div_pow, div_mul_eq_mul_div, mul_div_assoc]
  have lim (a b x : ℝ) : Tendsto (fun T : ℝ => (a * T + b) ^ e * x / T ^ e) atTop (𝓝 (a ^ e * x)) := by
    simpa using (((((tendsto_const_nhds (x := b)).div_atTop tendsto_id).const_add a).pow e).mul_const x).congr' ((eventually_gt_atTop 0).mono fun T p =>
      show _ = (a * T + b) ^ e * x / T ^ e by rw [mul_div_right_comm, ← div_pow, add_div, mul_div_cancel_right₀ _ p.ne', id])
  obtain ⟨c, c0, R, cR, low⟩ := h.exists_le dim
  obtain ⟨⟨a, a0, first⟩, b, b0, rest⟩ := And.intro (exists_effective X.isConvex_first U) (exists_effective cR U)
  replace low (t : Ioi (0 : ℝ)) : c / a ^ e ≤ f t := (div_le_iff₀' (by positivity)).2 <| ge_of_tendsto ((lim a (b + t) (f t)).comp tendsto_natCast_atTop_atTop) <|
    (eventually_gt_atTop 0).mono fun n p => (le_div_iff₀ (by positivity)).2 <| (low n p).trans <| add_assoc (a * n) b t ▸
      key (Divisors.add_mem (Divisors.smul_mem n.cast_nonneg X.isConvex_first) cR) t.2 (by positivity) (((first n (by positivity)).add (rest 1 one_pos)).mono (le_of_eq (by module)))
  refine ⟨_, lt_of_lt_of_le (by positivity) (le_ciInf low), fun t p => (le_div_iff₀ (by positivity)).1 (ciInf_le ⟨_, forall_mem_range.2 low⟩ ⟨t, p⟩), fun A cA x l => ?_⟩
  obtain ⟨k, k0, loss⟩ := exists_effective cA U
  obtain ⟨t, l⟩ := exists_lt_of_ciInf_lt l
  filter_upwards [(lim 1 (k + t) (f t)).eventually_lt_const (u := x) (by simpa), eventually_gt_atTop 0] with T l p
  refine lt_of_le_of_lt (add_assoc (1 * T) k t ▸ key (Divisors.add_mem (Divisors.smul_mem p.le cv) cA) t.2 (by positivity) ?_) ((div_lt_iff₀ (by positivity)).1 l)
  exact ((loss 1 one_pos).add (.of_nonneg (smul_nonneg (by positivity : 0 ≤ T * |K|) B.Z_nonneg))).mono (le_of_eq (by module))

end FormsAsCovers.Summit.Far.Halves
