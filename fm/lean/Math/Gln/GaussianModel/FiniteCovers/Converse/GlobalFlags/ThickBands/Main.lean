import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.WidthOne
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.GlobalFlagPairings

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real Topology
open Probes.FlagTruncation (trunc trunc_lawSupportedIn_Icc dist_trunc_le)

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (a b c : GaussianFoundations.Flag α)

def gap : ℝ := pair a a + pair b b + pair c c + 2 * (pair b c - pair a b - pair a c)

variable [CompleteSpace α]

theorem sq_le_gap : d2 a (b + c) ^ 2 ≤ gap a b c := by
  simp only [gap, d2_sq, Flag.norm_add_sq, pair_self]; linarith [le_pair_add_right a b c]

theorem gap_le {N} (x : ‖a‖ ≤ N) (y : ‖b‖ ≤ N) (z : ‖c‖ ≤ N) : gap a b c ≤ 7 * N * d2 a (b + c) := by
  have k {u : GaussianFoundations.Flag α} {M} (l : ‖u‖ ≤ M) := abs_le.1 ((abs_pair_sub_le a (b + c) u).trans (mul_le_mul_of_nonneg_left l (d2_nonneg ..)))
  have e := pair_add_self c b
  rw [add_comm, Flag.pair_comm c] at e
  rw [gap]
  linarith [(k x).2, (k y).1, (k z).1, (k ((Flag.norm_add_le b c).trans (add_le_add y z))).2, pair_add_self b c, Flag.norm_add_sq b c, pair_self (b + c),
    pair_self b, pair_self c, Flag.pair_comm a (b + c)]

end

theorem mul_le_add_sq {ε : ℝ} (p : 0 < ε) (a d : ℝ) : d * a ≤ ε / 2 + a ^ 2 / ε * d ^ 2 := by
  field_simp; nlinarith [sq_nonneg (a * d - ε), sq_nonneg (a * d)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {S : Scene L Z} {x N δ ε ν : ℝ} {Ξ : Z → L.SubspaceFlag} {W y : L.SubspaceFlag}

namespace Band
variable {B : Band S}

theorem norm_cylinder_le {U} (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ N) (u : Part B.ξ U) : ‖B.cylinderFlag U Ξ‖ ≤ N :=
  le_of_sq_le_sq (((B.fibred u).norm_cellFlag c).trans_le (meanOver_le (B.fibred u).profile (B.mass_pos u) (c.stepwise.comp (‖·‖ ^ 2))
    (.of_forall fun z _ => pow_le_pow_left₀ (Flag.norm_nonneg _) (n z) 2))) ((Flag.norm_nonneg _).trans (n 1))

theorem Takes.contains {V Y} (t : B.Takes x V Y) (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ x) (k : ∫ z in unitBand Z B.ξ, max (1 - Flag.pair (Y z) (Ξ z)) 0 ≤ δ) :
    OnParts B.ξ (fun U => 1 - Flag.pair (B.on U V) (B.cylinderFlag U Ξ)) (δ + x⁻¹) := by
  obtain ⟨l, b, -, F, f, d⟩ := t
  have p : 0 < x := by linarith
  have s := f.cells.stepwise.map₂ c.stepwise Flag.pair
  have a := ((inMean_cells c.stepwise (fun y z => max (1 - Flag.pair (Y z) y) 0) k).add (d.mul x)).onParts
    (fun z => add_nonneg (le_max_right ..) (mul_nonneg p.le (d2_nonneg ..))) B.wide.pos (s.comp (1 - ·)) fun z => by
      grw [← le_max_left]; linarith [(abs_le.1 (abs_pair_sub_le (F z) (Y z) (Ξ z))).1, mul_le_mul_of_nonneg_left (n z) (d2_nonneg (F z) (Y z))]
  refine ((a.add (f.near.mul (2 * x ^ 11))).add (.const Z B.ξ (show 0 ≤ x⁻¹ / 2 by positivity))).mono ?_ fun U u => ?_
  · calc _ = δ + (x ^ 2)⁻¹ + 2 * (x ^ 50)⁻¹ + x⁻¹ / 2 := by field_simp
      _ ≤ _ := by linarith [pow_gap l 2 50, pow_one x ▸ pow_gap l 1 2]
  have F' := B.fibred u
  have e := (abs_le.1 (abs_pair_sub_le (B.on U V) (B.cylinderFlag U F) (B.cylinderFlag U Ξ))).1
  have := d2_nonneg (B.on U V) (B.cylinderFlag U F)
  grw [norm_cylinder_le c n u, mul_le_add_sq (inv_pos.2 p), d2_sq_le_dist (f.upto_on U) (F'.cellFlag_lawSupportedIn f.cells f.valuesBounded), div_inv_eq_mul] at e
  rw [meanOver_sub F'.profile (.const 1) s, meanOver_const (B.mass_pos u), ← F'.pair_cellFlag f.cells c]; linarith

variable [S.Spreading]

theorem gap_takes {V : Fin 3 → L.SubspaceFlag} {Y : Fin 3 → Z → L.SubspaceFlag} (t : ∀ i, B.Takes x (V i) (Y i)) (p : 0 ≤ N) (n : ∀ i z, ‖Y i z‖ ≤ N)
    (k : ∫ z in unitBand Z B.ξ, d2 (Y 0 z) (Y 1 z + Y 2 z) ≤ δ) : gap (V 0) (V 1) (V 2) ≤ 7 * N * δ + 108 * x⁻¹ := by
  have a i k := (t i).pair (t k)
  obtain ⟨z, l⟩ := (((InMean.of_le k ((t 0).bddFlags.d2 ((t 1).bddFlags.add (t 2).bddFlags))).mul (7 * N)).add
    ((((a 0 0).add (a 1 1)).add (a 2 2)).add ((((a 1 2).add (a 0 1)).add (a 0 2)).mul 2))).exists_le
  have b i k := abs_le.1 (le_refl |pair (Y i z) (Y k z) - pair (V i) (V k)|)
  have g := gap_le _ _ _ (n 0 z) (n 1 z) (n 2 z)
  simp only [gap, div_eq_mul_inv] at g l ⊢
  linarith [(b 0 0).1, (b 1 1).1, (b 2 2).1, (b 1 2).1, (b 0 1).2, (b 0 2).2]

theorem gap_on {η R} {V : Fin 3 → L.SubspaceFlag} (t : ∀ i, B.Tight η R (V i)) :
    OnParts B.ξ (fun U => d2 (B.on U (V 0)) (B.on U (V 1) + B.on U (V 2)) ^ 2) (gap (V 0) (V 1) (V 2) + 3024 * R ^ 2 * η) := by
  have a i k := (t i).pair (t k)
  refine ((OnParts.const Z B.ξ ((sq_nonneg _).trans (sq_le_gap (V 0) (V 1) (V 2)))).add
    ((((a 0 0).add (a 1 1)).add (a 2 2)).add ((((a 1 2).add (a 0 1)).add (a 0 2)).mul 2))).mono (by linarith) fun U _ => (sq_le_gap ..).trans ?_
  have b i k := abs_le.1 (le_refl |pair (B.on U (V i)) (B.on U (V k)) - pair (V i) (V k)|)
  unfold gap; linarith [(b 0 0).2, (b 1 1).2, (b 2 2).2, (b 1 2).2, (b 0 1).1, (b 0 2).1]

theorem contains {V : Fin 3 → L.SubspaceFlag} (t : ∀ i, B.Tight (x ^ 70)⁻¹ (x ^ 8) (V i)) {Y} (T : B.Takes x (V 1) Y) (e : B.ξ = 0) (one : 1 ≤ B.h) (p : 0 < ε)
    (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ N) (le : N ≤ x) (zero : ∀ z, (Ξ z).mean = 0) (a : ∀ z s t, Apart S (V 2 s) (Ξ z t))
    (k : ∫ z in unitBand Z B.ξ, max (1 - pair (Y z) (Ξ z)) 0 ≤ δ) (s : S.Spreads 1 (x ^ 70)⁻¹ (x ^ 8) ν W)
    (lift : ∀ τ, S.Lifts B.w (W τ) (V 0 τ) ∧ rk (V 0 τ) ≤ rk (W τ) + (x ^ 70)⁻¹)
    (small : δ + 2 * x⁻¹ + N ^ 2 / ε * (gap (V 0) (V 1) (V 2) + x⁻¹) ≤ ε / 2) : S.Contains B.h 1 ε W Ξ := by
  have l := T.large
  have x1 : 1 ≤ x := by linarith
  have n' z := (n z).trans le
  have r : x ^ 8 ≤ x ^ 14 := pow_le_pow_right₀ x1 (by decide)
  have A := (((T.contains c n' k).add ((t 2).apart r c n' zero a)).add (((gap_on t).mono (c' := gap (V 0) (V 1) (V 2) + x⁻¹)
    (by rw [add_le_add_iff_left]; field_simp; grw [← l]; norm_num) fun _ _ => le_rfl).mul (N ^ 2 / ε))).add (.const Z B.ξ (half_pos p).le)
  rw [e] at A
  have K : OnParts 0 (fun U => if B.h * volume.real U ≤ 1 / 2 then 1 - pair (W.map (jet _)) (cellFlag (S.c.kernel 1) (constIndicatorProfile B.h U) Ξ)
      else 1 - pair (B.on U (V 0)) (B.cylinderFlag U Ξ)) ε := by
    refine (A.add ((t 0).narrow e one r c n' s lift)).mono ?_ fun U u => ?_
    · have a : (x ^ 14) ^ 2 * (x ^ 70)⁻¹ = (x ^ 42)⁻¹ := by field_simp
      have b : x ^ 8 * (x ^ 2 / x ^ 14) = (x ^ 4)⁻¹ := by field_simp
      linarith [pow_gap l 4 42, pow_one x ▸ pow_gap l 1 4]
    have d := (abs_le.1 (abs_pair_sub_le (B.on U (V 0)) (B.on U (V 1) + B.on U (V 2)) (B.cylinderFlag U Ξ))).1
    have := d2_nonneg (B.on U (V 0)) (B.on U (V 1) + B.on U (V 2))
    grw [norm_cylinder_le c n (e ▸ u), mul_le_add_sq p, ← le_pair_add_left] at d
    split_ifs <;> linarith
  intro I s U d u
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i => (U i).Nonempty) fun i _ n => nonempty_of_measureReal_ne_zero (left_ne_zero_of_mul n)]
  refine le_trans (Finset.sum_le_sum fun i m => ?_) (K I _ U (d.subset (s.filter_subset fun i => (U i).Nonempty)) fun i m => ?_) <;> rw [Finset.mem_filter] at m
  · simp only [(u i m.1).2.2, ite_true, le_rfl]
  · exact ⟨(u i m.1).1, by simpa using (u i m.1).2.1, m.2⟩

theorem Takes.opposite {V Y} (T : B.Takes x V Y) (n : ∀ z, ‖Y z‖ ≤ N) (le : N ≤ x) (s : Upto (x ^ 8) W)
    (lift : ∀ τ, S.Lifts B.w (W τ) (V τ) ∧ rk (V τ) ≤ rk (W τ) + (x ^ 70)⁻¹) (c : y.In S.ConstW) (m : ‖y‖ ≤ N)
    (k : ∫ z in unitBand Z B.ξ, ‖Y z + y‖ ≤ δ) : ‖W + y‖ ^ 2 ≤ 2 * N * δ + 141 * x⁻¹ := by
  have ⟨l, b, _, F, f, _⟩ := T
  have x1 : 1 ≤ x := by linarith
  have y0 := Flag.norm_nonneg y
  have r : x ^ 8 ≤ x ^ 14 := pow_le_pow_right₀ x1 (by decide)
  obtain ⟨z, a⟩ := (((InMean.of_le k).mul (2 * N) (by linarith)).add ((T.pair T).add ((T.const c (m.trans le)).mul 2))).exists_le
  have w := (f.toTight.mono le_rfl r).norm_add (y := trunc (x ^ 14) y) (upto_mono s r) lift (c.comp (isLat_constW S) _) (trunc_lawSupportedIn_Icc (by positivity) y)
  have u : Flag.pair W y - Flag.pair W (trunc (x ^ 14) y) ≤ (x ^ 4)⁻¹ := by
    grw [le_abs_self (_ - _), Probes.abs_pair_sub s, dist_trunc_le (by positivity), m.trans le]; field_simp; rfl
  have v : ‖Y z + y‖ ^ 2 ≤ 2 * N * ‖Y z + y‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right (by grw [Flag.norm_add_le, n, m, two_mul]) (Flag.norm_nonneg _)
  have e : (x ^ 14) ^ 2 * (x ^ 70)⁻¹ = (x ^ 42)⁻¹ := by field_simp
  grw [← neg_le_abs, ← neg_le_abs] at a
  simp only [Flag.norm_add_sq, pair_self, div_eq_mul_inv] at v w a ⊢
  linarith [pow_gap l 4 42, pow_one x ▸ pow_gap l 1 4]

end Band

theorem isGlobal {θ R} (s : S.Spreads 1 θ R ν W) (r : 1 ≤ R) (p : 0 ≤ θ) (a : ν ≤ θ) (b : θ ≤ ε / R ^ 4) : S.IsGlobal ε W := by
  refine ⟨R, r, s.lawSupportedSpread, fun τ => ⟨(s.slim τ).isBundle₂, by grw [(s.slim τ).ht_le, a, b], fun φ o _ m => ?_⟩⟩
  have l : Rules.mass φ < (1 : ℕ) := by rw [Nat.cast_one]; linarith
  grw [← b]
  exact div_le_of_le_mul₀ (jetCorank_nonneg _) (add_nonneg (rk_nonneg _) p) (by simpa [(fibred S o l).jetCorank_eq_mass_div₂] using (s.slim τ).thin o l)

variable (S) in
theorem _root_.FiniteCoverTheory.Converse.Scene.thick [S.Spreading] [Linear Z'] (q : Onto Z Z') (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ᶠ j : ℕ in atTop, ∃ t₀ ∈ Icc 0 (log j ^ 2),
    ∀ H m o t h Ξ, t 0 = t₀ → (∀ i, S.Fine q j H (o i) (m i)) → S.Splits j m o t B h δ Ξ → ∃ V, S.IsGlobal ε V ∧ S.Contains h 1 ε V Ξ ∧
      ∀ y : L.SubspaceFlag, y.In S.ConstW → ‖y‖ ≤ B → ∫ z in unitBand Z 0, ‖S.T.avg (m 0) (t 0) z + y‖ ≤ δ → ‖V + y‖ ≤ ε := fun ε e => by
  obtain ⟨N, nB, nA⟩ := exists_ge_ge B (√(max B 0 + 1) * (8 * 1 + 4))
  have r := sqrt_nonneg (max B 0 + 1)
  have lim {f : ℝ → ℝ} {a} (c : Continuous f) (z : f 0 = 0) (p : 0 < a) : ∀ᶠ δ in 𝓝 0, f δ ≤ a := (c.tendsto' 0 0 z).eventually_le_const p
  obtain ⟨δ, d, d₁, d₂, d₃⟩ := ((lim (f := fun δ => δ + 2 * δ + N ^ 2 / ε * (7 * N * δ + 108 * δ + δ)) (by fun_prop) (by simp) (half_pos e)).and
    ((lim (f := fun δ => 2 * N * δ + 141 * δ) (by fun_prop) (by simp) (pow_pos e 2)).and (eventually_le_nhds e))).exists_gt
  obtain ⟨C, k⟩ := Scene.Spreading.out (S := S) q 70
  refine ⟨δ, d, ?_⟩
  filter_upwards [k, eventually_norm S q, tendsto_log_nat.eventually_ge_atTop (2 * C + 70), tendsto_natCast_atTop_atTop.eventually_ge_atTop N,
    tendsto_inv_atTop_nhds_zero_nat.eventually_le_const d] with j ⟨t₀, mem, k⟩ ⟨l, n⟩ big nx small
  have one : (1 : ℝ) ≤ j := by linarith
  have p : (0 : ℝ) < j := by linarith
  have lg : C * log j ≤ log j ^ 2 := by nlinarith [C.cast_nonneg (α := ℝ)]
  refine ⟨t₀, ⟨mem.1, mem.2.trans lg⟩, ?_⟩
  rintro H m o t h Ξ rfl f sp
  have h1 := sp.one_le
  have top : ∀ i, t i ≤ t 0
    | 0 => le_rfl
    | 1 => by linarith [sp.strong, log_nonneg h1, mem.1, sq_nonneg (log j)]
    | 2 => sp.same.le
  choose w₀ pos k using fun i => k H _ _ (f i) _ (top i)
  have θ : 0 < ((j : ℝ) ^ 70)⁻¹ := by positivity
  obtain ⟨w, ⟨thin, thick⟩, w0, dvd⟩ := exists_multiple pos
    ((eventually_wide S θ (show 0 < exp (-t 0) / j ^ C by positivity)).and (eventually_wide S θ (one_pos.trans_le h1)))
  choose V s made lift link using fun i => k i w w0 (dvd i)
  obtain ⟨W, sW, lift⟩ := lift 0 rfl
  have ν i := height_le (ξ := 0) (o := o i) (t := t i) (t₀ := t 0) p big (by linarith [sp.far i 0])
  have T i := Band.takes (B := ⟨w, _, _, 0, thin⟩) l rfl (s i) (ν i) (link i _ _ ((mul_div_cancel₀ _ (pow_pos p C).ne').trans_le (by grw [top i])))
    (bddFlags_avg (f i).marking _) (n (f i) _)
  replace ν i := (ν i).trans (mul_le_of_le_one_right θ.le (by grw [← mem.1, ← one]; simp))
  have ν' i := (ν i).trans (le_mul_of_one_le_right θ.le (show 1 ≤ h * exp 0 by simpa))
  have T' := Band.takes (B := ⟨w, _, _, 0, thick⟩) l rfl (s 1) (ν' 1)
    (link 1 0 h (by grw [← sp.strong, ← lg, exp_add, exp_nat_mul, exp_log p, exp_log (by linarith)])) (bddFlags_avg (f 1).marking _) (n (f 1) _)
  have nY i z := (norm_avg_le (S := S) (sp.marking i) zero_le_one (t i) z).trans nA
  refine ⟨W, isGlobal sW (one_le_pow₀ one) θ.le (ν 0) ?_, ?_, fun y c b k => ?_⟩
  · grw [← d₃, ← small]; field_simp; exact one_le_pow₀ one
  · refine Band.contains (V := V) (fun i => ⟨one_le_pow₀ one, (s i).lawSupportedSpread, fun τ => ⟨le_rfl, ((s i).slim τ).mono le_rfl (ν' i)⟩⟩) T' rfl h1 e sp.cells
      (fun z => (le_sqrt_of_sq_le (SlidingFunctions.Averages.sq_norm_le (sp.moment z))).trans (by linarith)) nx sp.mean (fun z a b => ?_) sp.contains sW lift ?_
    · obtain ⟨τ, U, -, g, x, y⟩ := sp.apart z
      exact apart_of_made (made 2) g y (sp.cells.isIn z b) (x b) a
    · grw [Band.gap_takes T (by linarith) nY sp.sum, small]; exact d₁
  · refine le_of_sq_le_sq ?_ e.le
    grw [(T 0).opposite (nY 0) nx sW.lawSupportedSpread lift c (b.trans nB) k, small]; exact d₂

end FiniteCoverTheory.Converse.Thick
