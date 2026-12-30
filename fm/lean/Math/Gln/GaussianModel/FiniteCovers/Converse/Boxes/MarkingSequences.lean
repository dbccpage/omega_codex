import Gln.GaussianModel.FiniteCovers.Converse.Boxes.LiouvilleInequality
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real
open Integers (placesOver PrimePlace window)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ξ ξ' o o' t t' : ℕ → ℝ} {F F' : ℕ × Z → ℝ} {b c : ℝ}

abbrev most (ξ : ℕ → ℝ) : Filter (ℕ × Z) := mostly atTop fun n => volume.restrict (unitBand Z (ξ n))

theorem most_mem : ∀ᶠ x : ℕ × Z in most ξ, Z.pos x.2 ∈ Ico (ξ x.1) (ξ x.1 + 1) := 
  mostly_of_ae (.of_forall fun n => (ae_restrict_mem (band_measurableSet Z (ξ n))).mono fun _ h => h)

def Alike (ξ ξ' : ℕ → ℝ) (F : ℕ × Z → ℝ) : Prop := ∃ a : ℕ → ℝ, Small (most ξ ⊔ most ξ') fun x => |F x - a x.1|

namespace Alike

theorem of_means (i : ∀ n, BddReal fun z => F (n, z))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ a, ∀ x ∈ ({ξ, ξ'} : Set _), ∫ z in unitBand Z (x n), |F (n, z) - a| ≤ ε) : Alike ξ ξ' F := by
  have j (n a x) : IntegrableOn (fun z => |F (n, z) - a|) (unitBand Z x) := ((i n).sub (.const a)).abs.integrable
  have k (x) (m : x ∈ ({ξ, ξ'} : Set _)) : Small (most x) fun y => |F y - ∫ z in unitBand Z (ξ y.1), F (y.1, z)| := by
    refine .toMostly (.of_forall (e := fun ε => ε + ε) fun ε p => ?_) (fun _ => abs_nonneg _) (.of_forall fun n => by dsimp only; exact j n _ _)
    filter_upwards [h ε p.1] with n ⟨a, l⟩
    have d := abs_integral_le_integral_abs.trans (l ξ (by simp))
    rw [integral_sub (i n).integrable (integrable_const a), integral_const, probReal_univ, one_smul, abs_sub_comm] at d
    refine (integral_mono (j ..) ((j n a _).add (integrable_const ε)) fun z => (abs_sub_le _ a _).trans (add_le_add le_rfl d)).trans ?_
    grw [integral_add' (j ..) (integrable_const ε), l x m, integral_const, probReal_univ, one_smul]
  exact ⟨fun n => ∫ z in unitBand Z (ξ n), F (n, z), fun ε p => eventually_sup.2 ⟨k ξ (by simp) ε p, k ξ' (by simp) ε p⟩⟩

theorem sub (h : Alike ξ ξ' F) (k : Alike ξ ξ' F') : Alike ξ ξ' (F - F') :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a - b, (h.add k).mono fun _ => by simpa only [Pi.sub_apply, sub_sub_sub_comm] using abs_sub (F _ - a _) (F' _ - b _)⟩

theorem of_share {U : ℕ → Set Z} (h : Alike ξ ξ' F) (p : 0 < c) (u : ∀ᶠ n in atTop, c ≤ (volume.restrict (unitBand Z (ξ n))).real (U n))
    (l : ∀ᶠ x in most ξ, x.2 ∈ U x.1 → F x ≤ b) : Small (most ξ') fun x => F x - b := by
  obtain ⟨a, h⟩ := h
  refine .of_forall (e := fun ε => ε + ε) fun ε q => ?_
  have ⟨v, w⟩ := eventually_sup.1 (h ε q.1)
  filter_upwards [tendsto_mostly.eventually (exists_of_mostly (v.and l) p u), w] with x ⟨z, m, d, e⟩ f
  linarith [(abs_le.1 d).1, (abs_le.1 f).2, e m]

theorem small (h : Alike ξ ξ' F) (k : Small (most ξ) F) : Small (most ξ') F := .of_forall (e := fun ε => ε + ε) fun ε p =>
  (h.of_share (U := fun _ => univ) one_pos (.of_forall fun _ => probReal_univ.ge) ((k ε p.1).mono fun _ l _ => l) ε p.1).mono fun _ => sub_le_iff_le_add.1

end Alike

structure Modest (B r : ℝ) (y : L.SubspaceFlag) : Prop where
  moment : y.MomentLE (B ^ 4)
  norm : ‖y‖ ≤ B
  height : y.height ≤ .ofReal (B * exp r)

namespace Modest
omit [Sheaves L] [Places L]
variable {B B' r r' : ℝ} {y z : L.SubspaceFlag} (h : Modest B r y)
include h

theorem nonneg : 0 ≤ B := (Flag.norm_nonneg _).trans h.norm

theorem mono (l : r ≤ r') : Modest B r' y := { h with height := by have := h.nonneg; grw [h.height, l] }

theorem add (k : Modest B' r z) : Modest (B + B') r (y + z) := by
  have a := h.nonneg; have b := k.nonneg
  exact ⟨momentLE_add a b h.moment k.moment, by grw [Flag.norm_add_le, h.norm, k.norm],
    by grw [height_add_le, h.height, k.height, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]⟩

theorem smul (p : 0 ≤ c) : Modest (c * B) r (c • y) := ⟨mul_pow c B 4 ▸ momentLE_smul h.moment p, by grw [Flag.norm_smul _ p, h.norm],
  by grw [height_smul, h.height, mul_assoc, ENNReal.ofReal_mul p]⟩

theorem aut (τ : Aut L) : Modest B r (τ • y) := ⟨by rw [MomentLE, law_aut]; exact h.moment, by simpa using h.norm, by simpa using h.height⟩

end Modest

omit [Sheaves L] [Places L] in
theorem eventually_hasSmallHeightModerateMoment (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ y : L.SubspaceFlag, Modest B (1 - (√n - span n)) y → HasSmallHeightModerateMoment n y := by
  filter_upwards [tendsto_root.eventually_ge_atTop (2 * B), ((tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B]
    with n a b y k
  refine ⟨k.height.trans (ENNReal.ofReal_le_ofReal ?_), k.moment.mono (pow_le_pow_left₀ k.nonneg b 4)⟩
  grw [show B ≤ exp (B - 1) by linarith [add_one_le_exp (B - 1)], ← exp_add]
  exact exp_le_exp.2 (by linarith)

theorem small_d2 (D : PrimeDivisors L Nat.Primes) {I : Type*} {l : Filter I} {ω : I → PrimePlace L} {y z : I → L.SubspaceFlag} {B B'} {r r' : I → ℝ}
    (a : ∀ i, Modest B (r i) (y i)) (b : ∀ i, Modest B' (r' i) (z i)) (h : Small l fun i => dist (rd D (ω i) (y i)) (rd D (ω i) (z i))) :
    Small l fun i => d2 (rd D (ω i) (y i)) (rd D (ω i) (z i)) := by
  refine .of_sq (.of_forall (e := fun ε => ε + ε ^ 2 * (B + B') ^ 4) fun ε p => (h.const_mul ε⁻¹ (inv_nonneg.2 p.1.le) ε p.1).mono fun i l => ?_)
  have u := (a i).nonneg; have v := (b i).nonneg
  refine (l2Dist_sq_le_of_l4Dist_le (add_nonneg u v) (inv_pos.2 p.1) ?_).trans (add_le_add l (by simp))
  grw [momentDist_triangle (y := 0) (h := by norm_num), momentDist_comm 0, dk_rd_le_of_momentLE D u (a i).moment, dk_rd_le_of_momentLE D v (b i).moment, ENNReal.ofReal_add u v]

theorem small_lower (S : Scene L Z) {G : ℕ → Z → PrimePlace L → ℝ} (b : ∀ n, BddReal fun x : Z × _ => G n x.1 x.2) (pos : ∀ n z ω, 0 ≤ G n z ω)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : Nat.Primes, log p ∈ Ico (span n) (span n + 1) →
      ∫ z in unitBand Z (-log p), ∫ v, G n (z * S.T.θ (p, v)) (p, v) ∂placesOver S.D p ≤ ε) : Small (places S.D (most 0) Prod.fst) fun x => G x.1.1 x.1.2 x.2 := by
  have i (n) := (b n).integrable (μ := (volume.restrict (unitBand Z 0)).prod (window S.D 1 (span n)))
  refine .toMostly (.toMostly (.of_forall (e := (4 * ·)) fun ε p => (h ε p.1).mono fun n h => ?_) (fun x => integral_nonneg fun ω => pos x.1 x.2 ω)
    (.of_forall fun n => (i n).integral_prod_left)) (fun _ => pos ..) (.of_forall fun x => ((b x.1).comp (g := Prod.mk x.2) (by fun_prop)).integrable)
  have w : (window S.D 1 (span n)).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal zero_le_four (by simpa using window_one_le ..)
  refine (integral_integral_swap (f := G n) (i n)).trans_le (le_trans ?_ ((integral_const ε).trans_le (mul_le_mul_of_nonneg_right w p.1.le)))
  rw [Marks.integral_window (i n).integral_prod_right, Marks.integral_window (integrable_const ε)]
  refine Finset.sum_le_sum fun P mem => mul_le_mul_of_nonneg_left ?_ (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  have e (v) := Box.mean_translate (G n · (P, v)) (S.T.θ (P, v)) (-log P)
  simp only [S.T.pos_θ, neg_add_cancel] at e
  simp only [← e, integral_const, probReal_univ, one_smul]
  exact (integral_integral_swap (f := fun z v => G n (z * S.T.θ (P, v)) (P, v))
    ((b n).comp (g := fun x : Z × L.Place => (x.1 * S.T.θ (P, x.2), P, x.2)) (by fun_prop)).integrable).ge.trans (h P (Integers.mem_primesIn.1 mem))

structure Family (S : Scene L Z) (q : Onto Z Z') (H : ℕ → Subgroup GalQ) (o : ℕ → ℝ) (m : ℕ → Z → L.SubspaceFlag) : Prop where
  fine : ∀ᶠ n in atTop, S.Fine q (n ^ 3) (H n) (o n) (m n)
  marking : ∃ B, ∀ n, IsMarking B 1 fun ζ => m n (ζ * Z.real (o n))

abbrev avg (S : Scene L Z) (m : ℕ → Z → L.SubspaceFlag) (t : ℕ → ℝ) (x : ℕ × Z) : L.SubspaceFlag := S.T.avg (m x.1) (t x.1) x.2

theorem isMarking_smul {B r} {m : Z → L.SubspaceFlag} (h : IsMarking B r m) (p : c ∈ Icc 0 1) : IsMarking B r (c • m ·) where
  measurable := SqMeasurable.smul h.measurable measurable_const
  neutral ζ := (h.neutral ζ).smul (isLat_class _) c
  mean_eq ζ := by rw [mean_smul _ p.1, h.mean_eq, mul_zero]
  moment ζ := le_trans (momentLE_smul (h.moment ζ) p.1) (by
    grw [ENNReal.ofReal_mul (by positivity), pow_le_one₀ p.1 p.2, ENNReal.ofReal_one, one_mul])
  support n := h.support fun e => n (by simp [e])

theorem _root_.FiniteCoverTheory.Converse.Scene.isLat (S : Scene L Z) : IsLat S.ConstW := 
  ⟨⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩, fun a b => ⟨Class.inf _ a.1 b.1, Class.inf _ a.2 b.2⟩,
    fun a b => ⟨Class.sup _ a.1 b.1, Class.sup _ a.2 b.2⟩⟩

namespace Family
variable {S : Scene L Z} {q : Onto Z Z'} {H : ℕ → Subgroup GalQ} {m m' : ℕ → Z → L.SubspaceFlag} (h : Family S q H o m)
include h

theorem marked (n) : Marked (m n) := by simpa using (h.marking.choose_spec n).marked.translate (Z.real (o n))⁻¹

theorem bddFlags (n t) : BddFlags (S.T.avg (m n) t) := S.T.bddFlags_avg (h.marked n) measurable_const measurable_id

theorem smul (p : c ∈ Icc 0 1) : Family S q H o fun n ζ => c • m n ζ where
  marking := h.marking.imp fun _ k n => isMarking_smul (k n) p
  fine := h.fine.mono fun _ f => ⟨isMarking_smul f.marking p, f.tame, fun ζ => (f.const ζ).smul S.isLat c, f.steady.imp fun _ ⟨a, b, d⟩ =>
    ⟨a, b, fun ζ u x y => by grw [d2_smul _ _ p.1, ← d ζ u x y]; exact mul_le_of_le_one_left (d2_nonneg ..) p.2⟩⟩

theorem mean_eq (n t z) : (S.T.avg (m n) t z).mean = 0 := by
  have e (ζ : Z) : (m n ζ).mean = 0 := by simpa using (h.marking.choose_spec n).mean_eq (ζ * (Z.real (o n))⁻¹)
  simp [S.T.mean_avg (h.marked n), e]

theorem bounded : ∃ B, ∀ n t z, Modest B (Z.pos z - t) (S.T.avg (m n) t z) := by
  obtain ⟨B, k⟩ := h.marking
  obtain ⟨A, one, a, b, c⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| ((tendsto_pow_atTop four_ne_zero).eventually_ge_atTop ((8 * 1 + 4) ^ 4 * B)).and <|
    (eventually_ge_atTop (√(max B 0 + 1) * (8 * 1 + 4))).and (eventually_ge_atTop ((√(max B 0 + 1) * (8 * 1 + 4)) ^ 2 / 4))).exists
  refine ⟨A, fun n t z => ?_⟩
  have e : S.T.avg (m n) t z = S.T.avg (fun ζ => m n (ζ * Z.real (o n))) (t + o n) (Z.real (o n) * z) := by simp [S.T.avg_translate]
  have l := S.T.total_le (f := fun ζ => ‖m n (ζ * Z.real (o n))‖) (fun ζ => abs_le_sqrt (Averages.sq_norm_le ((k n).moment ζ))) zero_le_one
    (fun _ e => (k n).support (by simpa using e)) (Z.real (o n) * z)
  rw [e]
  refine ⟨(S.T.momentLE_avg (k n) ..).mono a, (S.T.norm_avg_le (k n).marked ..).trans (l.trans b),
    (S.T.height_avg_le (k n).marked ..).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have := S.T.total_nonneg (f := fun ζ => ‖m n (ζ * Z.real (o n))‖) (fun _ => Flag.norm_nonneg _) (Z.real (o n) * z)
  grw [l, mul_div_assoc, c, mul_comm, Z.pos_mul, Z.pos_real, add_comm t, add_sub_add_left_eq_sub]

variable [Linear Z'] [S.Laws]

theorem alike (k : Family S q H o' m') {y : ℕ → L.SubspaceFlag} (c : ∀ᶠ n in atTop, (y n).In S.ConstW ∧ ‖y n‖ ≤ n ^ 3)
    (far : ∀ x ∈ ({ξ, ξ'} : Set _), ∀ᶠ n : ℕ in atTop, √n / 2 + max (t n) (t' n) ≤ x n + min (o n + t n) (o' n + t' n)) :
    Alike ξ ξ' (fun x => pair (avg S m t x + avg S m' t' x) (y x.1)) ∧ Alike ξ ξ' fun x => pair (avg S m t x) (avg S m' t' x) := by
  have u := h.bddFlags
  have v := k.bddFlags
  constructor <;> refine .of_means (fun n => by dsimp only [avg]; fun_prop) fun ε p => ?_
  all_goals
    filter_upwards [tendsto_cube.eventually (Scene.Laws.alike (S := S) q ε p), h.fine, k.fine, c, eventually_far,
      (eventually_all_finite (toFinite _)).2 far] with n law f g c l far
    obtain ⟨a, b, d⟩ := law (H n) ![m n, m' n] ![o n, o' n] ![t n, t' n] (y n) (Fin.forall_fin_two.2 ⟨f, g⟩) c.1 (mod_cast c.2)
    replace d (x : ℕ → ℝ) (e : x ∈ ({ξ, ξ'} : Set _)) := d (x n) (by
      have := far x e
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize log (n ^ 3 : ℕ) ^ 2 = r at l; clear * - this l; grind)
  exacts [⟨a, fun x e => (d x e).1⟩, ⟨b, fun x e => (d x e).2⟩]

theorem alike_pair (k : Family S q H o' m') (far : ∀ x ∈ ({ξ, ξ'} : Set _), ∀ n : ℕ, √n + max (t n) (t' n) ≤ x n + min (o n + t n) (o' n + t' n)) :
    Alike ξ ξ' fun x => pair (avg S m t x) (avg S m' t' x) :=
  (h.alike k (y := 0) (.of_forall fun _ => ⟨S.isLat.zero, by simp⟩) fun x m => .of_forall fun n => by linarith [far x m n, sqrt_nonneg n]).2

theorem agree (far : ∀ n : ℕ, span n + 2 * √n ≤ o n) : Small (places S.D (most 0) Prod.fst) fun x =>
    d2 (rd S.D x.2 (avg S m (fun n => -√n - span n) x.1)) (rd S.D x.2 (avg S m (fun n => -√n - span n) (x.1.1, x.1.2 * (S.T.θ x.2)⁻¹))) := by
  obtain ⟨B, b⟩ := h.bounded
  have y (n) := h.bddFlags n (-√n - span n)
  refine small_d2 S.D (fun _ => b ..) (fun _ => b ..) ((small_lower S (G := fun n z ω => flagDist ω.2 (S.D.thick 1 0 ω) (S.T.avg (m n) (-√n - span n) z)
    (S.T.avg (m n) (-√n - span n) (z * (S.T.θ ω)⁻¹))) (fun n => by have := y n; fun_prop) (fun _ _ _ => flagDist_nonneg ..) fun ε p => ?_).of_le
      (mostly_of_ae (.of_forall fun _ => (ae_flagDist S.D _).mono fun _ e => (e ..).ge)))
  obtain ⟨C, law⟩ := Scene.Laws.agree (S := S) q ε p
  filter_upwards [tendsto_cube.eventually law, h.fine, eventually_far, tendsto_root.eventually_ge_atTop 1, eventually_gt_atTop 0,
    (tendsto_margin (3 * C) one_pos).toSmall _ (exp_pos (-1)), (tendsto_pow_const_div_const_pow_of_one_lt 3 (r := 4) (by norm_num)).eventually (gt_mem_nhds one_pos)]
    with n law f l one pos thin big P ⟨a, b⟩
  refine le_trans ?_ (law _ _ _ f (-√n - span n) (-log P) (by linarith [far n, sqrt_nonneg n]) P ?_)
  · replace y := y n
    generalize S.T.avg (m n) (-√n - span n) = Y at y
    clear * - y thin pos b
    simp only [mul_inv_cancel_right]
    refine setIntegral_mono_on (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) (band_measurableSet ..) fun z m =>
      integral_mono_ae (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) ((ae_liesOver S.D P).mono fun v o =>
        (flagDist_comm ..).trans_le (monotone_flagDist _ _ _ ?_))
    have := o.pos
    have := Integers.log_prime_pos P
    have : 1 ≤ (((n ^ 3 : ℕ) : ℝ) ^ C)⁻¹ * exp (Z.pos z - (-√n - span n)) := by
      rw [le_inv_mul_iff₀ (by positivity), mul_one, Nat.cast_pow, ← pow_mul]
      rw [← le_div_iff₀ (exp_pos _), ← exp_sub] at thin
      exact thin.trans (exp_le_exp.2 (by linarith [m.1]))
    simp only [PrimeDivisors.thick, exp_zero, mul_one]
    grw [mul_right_comm _ (log P) (exp _), ← this]
  · rw [div_lt_one (by positivity)] at big
    rw [span, ← log_pow, log_le_log_iff (by positivity) (mod_cast P.2.pos)] at a
    exact_mod_cast big.trans_le a

end Family
end FiniteCoverTheory.Converse.Boxes
