import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticHondaDiscDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.BoundedSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {f g : ℂ_[p]⟦X⟧} {x : ℂ_[p]} {B C : ℝ}

theorem Cv.near_one {r : ℝ} (h : r < 1) : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ r < s ∧ s < 1 := by
  filter_upwards [Ioo_mem_nhdsLT h, Ioo_mem_nhdsLT one_pos] with s a b using ⟨b.1, a⟩

theorem Cv.summable (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∃ M, ∀ n, ‖coeff n g‖ * r ^ n ≤ (n + 1) * M) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    Summable fun n => ‖coeff n g‖ * r ^ n := by
  obtain ⟨s, ⟨M, h⟩, s0, rs, -⟩ := (h.and (near_one r1)).exists
  refine ((MultiplicativeGroup.summable_bound (div_nonneg r0 s0.le) ((div_lt_one s0).2 rs) 1).mul_right M).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [mul_right_comm]; grw [← h n, mul_assoc, ← mul_pow, mul_div_cancel₀ _ s0.ne']

theorem Cv.conv (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∃ M, ∀ n, ‖coeff n g‖ * r ^ n ≤ (n + 1) * M) : Conv g :=
  fun _ a b => (summable h a b).tendsto_atTop_zero

theorem Cv.bound (h : Conv g) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : ∃ M, 0 ≤ M ∧ ∀ n, ‖coeff n g‖ * r ^ n ≤ M :=
  ((h r r0 r1).bddAbove_range.exists_ge 0).imp fun _ k => ⟨k.1, fun n => k.2 _ ⟨n, rfl⟩⟩

theorem Cv.summable_real (h : Conv g) {r : ℝ} : 0 ≤ r → r < 1 → Summable fun n => ‖coeff n g‖ * r ^ n :=
  summable ((near_one one_pos).mono fun _ k => (bound h k.1.le k.2.2).imp fun _ m n =>
    (m.2 n).trans (le_mul_of_one_le_left m.1 (by simp)))

theorem Cv.summable_norm (h : Conv g) (hx : ‖x‖ < 1) : Summable fun n => ‖coeff n g * x ^ n‖ := by
  simpa only [norm_mul, norm_pow] using summable_real h (norm_nonneg x) hx

theorem Cv.ev_le {r : ℝ} (h : ∀ n, ‖coeff n g‖ * r ^ n ≤ C) (hx : ‖x‖ ≤ r) : ‖ev g x‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun n => by grw [norm_mul, norm_pow, hx, h]

theorem Cv.ev_le_self {r : ℝ} (h : SeriesBoundedBy f 1) (f0 : ‖constantCoeff f‖ ≤ r) (r1 : r < 1) (hx : ‖x‖ ≤ r) : ‖ev f x‖ ≤ r :=
  have r0 := (norm_nonneg _).trans hx
  ev_le (fun | 0 => by simpa | n + 1 => by grw [h _, one_mul]; exact pow_le_of_le_one r0 r1.le n.succ_ne_zero) hx

theorem Cv.ev_lt (h : SeriesBoundedBy f 1) (f0 : ‖constantCoeff f‖ < 1) (hx : ‖x‖ < 1) : ‖ev f x‖ < 1 :=
  (ev_le_self h (le_max_left _ _) (max_lt f0 hx) (le_max_right _ _)).trans_lt (max_lt f0 hx)

theorem Cv.ev_zero (g : ℂ_[p]⟦X⟧) : ev g 0 = constantCoeff g := (tsum_eq_single 0 (by simp +contextual)).trans (by simp)
theorem Cv.ev_C (c x : ℂ_[p]) : ev (.C c) x = c := by simp [ev, coeff_C]
theorem Cv.ev_X (x : ℂ_[p]) : ev X x = x := by simp [ev, coeff_X]

theorem Cv.le_of (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ n, ‖coeff n g‖ * r ^ n ≤ C) : SeriesBoundedBy g C := fun n => by
  simpa using ArtinSoluble.C.Rec.Ser.le_of_lt_rho (C := ‖coeff n g‖) (d := n) (ε := C) one_pos fun r a b => by simpa using h r a b n

theorem Cv.exists_top (h : Conv g) (ne : g ≠ 0) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ d, (∀ n, ‖coeff n g‖ * r ^ n ≤ ‖coeff d g‖ * r ^ d) ∧ ∀ n > d, ‖coeff n g‖ * r ^ n < ‖coeff d g‖ * r ^ d := by
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero_iff_ne_zero.2 ne
  have := (h r r0.le r1).eventually_lt_const (u := ‖coeff j g‖ * r ^ j) (by positivity)
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at this
  obtain ⟨d, a, b⟩ := Set.exists_max_image _ (fun n => toLex (‖coeff n g‖ * r ^ n, n)) this ⟨j, lt_irrefl _⟩
  simp only [Prod.Lex.toLex_le_toLex, Set.mem_setOf] at a b
  exact ⟨d, fun n => by have := b n; grind, fun n _ => by have := b n; grind⟩

theorem SeriesBoundedBy.conv (h : SeriesBoundedBy g C) : Conv g := fun r a b => squeeze_zero (fun _ => by positivity)
  (fun n => mul_le_mul_of_nonneg_right (h n) (pow_nonneg a n)) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul C)

theorem SeriesBoundedBy.add (h : SeriesBoundedBy f C) (h' : SeriesBoundedBy g C) : SeriesBoundedBy (f + g) C := fun n => EllipticFunctions.Ser.add_le (h n) (h' n)

theorem SeriesBoundedBy.mul (h : SeriesBoundedBy f B) (h' : SeriesBoundedBy g C) : SeriesBoundedBy (f * g) (B * C) := EllipticFunctions.Ser.CoeffsBoundedBy₂.mul h h'

theorem SeriesBoundedBy.smul (h : SeriesBoundedBy g C) (c : ℂ_[p]) : SeriesBoundedBy (c • g) (‖c‖ * C) := fun n => by grw [coeff_smul, smul_eq_mul, norm_mul, h n]

theorem SeriesBoundedBy.inv (h : SeriesBoundedBy g 1) (h0 : ‖constantCoeff g‖ = 1) : SeriesBoundedBy g⁻¹ 1 := by
  obtain ⟨f, hf, e⟩ := EllipticFunctions.Ser.exists_mul (f := g) h h0
  rwa [(PowerSeries.inv_eq_iff_mul_eq_one (norm_ne_zero_iff.1 (h0 ▸ one_ne_zero))).2 ((mul_comm _ _).trans e)]

theorem Conv.add (h : Conv f) (h' : Conv g) : Conv (f + g) := fun r a b =>
  squeeze_zero (fun _ => by positivity) (fun n => by grw [map_add, norm_add_le, add_mul])
    (((h r a b).add (h' r a b)).mono_right (by rw [add_zero]))

theorem Conv.mul (h : Conv f) (h' : Conv g) : Conv (f * g) := Cv.conv <| (Cv.near_one one_pos).mono fun r ⟨r0, _, r1⟩ => by
  obtain ⟨M, M0, a⟩ := Cv.bound h r0.le r1; obtain ⟨N, N0, b⟩ := Cv.bound h' r0.le r1
  refine ⟨M * N, fun n => ?_⟩
  grw [PowerSeries.coeff_mul, norm_sum_le, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (M * N) fun k hk => ?_).trans (by simp)
  grw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hk, norm_mul, pow_add, mul_mul_mul_comm, a, b]

theorem Conv.smul (h : Conv g) (c : ℂ_[p]) : Conv (c • g) := fun r a b => by
  simpa [mul_assoc] using (h r a b).const_mul ‖c‖

theorem conv_derivative : Conv (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g) ↔ Conv g := by
  constructor <;> refine fun h => Cv.conv ((Cv.near_one one_pos).mono fun r ⟨r0, _, r1⟩ => ?_) <;>
    obtain ⟨M, M0, a⟩ := Cv.bound h r0.le r1
  · refine ⟨max ‖coeff 0 g‖ M, fun | 0 => by simp | n + 1 => ?_⟩
    have := mul_le_mul (MultiplicativeGroup.norm_inv_le (p := p) n) (a n) (by positivity) (by positivity)
    rw [coeff_derivative, norm_mul, mul_comm ‖coeff _ g‖, mul_assoc, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 n.cast_add_one_ne_zero)] at this
    grw [pow_le_pow_of_le_one r0.le r1.le (n.le_add_right 1), this]; gcongr <;> simp
  · refine ⟨M / r, fun n => le_trans ?_ (le_mul_of_one_le_left (by positivity) (by simp))⟩
    grw [coeff_derivative, norm_mul, ← Nat.cast_succ, IsUltrametricDist.norm_natCast_le_one, mul_one, le_div_iff₀ r0, mul_assoc, ← pow_succ, a]

theorem Conv.hasSum (h : Conv g) (hx : ‖x‖ < 1) : HasSum (fun n => coeff n g * x ^ n) (ev g x) :=
  (Cv.summable_norm h hx).of_norm.hasSum

theorem Cv.val (h : SeriesBoundedBy g C) (hx : ‖x‖ < 1) : EllipticFunctions.Ser.Val x g (ev g x) := ⟨hx, ⟨C, h⟩, h.conv.hasSum hx⟩

theorem ev_add (h : Conv f) (h' : Conv g) (hx : ‖x‖ < 1) : ev (f + g) x = ev f x + ev g x := by
  rw [← ((h.hasSum hx).add (h'.hasSum hx)).tsum_eq]; simp only [ev, map_add, add_mul]

theorem ev_mul (h : Conv f) (h' : Conv g) (hx : ‖x‖ < 1) : ev (f * g) x = ev f x * ev g x := by
  rw [ev, ev, ev, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (Cv.summable_norm h hx) (Cv.summable_norm h' hx)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hk]; ring

theorem ev_smul (c : ℂ_[p]) (g : ℂ_[p]⟦X⟧) (x : ℂ_[p]) : ev (c • g) x = c * ev g x := by
  simp [ev, mul_assoc, tsum_mul_left]

theorem Conv.hasDerivAt (h : Conv g) (hx : ‖x‖ < 1) : HasDerivAt (ev g) (ev (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g) x) x := by
  obtain ⟨r, r0, xr, r1⟩ := (Cv.near_one hx).exists
  have nb : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ r := (continuous_norm.tendsto x).eventually_le_const xr
  have c := (continuousOn_tsum (f := fun n y => coeff (n + 1) g * ∑ i ∈ Finset.range (n + 1), y ^ i * x ^ (n + 1 - 1 - i))
    (fun _ => by fun_prop) (((summable_nat_add_iff 1).2 (Cv.summable_real h r0.le r1)).div_const r) (s := {y | ‖y‖ ≤ r})
    fun n y (hy : ‖y‖ ≤ r) => by
      rw [norm_mul, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ r0.ne']
      refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_) (norm_nonneg _)
      grw [norm_mul, norm_pow, norm_pow, hy, xr.le]; exact (pow_mul_pow_sub r (Finset.mem_range_succ_iff.1 hi)).le).continuousAt nb
  simp only [ContinuousAt, geom_sum₂_self] at c
  refine hasDerivAt_iff_tendsto_slope.2 (((c.mono_left nhdsWithin_le_nhds).mono_right (by simp [ev, coeff_derivative, mul_assoc])).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds nb, self_mem_nhdsWithin] with y (hy : ‖y‖ ≤ r) ne
  rw [slope_def_field, eq_div_iff (sub_ne_zero.2 ne), ← tsum_mul_right]
  simp only [mul_assoc, geom_sum₂_mul]
  simpa [mul_sub] using ((hasSum_nat_add_iff' 1).2 ((h.hasSum (hy.trans_lt r1)).sub (h.hasSum hx))).tsum_eq

theorem Cv.cauchy (h : Conv g) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (k : ∀ x, ‖x‖ ≤ r → ‖ev g x‖ ≤ C) (n : ℕ) : ‖coeff n g‖ * r ^ n ≤ C := by
  have D : Disc p Unit {t : Unit → AddChar (PInvertedNaturals p) ℂ_[p] // ∀ i, ‖t i 1‖ < 1} :=
    ⟨Subtype.val, Subtype.val_injective, Subtype.prop, fun t h => ⟨⟨t, h⟩, rfl⟩⟩
  let e (n : ℕ) (_ : Unit) : PInvertedNaturals p := n • 1
  have d : ∀ n, deg (e n) = n := by simp [deg, e, ArtinSoluble.C.Rec.Ser.coe_nat]
  have i : e.Injective := fun a b h => by simpa [d] using congrArg deg h
  have s : D.IsSeries (e.extend (coeff · g) 0) fun x => ev g (D.T x () 1) := by
    refine ⟨fun r r0 r1 => ((i.summable_iff fun a h => ?_).1 ((summable_real h r0.le r1).congr fun n => ?_)).tendsto_cofinite_zero,
      fun x => (i.hasSum_iff fun a h => ?_).1 ((h.hasSum (D.lt x ())).congr_fun fun n => ?_)⟩
    · simp [Function.extend_apply' _ _ _ h]
    · simp [i.extend_apply, d]
    · simp [Function.extend_apply' _ _ _ h]
    · rw [Function.comp, i.extend_apply, Disc.mon, Fintype.prod_unique, AddChar.map_nsmul_eq_pow]
  simpa [i.extend_apply, d] using (ArtinSoluble.C.Rec.Ser.series_le_iff s r0 r1).1 (fun x hx => k _ ((ArtinSoluble.C.Rec.Ser.norm_T_le x ()).trans hx)) (e n)

theorem Conv.le_iff (h : Conv g) : SeriesBoundedBy g C ↔ ∀ x, ‖x‖ < 1 → ‖ev g x‖ ≤ C :=
  ⟨fun k _ hx => Cv.ev_le (fun n => by simpa using k n) hx.le, fun k => Cv.le_of fun _ a b => Cv.cauchy h a b fun x hx => k x (hx.trans_lt b)⟩

theorem Cv.ext (h : Conv f) (h' : Conv g) (e : ∀ x, ‖x‖ < 1 → ev f x = ev g x) : f = g := PowerSeries.ext fun n => by
  simpa [add_neg_eq_zero] using ((h.add (h'.smul (-1))).le_iff (C := 0)).2
    (fun x hx => by rw [ev_add h (h'.smul _) hx, ev_smul, e x hx]; simp) n

theorem Cv.exists_lim {u : ℕ → ℂ_[p]⟦X⟧} {F : ℂ_[p] → ℂ_[p]} (hu : ∀ n, SeriesBoundedBy (u n) 1)
    (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ n x, ‖x‖ ≤ r → ‖ev (u n) x - F x‖ ≤ r ^ n) : ∃ g, SeriesBoundedBy g 1 ∧ ∀ x, ‖x‖ < 1 → ev g x = F x := by
  have : ∀ k, ∃ c, Tendsto (fun n => coeff k (u n)) atTop (𝓝 c) := fun k => by
    obtain ⟨r, h, r0, -, r1⟩ := (h.and (near_one one_pos)).exists
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (r ^ k)⁻¹ r1 fun n => ?_)
    rw [le_inv_mul_iff₀' (by positivity), dist_eq_norm, ← map_sub]
    refine cauchy (SeriesBoundedBy.conv ((EllipticFunctions.Ser.IntegralSeries₂ _).sub_mem (hu n) (hu _))) r0 r1 (fun x hx => ?_) k
    rw [ev, ((val (hu n) (hx.trans_lt r1)).sub (val (hu (n + 1)) (hx.trans_lt r1))).sum.tsum_eq, ← sub_sub_sub_cancel_right _ _ (F x)]
    exact EllipticFunctions.Ser.sub_le (h n x hx) ((h _ x hx).trans (pow_le_pow_of_le_one r0.le r1.le n.le_succ))
  choose c hc using this
  refine ⟨.mk c, fun k => by simpa using le_of_tendsto' (hc k).norm (hu · k), fun x hx => ?_⟩
  obtain ⟨r, h, r0, xr, r1⟩ := (h.and (near_one hx)).exists
  refine tendsto_nhds_unique ?_ (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (h · x xr.le) (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1)))
  exact tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one (norm_nonneg x) hx)
    (fun k => by rw [coeff_mk]; exact (hc k).mul_const _) (.of_forall fun n k => by grw [norm_mul, hu n k, one_mul, norm_pow])

theorem Conv.exists_comp (h : Conv g) (hf : SeriesBoundedBy f 1) (h0 : ‖constantCoeff f‖ < 1) :
    ∃ G, Conv G ∧ (constantCoeff f = 0 → G = g.subst f) ∧ ∀ x, ‖x‖ < 1 → ev G x = ev g (ev f x) := by
  have b : ∀ r : ℝ, 0 < r ∧ ‖constantCoeff f‖ < r ∧ r < 1 → ∀ k n, ‖coeff n g * coeff k (f ^ n)‖ ≤ ‖coeff n g‖ * r ^ n / r ^ k := by
    intro r ⟨r0, fr, r1⟩ k n
    rw [le_div_iff₀ (by positivity), norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (Cv.cauchy (SeriesBoundedBy.conv ((EllipticFunctions.Ser.IntegralSeries₂ _).pow_mem hf n)) r0 r1 (fun x hx => ?_) k) (norm_nonneg _)
    rw [ev, ((Cv.val hf (hx.trans_lt r1)).pow n).sum.tsum_eq, norm_pow]; grw [Cv.ev_le_self hf fr.le r1 hx]
  refine ⟨.mk fun k => ∑' n, coeff n g * coeff k (f ^ n), Cv.conv ((Cv.near_one h0).mono fun r hr => ?_), fun z => ?_, fun x hx => ?_⟩
  · have r0 := hr.1
    refine (Cv.bound h r0.le hr.2.2).imp fun M m k => le_trans ?_ (le_mul_of_one_le_left m.1 (by simp))
    rw [coeff_mk, ← le_div_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n => by grw [b r hr, m.2]
  · ext k
    rw [coeff_mk, coeff_subst' (.of_constantCoeff_zero' z)]
    exact tsum_eq_finsum (coeff_subst_finite' (.of_constantCoeff_zero' z) g k)
  obtain ⟨r, hr, r0, xr, r1⟩ := ((Cv.near_one h0).and (Cv.near_one hx)).exists
  have s := (Cv.summable_real h r0.le r1).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) ((div_lt_one r0).2 xr))
    (fun _ => by dsimp; positivity) fun _ => by dsimp; positivity
  have s : Summable (Function.uncurry fun n k => coeff n g * coeff k (f ^ n) * x ^ k) := s.of_norm_bounded fun k => by
    rw [Function.uncurry, norm_mul]; grw [b r hr]; rw [norm_pow, div_pow]; exact le_of_eq (by ring)
  rw [ev]; simp only [coeff_mk, ← tsum_mul_right]
  rw [s.tsum_comm]; simp only [mul_assoc, tsum_mul_left, ((Cv.val hf hx).pow _).sum.tsum_eq]; rfl

theorem SeriesBoundedBy.exists_div (h : SeriesBoundedBy g C) (Z : Finset ℂ_[p]) (hZ : ∀ z ∈ Z, ‖z‖ < 1 ∧ ev g z = 0) :
    ∃ f, SeriesBoundedBy f C ∧ g = (∏ z ∈ Z, (X - .C z)) * f := by
  induction Z using Finset.cons_induction generalizing g with
  | empty => exact ⟨g, h, by simp⟩
  | cons x Z m ih =>
    obtain ⟨⟨hx, z⟩, hZ⟩ := (Finset.forall_mem_cons ..).1 hZ
    let T (k : ℕ) : ℂ_[p]⟦X⟧ := .mk fun n => coeff (n + k) g
    have l : ∀ k, SeriesBoundedBy (T k) C := fun k n => by simpa [T] using h _
    have e : ∀ k, coeff k g = ev (T k) x - x * ev (T (k + 1)) x := fun k => by
      rw [ev, ((l k).conv.hasSum hx).summable.tsum_eq_zero_add, ev, ← tsum_mul_left]
      simp [T, pow_succ', mul_left_comm, add_assoc, add_comm 1]
    obtain ⟨f, hf, e⟩ : ∃ f, SeriesBoundedBy f C ∧ g = (X - .C x) * f := ⟨.mk fun k => ev (T (k + 1)) x,
      fun k => by simpa using (l _).conv.le_iff.1 (l _) x hx, by
        ext k; rw [e]; cases k <;> simp [sub_mul]; simpa [ev, T] using z⟩
    obtain ⟨F, hF, e'⟩ := ih hf fun y hy => have ⟨a, b⟩ := hZ y hy; ⟨a, by
      rw [e, ev, (((EllipticFunctions.Ser.val_X a).sub (EllipticFunctions.Ser.val_C a x)).mul (Cv.val hf a)).sum.tsum_eq] at b
      exact (mul_eq_zero.1 b).resolve_left (sub_ne_zero.2 (ne_of_mem_of_not_mem hy m))⟩
    exact ⟨F, hF, by rw [Finset.prod_cons, mul_assoc, ← e', ← e]⟩

theorem le_of_mul_eq_one (h : Conv f) (h' : Conv g) (e : f * g = 1) : SeriesBoundedBy f ‖constantCoeff f‖ := Cv.le_of fun r r0 r1 => by
  obtain ⟨i, a, a'⟩ := Cv.exists_top h (left_ne_zero_of_mul_eq_one e) r0 r1
  obtain ⟨j, b, b'⟩ := Cv.exists_top h' (right_ne_zero_of_mul_eq_one e) r0 r1
  by_cases z : i = 0; · simpa [z] using a
  have e := congrArg (coeff (i + j)) e
  rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ (a := (i, j)) (by simp), PowerSeries.coeff_one, if_neg (by omega)] at e
  obtain ⟨⟨k, l⟩, m, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)) ⟨(0, i + j), by simp [z]⟩ fun k => coeff k.1 f * coeff k.2 g
  simp at m
  rw [eq_neg_of_add_eq_zero_right e, norm_neg] at le
  have le := mul_le_mul le (congrArg (r ^ ·) m.2).ge (by positivity) (norm_nonneg _)
  simp only [norm_mul, pow_add, mul_mul_mul_comm _ ‖_‖ (r ^ _)] at le
  refine (le.not_gt ?_).elim
  obtain c | c : i < k ∨ j < l := by omega
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (a' k c) (b l) (by positivity) ((b' _ j.lt_succ_self).trans_le' (by positivity))
  · exact mul_lt_mul' (a k) (b' l c) (by positivity) ((a' _ i.lt_succ_self).trans_le' (by positivity))

theorem IsDefinedOverWitt.bdd (h : IsDefinedOverWitt g) : Bdd g :=
  have w : Witt p ≤ padicComplexIntegers₄ p := Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun x ⟨n, a, b⟩ =>
    (pow_le_one_iff_of_nonneg (n := n) (norm_nonneg x) fun z => a (z ▸ dvd_zero p)).1 (by rw [← norm_pow, b, norm_one])) IsRingOfIntegersOfClosed.closed
  (Submodule.span_le (p := (EllipticFunctions.Ser.Bdd ℂ_[p]).toSubmodule)).2 (by exact fun _ k => ⟨1, fun n => w (k n)⟩) h

variable (p) in
theorem Cv.mixed : P.Honda.Mixed p 2 ℂ_[p] := ⟨le_rfl, LF.p_ne p _, LF.norm_p_lt p _⟩

theorem Cv.inj (m : ℕ) : Function.Injective fun i => p ^ (m + 2 * i) := fun a b h => by
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le h; omega

theorem Cv.coeff_pow_Lg (m i : ℕ) : coeff (p ^ (m + 2 * i)) (HondaQuasiLog₂ p m) = ((p : ℂ_[p]) ^ i)⁻¹ := by
  have h : ∃ j, p ^ (m + 2 * i) = p ^ (m + 2 * j) := ⟨i, rfl⟩
  rw [HondaQuasiLog₂, coeff_mk, dif_pos h, ← inj m h.choose_spec]

theorem Cv.coeff_Lg_eq_zero_of_not_pow {m n : ℕ} (h : ¬ ∃ i, p ^ (m + 2 * i) = n) : coeff n (HondaQuasiLog₂ p m) = 0 := by
  rw [HondaQuasiLog₂, coeff_mk, dif_neg fun k => h (k.imp fun _ => Eq.symm)]

theorem Cv.hasSum_coeff_Lg (m : ℕ) (hx : ‖x‖ < 1) : HasSum (fun n => coeff n (HondaQuasiLog₂ p m) * x ^ n) (P.Honda.lg p 2 (x ^ p ^ m)) :=
  ((inj (p := p) m).hasSum_iff fun n h => by rw [coeff_Lg_eq_zero_of_not_pow h, zero_mul]).1 (((mixed p).hasSum (P.Honda.pow_q_lt hx)).congr_fun
    fun i => by rw [Function.comp, coeff_pow_Lg, inv_mul_eq_div, pow_add, pow_mul, pow_mul])

theorem converges_hondaLog (m : ℕ) : Conv (HondaQuasiLog₂ p m) := fun r r0 r1 => by
  obtain ⟨s, s0, rs, s1⟩ := (Cv.near_one r1).exists
  obtain ⟨x, a, b⟩ := ArtinSoluble.C.Rec.Ser.exists_norm_btwn p s0 s1
  exact squeeze_zero (fun _ => by positivity) (fun n => by grw [norm_mul, norm_pow, (rs.trans a).le])
    (tendsto_zero_iff_norm_tendsto_zero.1 (Cv.hasSum_coeff_Lg m b).summable.tendsto_atTop_zero)

theorem Lg_add_two_eq_smul_sub (m : ℕ) : HondaQuasiLog₂ p (m + 2) = (p : ℂ_[p]) • (HondaQuasiLog₂ p m - X ^ p ^ m) := by
  have c : Conv (HondaQuasiLog₂ p m - X ^ p ^ m) := sub_eq_add_neg (HondaQuasiLog₂ p m) _ ▸ (converges_hondaLog m).add (SeriesBoundedBy.conv (neg_mem (pow_mem EllipticFunctions.Ser.X_mem _)))
  refine Cv.ext (converges_hondaLog _) (c.smul _) fun x hx => ?_
  rw [ev_smul]; simp only [ev, map_sub, sub_mul]
  rw [((Cv.hasSum_coeff_Lg m hx).sub ((EllipticFunctions.Ser.val_X hx).pow _).sum).tsum_eq, (Cv.mixed p).frobenius_hondaLog_functional_equation (P.Honda.pow_q_lt hx),
    (Cv.hasSum_coeff_Lg _ hx).tsum_eq, add_sub_cancel_left, mul_div_cancel₀ _ (Cv.mixed p).ne, pow_add, pow_mul]

theorem derivative_hondaLog_bound (m : ℕ) : SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p m)) ((p : ℝ)⁻¹ ^ m) := fun n => by
  rw [coeff_derivative, ← Nat.cast_add_one]
  by_cases h : ∃ i, p ^ (m + 2 * i) = n + 1
  · obtain ⟨i, h⟩ := h
    rw [← h, Cv.coeff_pow_Lg, Nat.cast_pow, mul_comm, ← pow_sub₀ _ (Cv.mixed p).ne (by omega), norm_pow, ← LF.norm_p p ℂ_[p]]
    exact pow_le_pow_of_le_one (norm_nonneg _) (Cv.mixed p).lt.le (by omega)
  · simp [Cv.coeff_Lg_eq_zero_of_not_pow h]

end ArtinSoluble.L.Op.EllipticFunctions
