import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundPartition
import Gln.GaussianModel.FiniteCovers.Averages.Values.Cells
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Norm

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Build

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Frobenius D Z} {q : Onto Z Z'} {Q : Class L}
  {C : FullCurve D Z'}

namespace LieCells

variable (T) in
structure Modelled (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (q : Onto Z Z') (A : SlidingFunctions.Cells.Stage D Z') : Prop where
  levels : A.HasLevels
  frob (ω) : A.C.frob ω = q (T.θ ω)
  t_eq : A.t = t
  subset : S ⊆ A.S
  near (ξ) : ∫ z in unitBand Z ξ, d2 (A.Y (q z)) (T.avg m t z) ≤ η

variable (T) in
structure Probing (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (κ : ℝ → ℝ) (q : Onto Z Z') (A : SlidingFunctions.Cells.Stage D Z') : Prop
    extends Modelled T m t η S q A where
  probed : Nonempty (Probed A κ)

theorem Modelled.models {T : SlidingFunctions.Tower D Z} {m t η S A} (h : Modelled T.toFrobenius m t η S q A) : Models T m t η S q A := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem Modelled.nearly [Averaging L] {m t S A} {η c e : ℝ} (h : Modelled T m t η S q A) (k : Marked m) (p : 0 < c) (l : η ≤ c * e) (ξ) :
    Nearly (onBand Z ξ) e fun z => d2 (A.Y (q z)) (T.avg m t z) ≤ c :=
  .of_integral ((A.bddFlags_Y.comp q.measurePreserving.measurable).d2 (by fun_prop)).integrable (.of_forall (by simp)) p ((h.near ξ).trans l)

end LieCells

namespace IsCurveOf
open LieCells
variable [Linear Z'] [Averaging L] (curve : IsCurveOf T q Q C)
include curve

theorem exists_steady_background : ∀ᶠ X : ℕ in atTop, ∀ {N ρ b w ε j δ x y η m} {S : Set Site}, Sizes N ρ b w ε j X → IsMarking N ρ m → (∀ ζ, (m ζ).In (Q ·)) →
    IsAlmostTranslationInvariantOn q (exp (-j)) δ m → (∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0) → 4 * (δ + (2 * ρ + 1) / N) ≤ η → S.Countable →
    ∃ κ, ∀ t, ∃ A, Probing T m t η S κ q A ∧ (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = X ^ 100 ∧ Icc x y ⊆ A.free) ∧ (∃ g, A.C = C.moved g) ∧
      ∀ z, 0 < A.outer z → dist z (Z'.real (-t)) < exp (-j) := by
  obtain ⟨ι, H⟩ := curve.noDiffusion
  obtain ⟨K, shape⟩ := exists_shape H
  obtain ⟨K', tiling⟩ := exists_tiling H
  obtain ⟨M, -, windows⟩ := Marks.exists_weighs
  have := curve.sharp
  filter_upwards [eventually_cast_ge K, eventually_cast_ge K', (eventually_cofinite.1 C.eventually_good).eventually_all.2 fun p _ => eventually_cast_ge p,
    ((tendsto_pow_atTop (n := 10) (by simp)).eventually ((eventually_weighs D).and (eventually_ge_atTop M))).natCast_atTop]
    with X KX KX' good weighs N ρ b w ε j δ x y η m S s h inQ ⟨e, ie, le, ev⟩ hole hη cS
  obtain ⟨N4, ρ0, hb, hw, ⟨ε0, ε1⟩, hX, hρ, j1, jX, hj⟩ := s
  have N1 : 1 ≤ N := by linarith
  have β1 := one_le_pow₀ (n := 3) N1
  have ρw : 8 * ρ + 4 ≤ w := by nlinarith
  have w0 : (0 : ℝ) < w := by linarith
  have d0 : 0 < (ε / w) ^ 20 := by positivity
  have wd : w * (ε / w) ^ 20 ≤ ε := (le_div_iff₀' w0).1 (pow_le_of_le_one (by positivity) ((div_le_one w0).2 (by linarith)) (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d, d = (ε / w) ^ 20 := ⟨_, rfl⟩
  replace hX : (d ^ 4)⁻¹ ≤ X := le_of_eq_of_le (by rw [hd]; field_simp) hX
  rw [← hd] at d0 wd
  have d1 : 4 * d ≤ ε := by nlinarith
  have d4 : d ^ 4 ≤ d := pow_le_of_le_one d0.le (by linarith) four_ne_zero
  have wX : 10000 * (w : ℝ) ≤ X := by grw [← hX, d4]; field_simp; linarith
  have X1 : (1 : ℝ) ≤ X := by linarith
  have pw (a b : ℕ) (l : a < b) : 2 * (X : ℝ) ^ a ≤ X ^ b := by grw [← pow_le_pow_right₀ X1 l.nat_succ_le, pow_succ']; gcongr; linarith
  have X10 : (X : ℝ) < X ^ 10 := by linarith [pw 1 10 (by norm_num)]
  have inv : ((X : ℝ) ^ 10)⁻¹ ≤ d ^ 4 := inv_le_of_inv_le₀ (by positivity) (hX.trans X10.le)
  have hℓ : exp (-j) ≤ ((X : ℝ) ^ 10)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ X1 (by norm_num)).trans hj)
  have ℓ1 : exp (-j) ∈ Ioc 0 1 := ⟨exp_pos _, by linarith⟩
  have j4 : 4 ≤ j := exp_le_exp.1 (by
    grw [← hj, show exp 4 = exp 1 ^ 4 by simp, exp_one_lt_three]; linarith [pw 1 300 (by norm_num)])
  have ρX : ρ + 1 ≤ X := by linarith
  obtain ⟨F, reach⟩ := shape j j1 (X ^ 10) (by grw [ge_iff_le, KX, jX, ← sq]; exact pow_le_pow_right₀ X1 (by norm_num))
  obtain ⟨G⟩ := tiling j j4 ρ ρ0 _ (region_subset (x := x) (y := y) (r := -2 * ((X : ℝ) ^ 10)⁻¹) (by simp)) (d ^ 3 / 8) <| by
    refine le_trans (b := (X : ℝ)⁻¹) ?_ ((inv_le_of_inv_le₀ (by positivity) hX).trans (by field_simp; linarith))
    grw [KX', ρX, hℓ]; field_simp; exact one_le_pow₀ X1
  have e0 : 0 ≤ e := fun ζ => (d2_nonneg ..).trans (ev ζ 1 (by simp [exp_nonneg]))
  have pick (i) : ∃ ζ', ∀ ζ, 0 < G.ψ i (q ζ)⁻¹ → d2 (m ζ') (m ζ) ≤ e ζ := ⟨Classical.epsilon fun ζ => 0 < G.ψ i (q ζ)⁻¹, fun ζ p => by
    simpa using ev ζ (ζ⁻¹ * _) (by simpa using G.near p (Classical.epsilon_spec (p := fun ζ => 0 < G.ψ i (q ζ)⁻¹) ⟨ζ, p⟩))⟩
  choose ζ near using pick
  choose φ hφ _ bound mean close using fun i => Marks.exists_truncation (by simp) N4 (h.mean_eq (ζ i)) (h.moment (ζ i))
  choose S' cS' on using fun i => exists_sites ((m (ζ i)).comp (φ i) (hφ i))
  have cnt := cS.union (countable_iUnion cS')
  replace on (i τ) := On.mono (on i τ) ((subset_iUnion S' i).trans (subset_union_right (s := S)))
  obtain ⟨g, dis⟩ := C.exists_copy cnt
  let P : BackgroundData (C.moved g).toCurve w := {
    ρ, x, y, δ := d, M := X ^ 10, β := N ^ 3, ℓ := exp (-j), ν := _, E := _, U := _, V := _
    tiling := ⟨G.I, G.ψ, G.core, ⟨G.profiles.1, G.profiles.2, G.profiles.3⟩, G.le_one, G.pos_near, G.near, G.energy_le, G.measurable, G.eq_one, G.plateau, G.loss⟩
    shape := ⟨F.outer, F.inner, F.open_outer, F.open_inner, F.outer_le, F.inner_le, F.outer_eq, F.pos_mem, F.mass_pos, F.mass_le, F.energy_outer,
      F.energy_inner, F.doubling⟩
    reach, mark i := (m (ζ i)).comp (φ i) (hφ i)
    isMark i := ⟨lawSupportedIn_comp _ _ measurableSet_Icc (bound i), mean i, fun τ => On.mono (on i τ) dis.subset_compl_right⟩
    neutral i := (h.neutral _).comp (isLat_class _) _
    m := (exists_simple G.measurable fun i => (m (ζ i)).comp (φ i) (hφ i)).choose, m_eq := (exists_simple G.measurable _).choose_spec
    δ_pos := d0, small := by linarith, M_pos := by positivity, inv_le := inv, ℓ_pos := exp_pos _, ℓ_le := hℓ, ρ_nonneg := ρ0, exp_le := by linarith
    one_le := β1, wide := by linarith, weighs := weighs.1
    cost := by
      grw [KX', ρX, hρ, jX, show 2 * ρ ≤ X by linarith, show (w : ℝ) ≤ X by linarith]
      linarith [pw 3 10 (by norm_num), pw 6 10 (by norm_num)]
    good p l := by_contra fun n => by linarith [good p n] }
  refine (P.exists_stage' curve.frob curve.isPart (curve.translates g) (fun i => (inQ _).comp (isLat_class _) (hφ i)) (R := X ^ 100) cnt dis on
    (by push_cast; exact (pow_mul (X : ℝ) 10 10).ge) (show exp (-j) ≤ _ by rw [exp_neg, Nat.cast_pow, ← pow_mul]; exact inv_anti₀ (by positivity) hj)
    ⟨ε0, ε1⟩ ε0.le hd.le hb hw (show (w : ℝ) ≤ X ^ 10 by linarith) (windows.mono weighs.2)).imp fun κ k t => ?_
  obtain ⟨A, probed, eC, rfl, eS, eqs, -, eo, eY⟩ := k t
  refine ⟨A, ⟨⟨probed.some.hasLevels, eC ▸ curve.frob, rfl, eS ▸ subset_union_left, fun ξ => ?_⟩, probed⟩, by rwa [Nat.cast_pow] at eqs, ⟨g, eC⟩, fun z p => ?_⟩
  · simp only [eY]
    refine (P.near' q h N1 ?_ hole e0 ie (fun i z p => (d2_triangle ..).trans (add_le_add (close i) (near i z p))) _ ξ).trans (by linarith)
    change _ * d ≤ _; grw [pow_le_pow_right₀ N1 (show 2 ≤ 3 by norm_num), show N ^ 3 ≤ w by nlinarith only [hb, hw, β1, ρ0]]; linarith
  · rw [eo] at p; rw [← dist_mul_right _ _ (Z'.real (-A.t))⁻¹, mul_inv_cancel]
    exact lt_of_lt_of_le (reach _ p) (pow_le_of_le_one ℓ1.1.le ℓ1.2 two_ne_zero)

theorem fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ m, FineIn Q q j m → ∀ S : Set Site, S.Countable → ∃ κ, ∀ t,
    ∃ A, Probing T m t ((j : ℝ) ^ a)⁻¹ S κ q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧ A.R = j ^ K ∧ ∀ p ∈ C.good, p ∈ A.C.good := by
  refine ⟨(a + 2) * 3 + 2, fun c big e pos => ⟨(c + e) * 80 * 100, ?_⟩⟩
  filter_upwards [(tendsto_pow_atTop (n := (c + e) * 80) (by positivity)).eventually curve.exists_steady_background, eventually_cast_ge 10000,
    (eventually_pow_le ((c + e) * 80 * 300)).natCast_atTop, (tendsto_sqrt_atTop.eventually (eventually_pow_le (2 * (a + 2)))).natCast_atTop]
    with j cov l x y m f S cS
  have one : (1 : ℝ) ≤ j := by linarith
  have lg := log_le_self j.cast_nonneg
  have le := le_self_pow₀ (n := (c + e) * 80) one (by positivity)
  rw [pow_mul, sq_sqrt j.cast_nonneg] at y
  refine (cov (N := j ^ (a + 2)) (ρ := log j) (b := j ^ ((a + 2) * 3 + 2)) (w := j ^ c) (ε := ((j : ℝ) ^ e)⁻¹) (j := j) (x := 1) (y := 0)
    (η := ((j : ℝ) ^ a)⁻¹) ⟨?_, by positivity, ?_, ?_, ⟨by positivity, ?_⟩, by simp [pow_mul, pow_add],
      by simpa [exp_log (one_pos.trans_le one)], one, by simpa, by simpa [← pow_mul]⟩ (marking_mono f.toIsMarking (le_self_pow₀ one (by positivity)) le_rfl)
    f.mem f.steady (by simp) ?_ cS).imp fun κ k t => ?_
  · linarith [le_self_pow₀ (n := a + 2) one (by positivity)]
  · rw [pow_add _ (_ * 3), pow_mul]; gcongr; nlinarith only [l, lg]
  · grw [Nat.cast_pow, ← pow_le_pow_right₀ one big.nat_succ_le, pow_succ' _ (_ + 2)]; gcongr; linarith
  · grw [← le_self_pow₀ one pos.ne', ← l]; norm_num
  · grw [exp_neg, ← y, lg, pow_add]; field_simp; nlinarith only [l]
  obtain ⟨A, p, ⟨e1, e2, e3, e4, -⟩, ⟨g, eC⟩, -⟩ := k t
  exact ⟨A, p, e1, e2, e3, by simp [e4, pow_mul], fun _ l => eC ▸ l⟩

theorem models (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ m, FineIn Q q j m → ∀ (t) (S : Set Site), S.Countable →
    ∃ A, Modelled T m t ((j : ℝ) ^ a)⁻¹ S q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧ A.R = j ^ K ∧ ∀ p ∈ C.good, p ∈ A.C.good :=
  (curve.fine a).imp fun _ k c l e p => (k c l e p).imp fun _ k => k.mono fun _ k m f t S s =>
    let ⟨_, k⟩ := k m f S s; let ⟨A, k, r⟩ := k t; ⟨A, k.1, r⟩

end IsCurveOf
end FiniteCoverTheory
