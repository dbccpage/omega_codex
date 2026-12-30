import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open ProPGrothendieck.CurveTowers.O (padicComplex_norm_prime_pos₂ padicComplex_norm_prime_lt_one₆ norm_sub_le_of_hasSum_tail norm_coeff_le_of_small_logDeriv norm_eq_of_norm_sub_lt_norm₂ norm_eq_one_of_pow_eq_one_of_ne_zero₂ norm_coeff_le_maximum_principle pow_eq_pow_of_norm_sub_lt)
open AbsoluteGrothendieck.L0 (Qb)
theorem n7_of : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma → ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius → ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance → ProPGrothendieck.CurveTowers.A.P.N7 := by
  intro pt sh mx ky eq p _ Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨-, -, pt, -⟩ := pt p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨ρ₁, r1, sh⟩ := sh p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨ρ₂, r2, K, mx⟩ := mx p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  replace ky := ky p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz
  replace eq := eq p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz
  have rm : ∀ {a b}, a ∈ OrdinaryDiscRegularFunctions T x W → b ∈ OrdinaryDiscRegularFunctions T x W → a * b ∈ OrdinaryDiscRegularFunctions T x W := fun u w => (pt _).2 fun V h => mul_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rp : ∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W → ∀ n : ℕ, a ^ n ∈ OrdinaryDiscRegularFunctions T x W := fun u n => (pt _).2 fun V h => pow_mem ((pt _).1 u V h) n
  have rc : ∀ c : Qb p, algebraMap _ _ c ∈ OrdinaryDiscRegularFunctions T x W := fun c => (pt _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)
  have zp : ∀ {u a}, IsOrdinaryDiscPoint T x W u → a ∈ OrdinaryDiscRegularFunctions T x W → ∀ n : ℕ, u (a ^ n) = u a ^ n := fun u w n => by
    induction n with
    | zero => simpa [PadicComplex.coe_eq] using u.1 1
    | succ n i => rw [pow_succ, (u.2.1 _ (rp w n) _ w).2, i, pow_succ]
  have ac : ∀ d (c : Qb p), T.af d (algebraMap _ _ c) = algebraMap _ _ c := fun d c => (tower_mem_fixedField_top_iff T _).1 (IntermediateField.algebraMap_mem _ c) d
  have fs := (tower_mem_fixedField_top_iff T _).1 co.2.2.1
  have dc := derivation_act_comm T D fun a m => (gd.1.2.2.2.2 a m).1
  obtain ⟨π, hπ⟩ : ∃ π, π = ‖(p : ℂ_[p])‖ := ⟨_, rfl⟩
  have p0 : 0 < π := hπ ▸ padicComplex_norm_prime_pos₂
  have p1 : π < 1 := hπ ▸ padicComplex_norm_prime_lt_one₆
  have pi : ∀ m : ℕ, K / p ^ m = K * π ^ m := fun m => by rw [hπ, padicComplex_norm_prime₄, inv_pow, div_eq_mul_inv]
  have ρ0 := lt_min r1 r2
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1
  obtain ⟨C, c1, c2⟩ := ((lim.eventually (ge_mem_nhds ρ0)).and ((lim.const_mul K).eventually (ge_mem_nhds (by simpa using pow_pos p0 2 : K * 0 < π ^ 2)))).exists
  refine ⟨C + 3, fun N l z z' k κ κ' σ zg cl nb hc im mv mv' => ?_⟩
  have pk : ∀ k, π ^ k ≤ 1 := fun k => pow_le_one₀ p0.le p1.le
  have c3 : π ^ (k + C) ≤ π ^ k * min ρ₁ ρ₂ := by rw [pow_add]; gcongr
  have c4 : π ^ (k + C) ≤ min ρ₁ ρ₂ := c3.trans (mul_le_of_le_one_left ρ0.le (pk k))
  suffices ∀ m : ℕ, (∀ L : ℕ → ℝ, (∀ n, 0 ≤ L n ∧ L n * min ρ₁ ρ₂ ^ n ≤ K) → (IsOrdinarySimpleZero T v D x ζ W s l z → L 0 ≤ K * π ^ m) → ∀ n, L n * (π ^ (k + C)) ^ (n + 1) ≤ π ^ (m + 2)) →
      (p : ℤ_[p]) ^ m ∣ (l κ').toAdd - (l κ).toAdd by
    refine ⟨this k fun L h _ n => ?_, fun ze => this _ fun L h u n => ?_⟩
    · have := (h n).1
      calc _ ≤ L n * (min ρ₁ ρ₂ ^ n * π ^ (k + C)) := by rw [pow_succ]; gcongr
        _ ≤ π ^ k * (K * π ^ C) := by rw [← mul_assoc, mul_left_comm, ← pow_add]; gcongr; exact (h n).2
        _ ≤ _ := by rw [pow_add]; gcongr
    have := (h n).1
    refine le_trans (b := π ^ (2 * k) * (K * π ^ C)) ?_ (by rw [pow_add]; gcongr)
    cases n with
    | zero =>
      rw [zero_add, pow_one, ← mul_assoc, mul_comm _ K]
      exact mul_le_mul (u ze) (pow_le_pow_of_le_one p0.le p1.le (by omega)) (by positivity) (this.trans (u ze))
    | succ n =>
      calc _ ≤ L (n + 1) * (min ρ₁ ρ₂ ^ n * (π ^ k * min ρ₁ ρ₂) * π ^ (k + C)) := by rw [pow_succ, pow_succ]; gcongr
        _ = π ^ (2 * k) * (L (n + 1) * min ρ₁ ρ₂ ^ (n + 1) * π ^ C) := by ring
        _ ≤ _ := by gcongr; exact (h _).2
  intro m hL
  obtain ⟨y, km⟩ := (ky m).1 l cl
  obtain ⟨a, ax, va, mz⟩ := mx l m y cl km
  obtain ⟨g, gf, mz⟩ := mz z nb.1
  obtain ⟨n, o⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  have q := o ▸ (hz m).1
  have wd : ∀ d : O.toSubgroup, T.af d (g * y) = algebraMap _ _ (ζ m ^ (l d).toAdd.appr m) * (g * y) := fun d => by rw [map_mul, km.2, (tower_mem_fixedField_iff T _ _).1 gf d d.2, Algebra.smul_def, mul_left_comm]
  generalize g * y = w at mz wd
  obtain ⟨fr, f0, mz⟩ := mz (w ^ (n + 1)) (by rw [o])
  have K0 := (v.nonneg a).trans va
  have wr : w ∈ OrdinaryDiscRegularFunctions T x W := (pt _).2 fun V h => (V.valuation_le_one_iff _).1 ((pow_le_one_iff n.succ_ne_zero).1 (by rw [← map_pow, V.valuation_le_one_iff]; exact (pt _).1 fr V h))
  have sr : σ w ∈ OrdinaryDiscRegularFunctions T x W := im ▸ ⟨w, wr, rfl⟩
  have sz := (ky m).2 N σ zg
  have sd : ∀ d : O.toSubgroup, T.af d (σ w) = algebraMap _ _ (ζ m ^ (l d).toAdd.appr m) * σ w := fun d => by
    rw [← RingAut.mul_apply, ← (zg.2.1 d).eq, RingAut.mul_apply, wd, map_mul, map_pow, map_pow, sz]
  have one : ∀ i : ℕ, algebraMap _ T.KK (ζ m ^ i) ^ (n + 1) = 1 := fun i => by rw [← map_pow, pow_right_comm, q.pow_eq_one, one_pow, map_one]
  have ff : w ^ (n + 1) ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d e => by rw [map_pow, wd ⟨d, e⟩, mul_pow, one, one_mul]
  have bf : σ w * w ^ n ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d e => by rw [map_mul, map_pow, wd ⟨d, e⟩, sd ⟨d, e⟩, mul_pow, mul_mul_mul_comm, ← pow_succ', one, one_mul]
  have br := rm sr (rp wr n)
  have t0 : ∀ b, ty T D s z b 0 = z b := fun b => by simp [ty]
  have fe : ∀ u, LiesOnSameSheet T D x W s O z u → ‖u s - z s‖ ≤ π ^ (k + C + 1) → ‖u w ^ (n + 1) - z w ^ (n + 1)‖ < π ^ (m + 1) * ‖z w ^ (n + 1)‖ := fun u nu l => by
    rw [← zp nu.2.1 wr, ← zp nb.1 wr]
    generalize w ^ (n + 1) = f at *
    have hs := nu.2.2 f fr ff
    rw [← mul_div_cancel₀ (u s - z s) (norm_pos_iff.1 padicComplex_norm_prime_pos₂)] at hs
    generalize e : PowerSeries.mk (ty T D s z (D f / D s)) * (PowerSeries.mk (ty T D s z f))⁻¹ = L at mz
    have tr := fun n => IsUltrametricDist.norm_add_le_max (coeff n L - ty T D s z a n) (ty T D s z a n)
    simp only [sub_add_cancel] at tr
    refine (t0 f ▸ norm_sub_le_of_hasSum_tail hs (norm_coeff_le_of_small_logDeriv (L := fun n => coeff n L) (fun n => ?_) (pk (m + 2)) fun n => le_trans ?_ (hL (fun n => ‖coeff n L‖) (fun n => ⟨norm_nonneg _, ?_⟩) (fun ze => ?_) n))).trans_lt ?_
    · have := congrArg (coeff n) ((eq_mul_inv_iff_mul_eq (by simpa [t0] using f0)).1 e.symm)
      simp only [coeff_mul, coeff_mk] at this
      rw [this, ty, ty, Nat.factorial_succ, Nat.cast_mul, Function.iterate_succ_apply, ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
    · rw [norm_mul, norm_pow, norm_div, ← hπ]; gcongr; rwa [div_le_iff₀ p0, ← pow_succ]
    · refine (mul_le_mul_of_nonneg_right (tr n) (by positivity)).trans ?_
      rw [max_mul_of_nonneg _ _ (by positivity)]
      exact max_le (le_trans (by gcongr; exact min_le_right _ _) ((mz n).trans (pi m ▸ mul_le_of_le_one_right K0 (pk m))))
        (le_trans (by gcongr; exact min_le_left _ _) (((sh z nb.1).1 a ax.1 ax.2.1 n).trans va))
    · exact (tr 0).trans (pi m ▸ max_le (by simpa using mz 0) (t0 a ▸ ze.2.2.1 a _ ax))
    · exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ p0 p1 (by omega)) (norm_pos_iff.2 f0)
  have fn : ∀ u, LiesOnSameSheet T D x W s O z u → ‖u s - z s‖ ≤ π ^ (k + C + 1) → ‖u w‖ = ‖z w‖ := fun u nu l =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n.succ_ne_zero).1 (by rw [← norm_pow, ← norm_pow]; exact norm_eq_of_norm_sub_lt_norm₂ ((fe u nu l).trans_le (mul_le_of_le_one_left (norm_nonneg _) (pk _))))
  obtain ⟨γ, g1, g2⟩ := id mv
  obtain ⟨γ', g1', g2'⟩ := mv'
  obtain rfl : γ = γ' := AlgEquiv.ext fun c => (algebraMap _ T.KK).injective ((g1 c).symm.trans (g1' c))
  have ev : ∀ u (d : O.toSubgroup), IsOrdinaryDiscPoint T x W u → (u ∘ T.af d) (σ w) = (ζ m : ℂ_[p]) ^ (l d).toAdd.appr m * u (σ w) := fun u d h => by
    rw [Function.comp_apply, sd, (h.2.1 _ (rc _) _ sr).2, h.1, PadicComplex.coe_eq, PadicComplex.coe_eq, map_pow]
  have q' : IsPrimitiveRoot (ζ m : ℂ_[p]) (n + 1) := q.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  have e := (ev z κ nb.1).symm.trans (g2 w wr)
  have pn := (((eq N W s γ σ zg co g1).2 W s z co im nb.1).2 _ mv fun c => by rw [Function.comp_apply, ac, nb.1.1]).1
  have gi : ∀ c, σ⁻¹ (algebraMap _ _ c) = algebraMap _ _ (γ⁻¹ c) := fun c => σ.symm_apply_eq.2 (by rw [g1]; exact congrArg _ (γ.apply_symm_apply c).symm)
  have im' : ⇑(σ⁻¹ : RingAut T.KK) '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W := by nth_rw 1 [← im]; exact σ.toEquiv.symm_image_image _
  replace eq := fun u => (eq N W s γ⁻¹ σ⁻¹ ⟨fun a m => σ.symm_apply_eq.2 (zg.1 a m).symm, fun q => (zg.2.1 q).inv_left, fun a => (zg.2.2 _).symm.trans (congrArg v (σ.apply_symm_apply a))⟩ co gi).2 W s u co im'
  have bk := ((eq _ pn).2 z ⟨γ⁻¹, gi, fun a m => (eq_inv_smul_iff (g := γ) (α := ℂ_[p])).2 ((g2 _ (im' ▸ ⟨a, m, rfl⟩)).symm.trans (congrArg _ (σ.apply_symm_apply a)))⟩ nb.1.1).2.2
  have zb : ∀ u, IsOrdinaryDiscPoint T x W u → u (σ w * w ^ n) = u (σ w) * u w ^ n := fun u h => by rw [(h.2.1 _ sr _ (rp wr n)).2, zp h wr]
  have nβ : ‖z (σ w)‖ = ‖z w‖ := by rw [← norm_padicAbsGalois_smul γ (z w), ← e, norm_mul, norm_pow, norm_eq_one_of_pow_eq_one_of_ne_zero₂ n.succ_ne_zero q'.pow_eq_one, one_pow, one_mul]
  have mm := norm_coeff_le_maximum_principle (b := fun j => ty T D s z (σ w * w ^ n) j * ((p : ℂ_[p]) ^ (k + C + 1)) ^ j) (ε := ‖z (σ w) * z w ^ n‖) fun ω o => by
    have nc : ‖p ^ (k + C + 1) * ω‖ = π ^ (k + C + 1) := by rw [norm_mul, o, norm_pow, hπ, mul_one]
    have lt : π ^ (k + C + 1) < ρ₁ := (pow_lt_pow_right_of_lt_one₀ p0 p1 (by omega)).trans_le (c4.trans (min_le_left _ _))
    obtain ⟨u, nu, us⟩ := (sh z nb.1).2 _ (nc ▸ lt)
    rw [← sub_eq_iff_eq_add'] at us
    obtain ⟨u', -, mu⟩ := (eq u nu.2.1).1
    obtain ⟨i, j⟩ := bk u u' nu.2.1 mu
    rw [Function.comp_apply, fs, us, nc] at i j
    have := j ρ₁ (sh _ pn).1 lt ⟨pn, nu.2.1, fun b r f => by
      have : ∀ j, T.af κ ((fun b => D b / D s)^[j] b) = (fun b => D b / D s)^[j] b := fun j => by
        induction j with
        | zero => exact (tower_mem_fixedField_iff T _ _).1 f κ κ.2
        | succ j i => rw [Function.iterate_succ_apply', map_div₀, ← dc, ← dc, i, fs]
      simpa only [ty, Function.comp_apply, this, fs] using nu.2.2 b r f⟩
    obtain ⟨δ, -, t⟩ := mu
    refine ⟨_, by simpa only [us, mul_pow, mul_assoc] using nu.2.2 _ br bf, le_of_eq ?_⟩
    rw [zb u nu.2.1, norm_mul, norm_mul, norm_pow, norm_pow, fn u nu (by rw [us, nc]), nβ, ← fn u' this i.le, ← norm_padicAbsGalois_smul δ, ← t _ sr]
    exact congrArg (‖u' ·‖ * _) (σ.symm_apply_apply w)
  replace hc : ‖z' s - z s‖ ≤ π ^ 2 * π ^ (k + C + 1) := by
    rw [← pow_add, hπ, padicComplex_norm_prime₄, inv_pow, ← one_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)]
    rwa [show 2 + (k + C + 1) = k + (C + 3) by ring]
  have tl := norm_sub_le_of_hasSum_tail (ε := π ^ 2 * ‖z (σ w) * z w ^ n‖) (nb.2.2 _ br bf) fun j => by
    refine le_trans ?_ (mul_le_mul (pow_le_of_le_one (by positivity) (pk 2) j.succ_ne_zero) (mm (j + 1)) (norm_nonneg _) (by positivity))
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ← hπ, mul_left_comm, ← mul_pow]; gcongr
  rw [t0, zb z nb.1, zb z' nb.2.1] at tl
  have w0 : 0 < ‖z w‖ := norm_pos_iff.2 (ne_zero_pow n.succ_ne_zero (zp nb.1 wr _ ▸ f0))
  have := pow_eq_pow_of_norm_sub_lt _ (galoisExtendCompletion_norm γ) o q' (by rw [galoisExtendCompletion_coe, show γ (ζ m) = ζ m from (algebraMap _ T.KK).injective ((g1 _).symm.trans sz)]) e ((ev z' κ' nb.2.1).symm.trans (g2' w wr))
    (hπ ▸ fe z' nb (hc.trans (mul_le_of_le_one_left (by positivity) (pk 2)))) (tl.trans_lt (mul_lt_mul_of_pos_right (hπ ▸ pow_lt_self_of_lt_one₀ p0 p1 one_lt_two) (by rw [norm_mul, norm_pow, nβ]; positivity)))
  have := q'.pow_inj ((PadicInt.appr_lt _ m).trans_eq o) ((PadicInt.appr_lt _ m).trans_eq o) this
  simpa [this] using dvd_sub (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (l κ').toAdd)) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (l κ).toAdd))
end ProPGrothendieck.CurveTowers.A.P
