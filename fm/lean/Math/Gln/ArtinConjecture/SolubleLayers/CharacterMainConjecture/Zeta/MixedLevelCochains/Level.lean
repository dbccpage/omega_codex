import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.PolarParts
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Cochain
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField Module Filter Topology IsUltrametricDist
open scoped Z.K
variable {k K Y : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [Zero Y]
  {X : Z.K.CMTypeData k p} {r N w : ℕ} {V Mx : Set (Pl K)} {n : Type} [Fintype n] [DecidableEq n] {φ : K × UnitsAt V → ℂ}

theorem test_map {Y' : Type} [Zero Y'] {φ : K × UnitsAt V → Y} (h : IsTest V Mx N φ) (f : Y → Y') (e : f 0 = 0) :
    IsTest V Mx N fun z => f (φ z) := ((periodicBoundedSupport_of_isTest h).map f e).isTest le_rfl

def term (σ : Fin (r + 1) → K →+* ℂ) (φ : K × UnitsAt V → ℂ) (w : ℕ) (x : K) : ℂ := ft (fun y => φ (x, y)) x / (∏ i, σ i x) ^ w

theorem hecke_eq (σ : Fin (r + 1) → K →+* ℂ) :
    hecke V σ φ w = (w - 1).factorial ^ (r + 1) * (vol V * ∑' x : Kˣ ⧸ GlobalUnits K, term σ φ w x.out) := by
  simp only [hecke, mul_div_assoc, tsum_mul_left]; rfl

namespace Setup
variable (S : Setup X r V Mx) {W : Set (Pl K)} {H : Subgroup Kˣ}

theorem summable (h : IsTest V W N φ) (hw : 3 ≤ w) (le : H ≤ GlobalUnits K) (fin : H.relIndex (GlobalUnits K) ≠ 0) :
    Summable fun x : Kˣ ⧸ H => term S.σ φ w x.out := by
  obtain ⟨B, hB⟩ := (finite_range h).isBounded.exists_norm_le
  have ⟨M, h0, h1, h2, _⟩ := h
  simp only [Near, sub_zero, Nat.cast_one] at h1
  have ne : (p * M : K) ≠ 0 := by simp [h0.ne', hp.out.ne_zero]
  refine MixedLevelCochains.summable le fin (f := term S.σ φ w) (c := (p ^ finrank ℚ K * (p * M) : K)) (B := B) (s := w / 2) (by simp [h0.ne', hp.out.ne_zero])
    (by linarith [show (3 : ℝ) ≤ w from mod_cast hw]) (fun x hx => ?_) fun x => ?_
  · replace hx := (div_ne_zero_iff.1 hx).1
    obtain ⟨y, hy⟩ := not_forall.1 (mt fourier_eq_zero_of_forall_eq_zero hx)
    have := dividesAt_of_fourier_ne_zero (f := fun y => φ (x, y)) S.finite ⟨_, S.place_embedding_mem 0⟩ S.lt ne (DividesAt.rfl.dividesAt_mul_right (.nat M)) (fun z hz y =>
      h2 _ _ _ _ (by simp [Near]) ((DividesAt.rfl.dividesAt_mul_left (.nat p)).trans (one_eq.1 (QuotientGroup.mk_mul_of_mem y hz)))) hx
    rw [mul_comm] at this
    exact this.isInt (by simpa [mul_assoc] using (DividesAt.dividesAt_mul_left (h1 x y hy) (.nat p)).dividesAt_mul_left (.nat (p ^ finrank ℚ K)))
  · rw [S.abs_norm, ← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, term, norm_div, norm_pow]
    gcongr
    exact norm_fourier_le S.finite (test_periods h x) fun y => hB _ ⟨_, rfl⟩

theorem tsum_sum {ι : Type} (s : Finset ι) {f : ι → K × UnitsAt V → ℂ} (h : ∀ i, IsTest V W N (f i)) (e : ∀ z, ∑ i ∈ s, f i z = φ z)
    (hw : 3 ≤ w) (le : H ≤ GlobalUnits K) (fin : H.relIndex (GlobalUnits K) ≠ 0) :
    ∑' x : Kˣ ⧸ H, term S.σ φ w x.out = ∑ i ∈ s, ∑' x : Kˣ ⧸ H, term S.σ (f i) w x.out := by
  rw [← Summable.tsum_finsetSum fun i _ => S.summable (h i) hw le fin]
  refine tsum_congr fun x => ?_
  simp only [term, ← Finset.sum_div, ← e]
  rw [fourier_finset_sum S.finite s fun i => test_periods (h i) _]

theorem hecke_sum (h : IsTest V W N φ) (hw : 3 ≤ w) :
    hecke V S.σ φ w = ∑ c ∈ (finite_range h).toFinset, c * hecke V S.σ (fun z => isVal c (φ z)) w := by
  simp only [hecke_eq]
  rw [S.tsum_sum _ (fun c => test_map h (fun x => c * isVal c x) (by simp)) (sum_isVal (finite_range h)) hw le_rfl (by simp)]
  simp only [Finset.mul_sum, term, fourier_const_mul, mul_div_assoc, tsum_mul_left]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem term_per (h : IsTest V W N φ) (hw : 2 * Units.torsionOrder k ∣ w) (g : UnitsAt V) (hg : g.1 ∈ GlobalUnits K) (e : pull g φ = φ) :
    g.1 ∈ periods fun x : Kˣ => term S.σ φ w x := fun x => by
  simp only [term, mul_comm x, Units.val_mul, map_mul, Finset.prod_mul_distrib, mul_pow, S.prod_pow hg hw, one_mul]
  rw [fourier_unit_mul S.finite (test_periods h _)]
  conv_rhs => rw [← e]
  rfl

end Setup

theorem Frame.series_eq (S : Frame X r V Mx n) {u : Fin r → UnitsAt V} (hu : IsFund fun j => (u j).1) {q m : ℕ} [NeZero q]
    [Fintype (_ ⧸ one V (q : K))] (m0 : m ≠ 0) (hm : (q ^ finrank ℚ K).factorial ∣ m) {a : K × UnitsAt V → ℤ} (h : IsTest V Mx N a)
    (inv : ∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → pull g a = a) (w3 : 3 ≤ w) (hw : 2 * Units.torsionOrder k ∣ w) {κ : ℂ} (κ0 : κ ≠ 0) :
    hecke V S.σ (a ·) w / (∏ i, S.ω (S.res i)) ^ w = vol V / Units.torsionOrder K / κ / m ^ r * ∑ i : _ ⧸ one V (q : K),
      EisensteinKronecker.series X S.v (fun j => S.ρ ((u j).1 ^ m)) (fun l => κ * ft (fun y => cut i a (S.co.symm l, y)) (S.co.symm l)) w := by
  have t := test_map h (Int.cast (R := ℂ)) Int.cast_zero
  have w0 := Units.torsionOrder_ne_zero K
  have fin := (hu.index m).trans_ne (mul_ne_zero w0 (pow_ne_zero _ m0))
  have e := (hasSum_sub (hu.le m) fin (f := fun x : Kˣ => term S.σ (a ·) w x) (fun g hg => S.term_per t hw ⟨g, fun v _ => hg v trivial⟩ hg
    (congrArg (Int.cast ∘ ·) (inv _ hg))) (S.summable t w3 le_rfl (by simp))).tsum_eq
  rw [S.tsum_sum .univ (isTest_cut (q := q) h) (by simp [cut]) w3 (hu.le m) fin, hu.index] at e
  have (i : _ ⧸ one V (q : K)) : EisensteinKronecker.series X S.v (fun j => S.ρ ((u j).1 ^ m)) (fun l => κ * ft (fun y => cut i a (S.co.symm l, y)) (S.co.symm l)) w =
      (w - 1).factorial ^ (r + 1) * (κ / (∏ i, S.ω (S.res i)) ^ w *
        ∑' x : Kˣ ⧸ Subgroup.closure (Set.range fun j => (u j).1 ^ m), term S.σ (cut i a) w x.out) := by
    let f (l) := κ * ft (fun y => cut i a (S.co.symm l, y)) (S.co.symm l) / (∏ σ, S.v.repr (Z.K.emb X.Φ l) σ) ^ w
    have hf (x) : f (S.co.toEquiv x) = κ / (∏ i, S.ω (S.res i)) ^ w * term S.σ (cut i a) w x := by
      simp only [f, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply, repr_emb, Finset.prod_mul_distrib, mul_pow, term, div_mul_div_comm]
    refine congrArg _ ((tsum_quot S.co.toEquiv (f := f) (H := .closure (Set.range fun j => (u j).1 ^ m)) (fun x y => ?_)
      (by rw [hf]; simp [term, show w ≠ 0 by omega]) ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun j x => ?_))).trans
      (by simp only [hf, tsum_mul_left]))
    · rw [closure_ρ]; simp [ρ_co, mul_comm]
    simp only [hf]
    have un := (GlobalUnits K).pow_mem (hu.un j) m
    refine congrArg _ (S.term_per (isTest_cut h i) hw (u j ^ m) un (funext fun z => ?_) x)
    simp only [cut, pull, ← congrFun (inv (u j ^ m) un) z]
    rw [mul_comm _ z.2, QuotientGroup.mk_mul_of_mem _ (pow_mem (NeZero.ne q) hm _)]
  simp only [this, ← Finset.mul_sum, e, hecke_eq]
  push_cast; field_simp

theorem padicLog_pow_of_norm_eq_one {z : ℂ} (h : ‖X.ι z‖ = 1) (m : ℕ) : P.padicLogarithm (X.ι z ^ m) = m * P.padicLogarithm (X.ι z) := by
  have {x : PadicAlgCl p} (h : ‖x‖ = 1) : P.padicLogarithm (P.toPadicComplex₂ x) = P.toPadicComplex₂ (P.padicLogarithm x) :=
    Tendsto.limUnder_eq ((((AddMonoidHomClass.isometry_of_norm _ P.norm_toCp_eq).continuous.tendsto _).comp (P.tendsto_padicLogarithm h)).congr
      fun n => by simp only [Function.comp_apply, map_div₀, map_sub, map_pow, map_one, map_natCast])
  rw [show X.ι z = P.toPadicComplex₂ (X.j z) from rfl] at h ⊢
  rw [P.norm_toCp_eq] at h
  rw [← map_pow, this h, this (by simp [h]), P.plog_pow h, map_mul, map_natCast]

structure Far (r : ℕ) (ω : X.Φ → ℂ) (δ : ℝ) (w : ℕ) : Prop where
  three : 3 ≤ w
  dvd : 2 * Units.torsionOrder k ∣ w
  per : ∀ s, ‖(X.Ω s / X.ι (ω s)) ^ w - 1‖ ≤ δ
  cong : ∃ M : ℕ, M ≠ 0 ∧ ‖(M : ℂ_[p])‖ ≤ δ ∧ M * (M ^ (2 * (r + 1))).factorial ∣ w

theorem eventually_far (r) {ω : X.Φ → ℂ} (h : ∀ s, ‖X.Ω s / X.ι (ω s)‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, Far r ω δ j.factorial := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))
  have := hp.out.pos
  have := Units.torsionOrder_pos k
  have d (m : ℕ) (h : 0 < m) : ∀ᶠ j : ℕ in atTop, m ∣ j.factorial := eventually_atTop.2 ⟨m, fun _ => Nat.dvd_factorial h⟩
  filter_upwards [d 3 three_pos, d (2 * Units.torsionOrder k) (by omega), d (p ^ n * ((p ^ n) ^ (2 * (r + 1))).factorial) (by positivity),
    eventually_all.2 fun s => (tendsto_iff_norm_sub_tendsto_zero.1 (Rec.tendsto_pow_factorial (h s))).eventually_le_const hδ] with j a b c e
  exact ⟨Nat.le_of_dvd j.factorial_pos a, b, e, p ^ n, by positivity, by simpa [norm_p] using hn.le, c⟩

theorem near_mul {a b : ℂ_[p]} {δ : ℝ} (h : ‖a‖ = 1 ∧ ‖a ^ w - 1‖ ≤ δ) (k : ‖b‖ = 1 ∧ ‖b ^ w - 1‖ ≤ δ) :
    ‖a * b‖ = 1 ∧ ‖(a * b) ^ w - 1‖ ≤ δ := by
  rw [show (a * b) ^ w - 1 = a ^ w * (b ^ w - 1) + (a ^ w - 1) by ring]
  exact ⟨by simp [h.1, k.1], (norm_add_le_max _ _).trans (by simp [h, k])⟩

namespace Setup
variable (S : Setup X r V Mx)

def val (φ : K × UnitsAt V → ℂ) (w : ℕ) : ℂ_[p] := X.ι (hecke V S.σ φ w) / (∏ i, X.Ω (S.res i)) ^ w

def reg (s : ℤˣ) (g : Fin (r + 1) → UnitsAt V) : ℂ_[p] :=
  (s : ℤ) * X.ι (vol V / Units.torsionOrder K) * (Matrix.of fun i j => P.padicLogarithm (X.ι (S.σ j (g i).1))).det

end Setup

theorem exists_bound (X : Z.K.CMTypeData k p) (r : ℕ) (κ : ℂ) : ∃ B, ∀ {K : Type} [Field K] [NumberField K] [Algebra k K] {V Mx : Set (Pl K)},
    Setup X r V Mx → ‖X.ι (vol V / Units.torsionOrder K / κ)‖ ≤ B := by
  refine ⟨(((p : ℝ) ^ (2 * (r + 1))) ^ (2 * (r + 1))) ^ (2 * (r + 1)) / ‖(p : ℂ_[p])‖ ^ (2 * (r + 1)) / ‖X.ι κ‖, fun {K} _ _ _ V _ S => ?_⟩
  have a := norm_vol X.ι S.finite S.lt
  have b := norm_torsion K p
  rw [S.degree] at a b
  simp only [map_div₀, norm_div, map_natCast]
  refine div_le_div_of_nonneg_right (div_le_div₀ (by positivity) (a.trans ?_) (pow_pos (by simp [hp.out.ne_zero]) _) b) (norm_nonneg _)
  exact pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ (mod_cast hp.out.one_le))) (Nat.mul_le_mul_left _ S.ncard)

theorem level_int (o : Fin (r + 1) ≃ n × X.Φ) (ω : X.Φ → ℂ) (N0 : N ≠ 0) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K] [Algebra k K]
    {V Mx : Set (Pl K)} (S : Frame X r V Mx n) (u : Fin r → UnitsAt V), S.ω = ω → IsFund (fun j => (u j).1) →
    ∃ (E : (Fin r → UnitsAt V) → integralTestFunctions N V Mx →+ ℂ_[p]) (s : ℤˣ), (∀ g a, ‖E g a‖ ≤ C) ∧
      (∀ (g : Fin (r + 1) → UnitsAt V) a, ∑ i : Fin (r + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (g i • a - a) = a.1 (0, 1) * S.reg s g) ∧
      ∀ a : integralTestFunctions N V Mx, a.1 (0, 1) = 0 → (∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → pull g a.1 = a.1) → ∀ δ w, Far r ω δ w →
        ‖S.val (a.1 ·) w - E u a‖ ≤ C * δ := by
  obtain ⟨c, s, H⟩ := EisensteinKronecker.exists_cochain o
  obtain ⟨B, hB⟩ := Finite.exists_le fun s => p ^ (2 * (r + 1)) / ‖X.ι (ω s)‖
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (max (B * p ^ c) (‖X.Ω‖ * B * 2)) (Nat.one_lt_cast.2 hp.out.one_lt)
  rw [max_lt_iff] at hL
  obtain ⟨C, H⟩ := H L
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ : ℂ, κ ≠ 0 ∧ κ = denom p r L N ^ (r + 1) := ⟨_, pow_ne_zero _ (Nat.cast_ne_zero.2 (denom_ne N0)), rfl⟩
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ ((p ^ L) ^ (2 * (r + 1))).factorial = m := ⟨_, Nat.factorial_ne_zero _, rfl⟩
  obtain ⟨A, hA⟩ := exists_bound X r (κ * m ^ r)
  refine ⟨A * ((r + 1).factorial * B ^ (r + 1)) * C, ?_⟩
  rintro K _ _ _ V Mx S u rfl hu
  have := finiteIndex V (c := ((p ^ L : ℕ) : K)) (NeZero.ne _)
  have := (one V ((p ^ L : ℕ) : K)).fintypeQuotientOfFiniteIndex
  let I := S.input L N0 (c := c) (fun i a => le_trans (by grw [S.norm_v hB]) hL.1.le)
    fun i a => le_trans (by grw [norm_le_pi_norm X.Ω, S.norm_v hB]) hL.2.le
  obtain ⟨E, bd, cobd, -, val⟩ := H _ _ _ I
  rw [show I.m = m from hm] at cobd val
  replace hA := hA S.toSetup
  rw [← div_div] at hA
  have det : ‖X.ι (EisensteinKronecker.basisDeterminant o I.v)‖ ≤ (r + 1).factorial * B ^ (r + 1) := by
    rw [EisensteinKronecker.basisDeterminant, RingHom.map_det]
    exact (Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ_[p]) fun i j => S.norm_v hB i (o j)).trans (by simp)
  generalize X.ι (EisensteinKronecker.basisDeterminant o I.v) = Δ at *
  generalize hl : (vol V / Units.torsionOrder K / κ / m ^ r : ℂ) = l at hA
  obtain ⟨t, val⟩ := val u (S.isTorus hu m0)
  have le := mul_le_mul_of_nonneg_right (norm_mul_le_of_le hA det) ((norm_nonneg _).trans (bd u 0))
  generalize A * ((r + 1).factorial * B ^ (r + 1)) * C = C' at le
  have bd' (g a) : ‖X.ι l * Δ * ((t * m ^ r : ℤ) : ℂ_[p]) * E g a‖ ≤ C' :=
    (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (norm_intCast_le_one _ _)) (bd g a)).trans (by rwa [mul_one])
  refine ⟨fun g => (X.ι l * Δ * ((t * m ^ r : ℤ) : ℂ_[p])) • E g, t * s, bd', fun g a => ?_, fun a a0 inv δ w far => ?_⟩
  · have e1 : ∑ i, I.φ i I.one 0 = κ := by
      refine (Finset.mul_sum _ _ _).symm.trans ?_
      rw [← fourier_finset_sum S.finite _ fun i => test_periods (isTest_cut (isTest I.one) i) _, ← hκ, map_zero]
      have (y : UnitsAt V) : I.one.1 (0, y) = 1 := (I.one.2.2 y).trans I.at0_one
      simp only [cut, Finset.sum_ite_eq, Finset.mem_univ, if_true, this, Int.cast_one, fourier_one_zero, mul_one]
    have e2 : (Matrix.of fun i σ => P.padicLogarithm (X.ι (EisensteinKronecker.eig I.v (X.gl (I.ρ (g i ^ m))) σ))) =
        (m : ℂ_[p]) • Matrix.of fun i j => P.padicLogarithm (X.ι (S.σ j (g i).1)) := Matrix.ext fun i j =>
      (congrArg P.padicLogarithm ((congrArg X.ι (S.eig_eq ((g i).1 ^ m) j)).trans (by simp))).trans (padicLog_pow_of_norm_eq_one (S.norm_eq_one ((g i).2 _ (S.place_embedding_mem j))) m)
    simp only [AddMonoidHom.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    rw [smul_eq_mul, mul_right_comm _ Δ, mul_assoc _ Δ, cobd, e1, e2, Matrix.det_smul, Fintype.card_fin, Setup.reg, ← hl,
      map_div₀, map_div₀, map_pow, map_natCast, show I.at0 a = a.1 (0, 1) from rfl]
    have := (map_ne_zero X.ι).2 κ0
    have : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 m0
    push_cast; field_simp
  obtain ⟨M, M0, M1, M2⟩ := far.cong
  have δ0 := (norm_nonneg _).trans M1
  replace val := val a a0 (fun j => Subtype.ext (inv _ (hu.un j))) w δ far.three (even_iff_two_dvd.2 (dvd_of_mul_right_dvd far.dvd))
    (fun j => congr($(S.det_eq _) ^ w).trans (S.prod_pow ((GlobalUnits K).pow_mem (hu.un j) m) far.dvd))
    (le_trans (by simpa using norm_dvd (p := p) (Int.ofNat_dvd.2 (dvd_of_mul_right_dvd M2))) M1) fun i j => by
      refine congr(‖$(S.sum_y (i.out.1 : K)⁻¹ j) ^ w - 1‖).trans_le (near_mul ⟨S.ω_unit _, far.per _⟩ ?_).2
      generalize i.out = g
      exact ⟨by simp [S.norm_eq_one (g.2 _ (S.place_embedding_mem j))], le_trans
        (by simpa using S.dividesAt_iff_norm_le.1 (pow_mem (w := w) M0 (S.degree ▸ dvd_of_mul_left_dvd M2) g⁻¹) j) M1⟩
  have e : hecke V S.σ (a.1 ·) w / (∏ i, S.ω (S.res i)) ^ w = l * ∑ i, EisensteinKronecker.series X I.v (fun j => I.ρ (u j ^ m)) (I.φ i a) w := by
    rw [S.series_eq hu (q := p ^ L) m0 (by rw [S.degree, hm]) (isTest a) inv far.three far.dvd κ0, hl, hκ]; rfl
  generalize ∑ i, EisensteinKronecker.series X I.v (fun j => I.ρ (u j ^ m)) (I.φ i a) w = Z at e val
  obtain ⟨θ, ⟨θ1, θ2⟩, e⟩ : ∃ θ : ℂ_[p], (‖θ‖ = 1 ∧ ‖θ ^ w - 1‖ ≤ δ) ∧ S.val (a.1 ·) w = X.ι l * X.ι Z / θ ^ w := by
    refine ⟨∏ i, X.Ω (S.res i) / X.ι (S.ω (S.res i)), Finset.prod_induction _ (fun θ : ℂ_[p] => ‖θ‖ = 1 ∧ ‖θ ^ w - 1‖ ≤ δ)
      (fun _ _ => near_mul) (by simp [δ0]) fun _ _ => ⟨S.ω_unit _, far.per _⟩, ?_⟩
    rw [← map_mul, ← e, Finset.prod_div_distrib, div_pow, map_div₀, map_pow, map_prod, div_div_div_cancel_right₀, Setup.val]
    simp [Finset.prod_eq_zero_iff, S.ω_ne]
  rw [e, div_sub' (pow_ne_zero _ (norm_pos_iff.1 (θ1 ▸ one_pos))), norm_div, norm_pow, θ1, one_pow, div_one]
  rw [norm_sub_rev] at θ2
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_max _ _).trans (max_le
    ((norm_mul_le_of_le (le_refl ‖X.ι l‖) val).trans ?_) (norm_mul_le_of_le (bd' u a) θ2)))
  · simp only [AddMonoidHom.smul_apply, smul_eq_mul]; push_cast; ring
  · simpa only [norm_mul, mul_assoc] using mul_le_mul_of_nonneg_right le δ0

def ind {F : Type} [Field F] {φ : K × UnitsAt V → F} (h : IsTest V Mx N φ) {b : F} (e : ∀ y, φ (0, y) = b) (c : F) : integralTestFunctions N V Mx :=
  ⟨_, (periodicBoundedSupport_of_isTest h).map (isVal c) (isVal_zero c), by simp [e]⟩

theorem exists_proj : ∃ P : (K × UnitsAt V → ℂ_[p]) →ₗ[ℂ_[p]] K × UnitsAt V → ℂ_[p], ∀ φ, (∀ y, P φ (0, y) = φ (0, 1)) ∧
    ((∀ y, φ (0, y) = φ (0, 1)) → P φ = φ) ∧ (IsTest V Mx N φ → IsTest V Mx N (P φ)) ∧ ∀ R, (∀ z, ‖φ z‖ ≤ R) → ∀ z, ‖P φ z‖ ≤ R := by
  refine ⟨⟨⟨fun φ z => φ z + KoszulCochains.box Vᶜ 0 z.1 * (φ (0, 1) + -φ (0, z.2)), fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp; ring⟩,
    fun φ => ⟨by simp [KoszulCochains.box, KoszulCochains.IsBoundedByDivisor], fun h => funext fun z => by simp [h z.2], fun h => ?_, fun R h z => ?_⟩⟩
  · have b := KoszulCochains.isPeriodicBoundedSupport_box (Cn := V) (Mx := Mx) (N := N) (Λ := ℂ_[p]) le_rfl 0
    obtain ⟨a, ha⟩ := (periodicBoundedSupport_of_isTest h).sm
    have : KoszulCochains.IsCongruencePeriodic V Mx N fun z => φ (0, z.2) := ⟨a, fun w r => ha ((0, w.1.2), 0, w.2.2) ⟨by simp [KoszulCochains.IsBoundedByDivisor], r.2⟩⟩
    exact ((periodicBoundedSupport_of_isTest h).map₂ (φ' := fun z => KoszulCochains.box Vᶜ 0 z.1 * (φ (0, 1) + -φ (0, z.2)))
      ⟨(b.sm.and this).mono fun _ h => congrArg₂ (fun a b => a * (φ (0, 1) + -b)) h.1 h.2, b.bdd.imp fun _ h z k => h z (left_ne_zero_of_mul k)⟩
      (· + ·) (add_zero _)).isTest le_rfl
  · exact (norm_add_le_max _ _).trans (max_le (h z) ((norm_mul_le_of_le (r₁ := 1) (by unfold KoszulCochains.box; split_ifs <;> simp)
      (norm_add_le_max _ _)).trans (by simp [h])))

structure IsLevel (S : Setup X r V Mx) (ω : X.Φ → ℂ) (N : ℕ) (C : ℝ) (u : Fin r → UnitsAt V)
    (E : (Fin r → UnitsAt V) → (K × UnitsAt V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  bound : ∀ g φ, IsTest V Mx N φ → ∀ R, (∀ z, ‖φ z‖ ≤ R) → ‖E g φ‖ ≤ C * R
  cobd : ∃ s, ∀ (g : Fin (r + 1) → UnitsAt V) φ c, IsTest V Mx N φ → (∀ y, φ (0, y) = c) →
    ∑ i : Fin (r + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (pull (g i) φ - φ) = c * S.reg s g
  val : ∀ φ, IsTest V Mx N φ → (∀ y, φ (0, y) = 0) → (∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → pull g φ = φ) → ∀ R, (∀ z, ‖X.ι (φ z)‖ ≤ R) →
    ∀ δ w, Far r ω δ w → ‖S.val φ w - E u (X.ι ∘ φ)‖ ≤ R * C * δ

theorem level (r) {ω : X.Φ → ℂ} (hω : ∀ s, ‖X.Ω s / X.ι (ω s)‖ = 1) (N) (N0 : N ≠ 0) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K]
    [Algebra k K] {V Mx : Set (Pl K)} (S : Setup X r V Mx) (u : Fin r → UnitsAt V), IsFund (fun j => (u j).1) → ∃ E, IsLevel S ω N C u E := by
  by_cases h : ∃ n, r + 1 = n * X.Φ.card
  swap; · exact ⟨0, fun S => absurd ⟨_, S.card⟩ h⟩
  obtain ⟨n, hn⟩ := h
  obtain ⟨C, H⟩ := level_int (r := r) (n := Fin n) (Fintype.equivOfCardEq (by simpa using hn)) ω N0
  refine ⟨C, fun {K} _ _ _ V Mx S u hu => ?_⟩
  obtain ⟨b, b1, b2⟩ := S.exists_basis (n := Fin n) ((Fintype.card_fin n).trans
    (mul_right_cancel₀ (right_ne_zero_of_mul (hn.symm.trans_ne r.succ_ne_zero)) (hn.symm.trans S.card)))
  obtain ⟨E, s, bd, cobd, val⟩ := H ⟨S, b, b1, b2, ω, hω⟩ u rfl hu
  have sum {F : Type} {φ : K × UnitsAt V → F} (h : (Set.range φ).Finite) {f : F → ℂ_[p]} {R} (k : ∀ z, ‖f (φ z)‖ ≤ R) :
      ‖∑ c ∈ h.toFinset, f c‖ ≤ R :=
    norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (k 1)) fun c m => (h.mem_toFinset.1 m).elim fun z e => e ▸ k z
  have (g : Fin r → UnitsAt V) : ∃ L : (K × UnitsAt V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ a : integralTestFunctions N V Mx, L (a.1 ·) = E g a) ∧
      ∀ φ, IsTest V Mx N φ → ∀ R, (∀ z, ‖φ z‖ ≤ R) → ‖L φ‖ ≤ C * R := by
    obtain ⟨L, hL⟩ := exists_linear (E g)
    choose P p0 p1 p2 p3 using exists_proj (p := p) (V := V) (Mx := Mx) (N := N)
    refine ⟨L ∘ₗ P, fun a => (congrArg L (p1 (a.1 ·) fun y => congrArg Int.cast (a.2.2 y))).trans (hL a), fun φ h R b => ?_⟩
    rw [mul_comm]
    exact congr(‖$(apply_eq_sum (.id _) L (finite_range (p2 φ h)))‖).trans_le (sum _ fun z =>
      norm_mul_le_of_le (p3 φ R b z) (congr(‖$(hL (ind (p2 φ h) (p0 φ) (P φ z)))‖).trans_le (bd _ _)))
  choose L hL bd using this
  refine ⟨L, bd, ⟨s, fun g φ c h e => ?_⟩, fun φ h e inv R b δ w far => ?_⟩
  · obtain ⟨D, hD⟩ : ∃ D : (K × UnitsAt V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ φ,
        D φ = ∑ i : Fin (r + 1), (-1) ^ i.1 * L (g ∘ i.succAbove) (pull (g i) φ - φ) :=
      ⟨∑ i : Fin (r + 1), (-1 : ℂ_[p]) ^ i.1 • L (g ∘ i.succAbove) ∘ₗ (LinearMap.funLeft _ _ (pull (g i) id) - .id), LinearMap.sum_apply _ _⟩
    rw [← hD, ← e 1, ← sum_isVal (finite_range h), Finset.sum_mul]
    refine (apply_eq_sum (.id _) D (finite_range h)).trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [mul_assoc, hD]
    refine congrArg (x * ·) (.trans (Finset.sum_congr rfl fun i _ => ?_) (cobd g (ind h e x)))
    rw [← hL]; congr 2; exact funext fun _ => (Int.cast_sub _ _).symm
  rw [Setup.val, S.hecke_sum h far.three, apply_eq_sum _ _ (finite_range h), map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine sum _ fun z => ?_
  have := val (ind h e (φ z)) (by simp [ind, e]) (fun g hg => congrArg (isVal (φ z) ∘ ·) (inv g hg)) δ w far
  rw [← hL] at this
  rw [map_mul, mul_div_assoc, ← mul_sub, mul_assoc]
  exact norm_mul_le_of_le (b z) this

namespace IsLevel
variable {S : Setup X r V Mx} {ω : X.Φ → ℂ} {C C' : ℝ} {N' : ℕ} {u : Fin r → UnitsAt V}
  {E E' : (Fin r → UnitsAt V) → (K × UnitsAt V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem tendsto (H : IsLevel S ω N C u E) (hω : ∀ s, ‖X.Ω s / X.ι (ω s)‖ = 1) (h : IsTest V Mx N φ) (e : ∀ y, φ (0, y) = 0)
    (inv : ∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → pull g φ = φ) : Tendsto (fun j : ℕ => S.val φ j.factorial) atTop (𝓝 (E u (X.ι ∘ φ))) := by
  obtain ⟨R, hR⟩ := ((finite_range h).image X.ι).isBounded.exists_norm_le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε (R * C)
  filter_upwards [eventually_far r hω δ0] with j far
  rw [dist_eq_norm]
  exact (H.val φ h e inv R (fun z => hR _ ⟨_, ⟨z, rfl⟩, rfl⟩) _ _ far).trans_lt lt

theorem unique (H : IsLevel S ω N C u E) (H' : IsLevel S ω N' C' u E') (hω : ∀ s, ‖X.Ω s / X.ι (ω s)‖ = 1) {φ} (h : IsTest V Mx N φ)
    (h' : IsTest V Mx N' φ) (e : ∀ y, φ (0, y) = 0) (inv : ∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → pull g φ = φ) : E u φ = E' u φ := by
  change E u (RingHom.id _ ∘ φ) = E' u (RingHom.id _ ∘ φ)
  simp only [apply_eq_sum _ _ (finite_range h)]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  have {N C E} (H : IsLevel S ω N C u E) (h : IsTest V Mx N φ) := H.tendsto hω (test_map h (fun x => (isVal c x : ℂ)) (by simp))
    (by simp [e]) fun g hg => congrArg (fun φ z => (isVal c (φ z) : ℂ)) (inv g hg)
  simpa [Function.comp_def] using tendsto_nhds_unique (this H h) (this H' h')

end IsLevel
end ArtinSoluble.C.Zeta.MixedLevelCochains
