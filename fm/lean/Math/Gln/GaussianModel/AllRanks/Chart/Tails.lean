import Gln.GaussianModel.AllRanks.Chart.Decay.Dual
import Gln.GaussianModel.AllRanks.Chart.Linear
import Gln.GaussianModel.AllRanks.Chart.TestFunctions
import Gln.GaussianModel.AllRanks.Limit.Units

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Limit AtomicBall Ample
open scoped SchwartzMap

variable {n : ℕ} {P ι κ : Type} [Places n P] {R T r : ι → ℝ} {ψ θ : ι → Test (Fin n) ℝ} {S : ι → Set P} {u : ι → P → ℝ}
  {M : ι → ℕ} [∀ i, NeZero (M i)] {k : ι → ℤ}

namespace Tube

variable (R T ψ S u) in
def HasRapidDecayBound : Prop := ∃ C : ℕ, ∀ K : ℕ, ∃ l, ∃ A > 0, ∀ i, ∀ p ∈ S i, T i ^ K * |u i p| ≤ A * big (R i) ^ C * (ψ i).seminorm l * majorant p

theorem HasRapidDecayBound.negligibleOn (h : HasRapidDecayBound R T ψ S u) {X b : ι → ℝ} (hR : Bounded X R) (hT : Bounded T X) (two : ∀ i, 2 ≤ T i) (hb : Bounded X b)
    (hψ : ∀ l, ∃ A, ∀ i, (ψ i).seminorm l ≤ A * b i) : NegligibleOn X S u := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, hD⟩ := (((hR.big.pow C).mul hb.abs).trans hT).exists_le
  refine NegligibleOn.trans (.of_pow fun K => ?_) hT
  obtain ⟨l, A, o, h⟩ := h (D + K)
  obtain ⟨B, hB⟩ := hψ l
  refine ⟨A * |B|, fun i p m => ?_⟩
  have t := two i
  have w := majorant_pos p
  have z := big_pos (R i)
  rw [big_eq t, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T i ^ D)
  calc _ = T i ^ (D + K) * |u i p| := by rw [pow_add, mul_assoc]; rfl
    _ ≤ A * big (R i) ^ C * (|B| * |b i|) * majorant p := (h i p m).trans (by grw [hB, ← abs_mul, ← le_abs_self])
    _ = big (R i) ^ C * |b i| * (A * |B| * majorant p) := by ring
    _ ≤ _ := by grw [hD i, big_eq t]

theorem fits_sym {M : ℕ} [NeZero M] {ψ : Test (Fin n) ℝ} (l : ψ.level ∣ M) : (Window.sym M).Fits ψ := Window.fits_of_level l l

theorem bounded_sym (h : Bounded R fun i => (M i : ℝ)) : Bounded R fun i => ((Window.sym (M i)).size : ℝ) := (h.pow 2).congr (by simp)

theorem bounded_of_sym (h : Bounded R fun i => ((Window.sym (M i)).size : ℝ)) : Bounded R fun i => (M i : ℝ) :=
  h.of_nonneg (fun _ => by positivity) fun _ => HodgeSignConclusion.le_size_sym

variable (P) in
theorem exists_half_le (hM : Bounded R fun i => (M i : ℝ)) (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (hr : Bounded R r) :
    ∃ l, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i (p : P) (θ : Test (Fin n) ℝ), θ.level ∣ M i →
      chain p ∈ Omega (.sym (M i)) (r i) ∨ (chain p).mirror ∈ Omega (.sym (M i)) (r i) →
      |half (exactCut (.sym (M i)) (k i) 0) θ (chain p)| ≤ b i * θ.seminorm l * majorant p := by
  have key (P : Type) [Places n P] {k : ι → ℤ} (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) : ∃ l C : ℕ, ∀ i (p : P) (θ : Test (Fin n) ℝ), θ.level ∣ M i →
      chain p ∈ Omega (.sym (M i)) (r i) → |half (exactCut (.sym (M i)) (k i) 0) θ (chain p)| ≤ big (R i) ^ C * θ.seminorm l * majorant p := by
    obtain ⟨l, b, a, h⟩ := (basic_basicCut (a := fun _ => 0) (bounded_sym hM) (hr.max hk) hk (.const _)).tameLE_half P 0
    obtain ⟨C, hC⟩ := ((Bounded.const 2).mul a).exists_le
    refine ⟨l, C, fun i p θ d m => ?_⟩
    have w := majorant_pos p
    have z := θ.seminorm_nonneg l
    grw [← (inReach_of_le (le_max_right (r i) _)).half_eq (Omega_mono ((le_max_left ..).trans le_reach) m), ← hC, mul_assoc 2]
    exact (h i θ (fits_sym d)).sizeLE p
  obtain ⟨l, C, h⟩ := key P hk
  obtain ⟨l', C', h'⟩ := key (Mirrored P) (k := fun i => -k i) (by simpa)
  obtain ⟨L, A, o, g⟩ := Test.gauge_mirror_le (Fin n) (l' + order P)
  refine ⟨l + L, _, (Bounded.self.big.pow C).max (((Bounded.const 1).add (Bounded.self.big.pow C')).mul ((Bounded.const A).mul (hM.pow L))), fun i p θ d m => ?_⟩
  have w := majorant_pos p
  have z := θ.seminorm_nonneg (l + L)
  have y := big_pos (R i)
  rcases m with m | m
  · grw [h i p θ d m, ← le_max_left, θ.seminorm_mono (l.le_add_right L)]
  have e := HodgeSignConclusion.half_mirror (HodgeSignConclusion.inTube_of_omega m) (k i) d
  rw [Chain.mirror_mirror] at e
  rw [← chain_mirrored] at e m
  have w' := majorant_pos (mirrored p)
  have v := (g θ).trans (mul_le_mul_of_nonneg_left (Test.gauge_le d (NeZero.ne _) (θ.seminorm_mono (L.le_add_left l))) o.le)
  grw [e, abs_sub, abs_G_le, show order (Mirrored P) = order P from rfl, h' i _ _ (θ.level_mirror_dvd.trans d) m, Test.seminorm_le_gauge _ l', Test.gauge_mono _ (l'.le_add_right (order P)),
    Test.gauge_mono _ ((order P).le_add_left l'), v, majorant_mirrored, ← le_max_right]
  apply le_of_eq; ring

variable (P) in
theorem exists_others_le' (hM : Bounded R fun i => (M i : ℝ)) (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (hr : Bounded R r) :
    ∃ l, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i (p : P) (θ : Test (Fin n) ℝ), θ.level ∣ M i → θ.slice 0 0 = 0 → (chain p).InTube →
      chain p ∈ Omega (.sym (M i)) (r i) ∨ (chain p).mirror ∈ Omega (.sym (M i)) (r i) →
      |half (exactCut (.sym (M i)) (k i) 0) θ (chain p) - hodge (exactCut (.sym (M i)) (k i) 0) (θ.slice 0) (chain p)| ≤ b i * θ.seminorm l * majorant p := by
  obtain ⟨l, b, hb, h₁⟩ := exists_half_le P hM hk hr
  obtain ⟨l', A, h₂⟩ := HodgeSignConclusion.hodge_sub_le n
  obtain ⟨Z, hZ⟩ := (tame_z (P := P)).exists_size
  refine ⟨l + l', _, hb.abs.add (.const (|A| * (4 * Z))), fun i p θ d o tube near => ?_⟩
  have a := h₂ (HodgeSignConclusion.cut_exact n (.sym (M i)) (k i)) tube (θ.slice 0) (Entry.round _ 1) (Entry.isBump_round one_pos).zero
  simp only [o, zero_mul, sub_zero, neg_zero, zero_smul, add_zero] at a
  have := θ.seminorm_nonneg l
  have := θ.seminorm_nonneg (l + l')
  have := Schwartz.size_nonneg l' (θ.slice 0)
  have := majorant_pos p
  have := (chain p).z_nonneg
  grw [abs_sub, h₁ i p _ d near, a]
  calc _ ≤ |b i| * θ.seminorm (l + l') * majorant p + |A| * θ.seminorm (l + l') * (4 * (Z * majorant p)) := by
        gcongr ?_ * ?_ * _ + ?_ * ?_ * (4 * ?_)
        exacts [le_abs_self _, Test.seminorm_mono _ (by omega), le_abs_self _, (Test.size_le_seminorm ..).trans (Test.seminorm_mono _ (by omega)), le_of_abs_le (hZ p)]
    _ = _ := by ring

theorem others_split {M : ℕ} [NeZero M] {p : P} {ψ θ : Test (Fin n) ℝ} (tube : (chain p).InTube) (l : ψ.level ∣ M) (d : θ.level ∣ M) (k) :
    half (exactCut (.sym M) k 0) ψ (chain p) - hodge (exactCut (.sym M) k 0) (ψ.slice 0) (chain p) =
      (chain p).total (.sym M) (fun B => exactCut (.sym M) k 0 B * B.mass θ - exactCut (.sym M) k 0 B * B.zeroMass (θ.slice 0)) +
        (half (exactCut (.sym M) k 0) (ψ - θ) (chain p) - hodge (exactCut (.sym M) k 0) ((ψ - θ).slice 0) (chain p)) := by
  have d' := Test.level_sub_dvd l d
  have c {θ : Test (Fin n) ℝ} (d : θ.level ∣ M) := converges_exact tube k 0 (fits_sym d)
  have c' := converges_exact_hodge tube (.sym M) k 0
  have e₁ := half_add (fits_sym d) (fits_sym d') (c d) (c d')
  have e₂ := hodge_add (c' (θ.slice 0)) (c' ((ψ - θ).slice 0))
  rw [← Test.slice_add] at e₂
  rw [add_sub_cancel] at e₁ e₂
  rw [e₁, e₂, (total_sub (c d) (c' _)).2, add_sub_add_comm]; rfl

theorem pow_mul_exp_le {T : ℝ} (o : 0 ≤ T) (K : ℕ) : T ^ K * Real.exp (-T / 4) ≤ 4 ^ K * K.factorial := by
  have := Real.pow_div_factorial_le_exp (T / 4) (by linarith) K
  rwa [div_pow, div_div, div_le_comm₀ (by positivity) (by positivity), div_eq_mul_inv, ← Real.exp_neg, ← neg_div] at this

theorem level_of_mul {M : ℕ} [NeZero M] {ψ θ : Test (Fin n) ℝ} {β : Euc (Fin n) → ℝ} (l : ψ.level ∣ M) (e : ∀ x, θ x = β (𝔸.real x) * ψ x) : θ.level ∣ M :=
  have h := Test.hasLevel_iff.2 ⟨NeZero.ne M, l⟩
  Test.HasLevel.dvd ⟨NeZero.ne M, fun {x} z => h.support (right_ne_zero_of_mul ((e x).symm.trans_ne z)), fun a b => by rw [e, e, a, h.periodic a b]⟩

theorem fades_half (hM : Bounded R fun i => (M i : ℝ)) (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (hr : Bounded R r)
    (lev : ∀ i, (ψ i).level ∣ M i) (two : ∀ i, 2 ≤ T i)
    (near : ∀ i, ∀ p ∈ S i, chain p ∈ Omega (.sym (M i)) (r i) ∨ (chain p).mirror ∈ Omega (.sym (M i)) (r i))
    (h : ∀ i, ∀ p ∈ S i, ∀ t ∈ (chain p).times (M i), exactCut (.sym (M i)) (k i) 0 ((chain p).ball _ t) ≠ 0 →
      ((chain p).ball (.sym (M i)) t).Spaced (r i) ∧ Misses ((chain p).ball (.sym (M i)) t) (T i) (ψ i)) :
    HasRapidDecayBound R T ψ S fun i p => half (exactCut (.sym (M i)) (k i) 0) (ψ i) (chain p) - hodge (exactCut (.sym (M i)) (k i) 0) ((ψ i).slice 0) (chain p) := by
  obtain ⟨l, b, hb, h₁⟩ := exists_others_le' P hM hk hr
  obtain ⟨C, h₃⟩ := exists_total_le n
  obtain ⟨Z, hZ⟩ := (tame_z (P := P)).exists_size
  obtain ⟨D, hD⟩ := (hb.max (((hr.max (bounded_sym hM)).big.pow C).mul (.const (2 * Z)))).exists_le
  refine ⟨D, fun K => ?_⟩
  obtain ⟨B, B0, cut⟩ := exists_truncation (Fin n) l (2 * K)
  refine ⟨l + 2 * K, 4 ^ K * K.factorial + 2 ^ K * B, by positivity, fun i p m => ?_⟩
  have t := two i
  have w := majorant_pos p
  obtain ⟨θ, β, e, one, le, supp, small⟩ := cut (ψ i) √(T i / 2) (Real.one_le_sqrt.2 (by linarith))
  rw [pow_mul, Real.sq_sqrt (by linarith), div_pow, div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at small
  have d := level_of_mul (lev i) e
  have tube : (chain p).InTube := (near i p m).elim HodgeSignConclusion.inTube_of_omega fun h => by simpa using HodgeSignConclusion.inTube_of_omega h
  have zle : (chain p).z ≤ Z * majorant p := le_of_abs_le (hZ p)
  have Z0 := nonneg_of_mul_nonneg_left ((chain p).z_nonneg.trans zle) w
  have s := (ψ i).seminorm_nonneg (l + 2 * K)
  have s' := (ψ i - θ).seminorm_nonneg l
  have y := big_pos (max (r i) (Window.sym (M i)).size)
  have y' := big_pos (R i)
  have main := h₃ (N := .sym (M i)) (c := chain p) (χ := exactCut (.sym (M i)) (k i) 0) (ψ := θ) (K := (ψ i).seminorm (l + 2 * K)) (le_max_right (r i) _)
    (one_le_two.trans t) (fun B => (abs_of_nonneg (exactCut_nonneg (k i) 0 B)).trans_le (exactCut_le_one ..))
    (fun t a b => ⟨(h i p m t a b).1.mono (le_max_left ..), (h i p m t a b).2.mono le_rfl fun x z => by rw [e, z, mul_zero]⟩)
    (fun x => by rw [e, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (le _)).trans ((ψ i).norm_le_seminorm _ x))
    fun x z => (le_div_iff₀' two_pos).1 ((Real.le_sqrt (norm_nonneg _) (by positivity)).1 (supp _ (left_ne_zero_of_mul ((e x).symm.trans_ne z))))
  have rest := h₁ i p _ (Test.level_sub_dvd (lev i) d) (by simp [e, one]) tube (near i p m)
  dsimp only
  grw [others_split tube (lev i) d, abs_add_le, main, rest, zle, le_of_max_le_left (hD i)]
  calc _ = T i ^ K * Real.exp (-T i / 4) * (big (max (r i) (Window.sym (M i)).size) ^ C * (2 * Z)) * (ψ i).seminorm (l + 2 * K) * majorant p +
        big (R i) ^ D * (T i ^ K * (ψ i - θ).seminorm l) * majorant p := by ring
    _ ≤ _ := by grw [pow_mul_exp_le (zero_le_two.trans t), small, le_of_max_le_right (hD i)]; apply le_of_eq; ring

end Tube

namespace Chart.IsBounded

variable (P) {U : ∀ i, Chart n (.sym (M i))} (h : IsBounded R U) (clean : ∀ i, (U i).datum.Clean) (large : ∀ i, 2 ≤ T i)

include h clean large

theorem fades_half (A : ∀ i, (U i).Adapted (k i)) (lev : ∀ i, (ψ i).level ∣ M i) (m : ∀ i, (U i).Misses (8 * T i) (ψ i)) :
    HasRapidDecayBound R T ψ (fun i => {p : P | chain p ∈ (U i).patch}) fun i p =>
      half (exactCut (.sym (M i)) (k i) 0) (ψ i) (chain p) - hodge (exactCut (.sym (M i)) (k i) 0) ((ψ i).slice 0) (chain p) := by
  refine Tube.fades_half (bounded_of_sym h.size) (h.adapted A) ((Bounded.const 4).mul ((Bounded.const 2).mul h.height)) lev large
    (fun i p e => .inl (Omega_mono (by linarith [(U i).box.one_le]) ((U i).patch_subset e))) fun i p ⟨t₀, x, e⟩ t a z => ?_
  have b := lt_of_not_ge (mt Tube.stepAt_eq_zero (exactCut_zero _ _ ▸ z))
  have := Tube.Misses.near (e.ball.symm ▸ (m i).ball (clean i) e.mem) e.heightLE.shapeLE e.time a (by linarith [large i])
    (by rw [e.ball]; linarith [(A i).lower, (density_near e.mem).2, (U i).density_pos])
  exact ⟨this.1, this.2.mono (by linarith) fun _ => id⟩

theorem fades_dual (A : ∀ i, (U i).Adapted (k i)) (lev : ∀ i, (θ i).level ∣ M i) (m : ∀ i, (U i).DualMisses (8 * T i) (θ i)) :
    HasRapidDecayBound R T θ (fun i => {p : P | chain p ∈ (U i).patch}) fun i p =>
      (chain p).G (θ i).mirror - half (exactCut (.sym (M i)) (k i) 0) (θ i).mirror (chain p) - hodge' (.sym (M i)) (k i) ((θ i).slice 0) (chain p) := by
  refine (Tube.fades_half (S := fun i => {p : Mirrored P | (chain p).mirror ∈ (U i).patch}) (k := fun i => -k i) (bounded_of_sym h.size) (by simpa using h.adapted A)
    ((Bounded.const 4).mul ((Bounded.const 2).mul h.height)) lev large
    (fun i p e => .inr (Omega_mono (by linarith [(U i).box.one_le]) ((U i).patch_subset e))) fun i p e t a z => ?_).imp fun C f K => (f K).imp fun l ⟨B, o, f⟩ => ?_
  · obtain ⟨t₀, a₀, x, w, d⟩ := exists_isDual (clean i) e
    have b := lt_of_not_ge (mt Tube.stepAt_eq_zero (exactCut_zero _ _ ▸ z))
    refine ((d.misses w (m i)).near (d.shapeLE w) a₀ a (by linarith [large i]) (b.trans ?_)).imp_right (Tube.Misses.mono · (by linarith) fun _ => id)
    rw [eq_inv_of_mul_eq_one_left (d.density (clean i) (Box.proper w)), _root_.zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_lt_div_iff₀ (by positivity) (AtomicBall.density_pos (by simp))]
    linarith [(A i).upper, (density_near w).1, (U i).density_pos]
  refine ⟨B, o, fun i p e => ?_⟩
  have := f i (mirrored p) (by simpa)
  simpa only [chain_mirrored, majorant_mirrored, hodge', HodgeSignConclusion.half_mirror (inTube e) _ (lev i), neg_neg] using this

end Chart.IsBounded

end Grand
