import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.ReducedDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {W : X.ValuationRings} {z : X.Ω} {H : Subgroup X.Au}
theorem not_inv_mem_norm_le_one_iff (k : IsPlaceTrivialOnConstants ℚ_[p] W) (n : z ≠ 0) : ¬ (z⁻¹ ∈ W ∧ ‖X.ev W z⁻¹‖ ≤ 1) ↔ z ∈ W ∧ ‖X.ev W z‖ < 1 := by
  refine ⟨fun h => ?_, fun ⟨a, b⟩ ⟨c, d⟩ => ?_⟩
  · by_cases c : z⁻¹ ∈ W
    · have l := not_le.1 fun d => h ⟨c, d⟩
      have := inv_mem_and_ev_inv k c (norm_pos_iff.1 (one_pos.trans l))
      rw [inv_inv] at this
      exact ⟨this.1, by rw [this.2, norm_inv]; exact inv_lt_one_of_one_lt₀ l⟩
    · have := inv_mem_and_ev_inv_eq_zero_of_notMem k c
      rw [inv_inv] at this
      exact ⟨this.1, by simp [this.2]⟩
  · have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) b d
    rw [← norm_mul, ← place_ev_mul k a c, mul_inv_cancel₀ n, placeValue_one k, norm_one] at this
    exact this.false
theorem exists_valuationSubring_of_ultrafilter (𝒰 : Ultrafilter X.ValuationRings) (pl : ∀ᶠ W in (𝒰 : Filter X.ValuationRings), IsPlaceTrivialOnConstants ℚ_[p] W) : ∃ Z : X.ValuationRings, ∀ z, (z ∈ Z ↔ ∀ᶠ W in (𝒰 : Filter X.ValuationRings), z ∈ W ∧ ‖X.ev W z‖ ≤ 1) ∧ (Z.valuation z < 1 ↔ ∀ᶠ W in (𝒰 : Filter X.ValuationRings), z ∈ W ∧ ‖X.ev W z‖ < 1) := by
  have o : ∀ᶠ W in (𝒰 : Filter X.ValuationRings), (0 : X.Ω) ∈ W ∧ ‖X.ev W 0‖ < 1 := pl.mono fun W k => ⟨zero_mem _, by simp [place_ev_zero k]⟩
  have e {z} (n : z ≠ 0) : (¬ ∀ᶠ W in (𝒰 : Filter X.ValuationRings), z⁻¹ ∈ W ∧ ‖X.ev W z⁻¹‖ ≤ 1) ↔ ∀ᶠ W in (𝒰 : Filter X.ValuationRings), z ∈ W ∧ ‖X.ev W z‖ < 1 := by
    rw [← Ultrafilter.eventually_not]; exact eventually_congr (pl.mono fun W k => not_inv_mem_norm_le_one_iff k n)
  let Z : X.ValuationRings :=
    { carrier := {z | ∀ᶠ W in (𝒰 : Filter X.ValuationRings), z ∈ W ∧ ‖X.ev W z‖ ≤ 1}
      one_mem' := pl.mono fun W k => ⟨one_mem _, by simp [placeValue_one k]⟩
      zero_mem' := o.mono fun W k => ⟨k.1, k.2.le⟩
      mul_mem' := fun a b => by
        filter_upwards [pl, a, b] with W k a b using ⟨mul_mem a.1 b.1, place_ev_mul k a.1 b.1 ▸ (unitBallSubring₃ p).mul_mem a.2 b.2⟩
      add_mem' := fun a b => by
        filter_upwards [pl, a, b] with W k a b using ⟨add_mem a.1 b.1, place_ev_add k a.1 b.1 ▸ (unitBallSubring₃ p).add_mem a.2 b.2⟩
      neg_mem' := fun a => by
        filter_upwards [pl, a] with W k a using ⟨neg_mem a.1, place_ev_neg k a.1 ▸ (unitBallSubring₃ p).neg_mem a.2⟩
      mem_or_inv_mem' := fun z => or_iff_not_imp_right.2 fun h => ((em (z = 0)).elim (· ▸ o) fun n => (e n).1 h).mono fun W k => ⟨k.1, k.2.le⟩ }
  refine ⟨Z, fun z => ⟨Iff.rfl, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.trans ?_⟩⟩
  by_cases n : z = 0
  · exact iff_of_true (.inl n) (n ▸ o)
  · exact (or_iff_right n).trans (e n)
theorem finite_zeros_of_ne_zero {g : Rb p} (g0 : g ≠ 0) : {x | a0_ev x g = 0}.Finite := by
  obtain ⟨F, f, e⟩ := a1_fac (Ideal.span {g}) (by simpa)
  refine F.support.finite_toSet.subset fun x m => Finsupp.mem_support_iff.2 fun n : F x = 0 => ?_
  have := (s2_le f g0 e 1).2 ((pow_one (a0_m x)).symm ▸ (a1_ker x).ge m)
  omega
theorem gaussValuation_key (h : VertexSubgroupData A U v χ r H) (j : ∀ s ∈ U.J, s z = z) : ∃ (B : Set (PrimeFieldAlgClosure p)) (M : ℝ) (φ : QuadraticArtinSchreierPoint p → PrimeFieldAlgClosure p), B.Finite ∧ ∀ W x, v.R r W x → x.1.1 ∉ B → z ∈ W ∧ ‖X.ev W z‖ = M ∧ (M ≤ 1 → r (X.ev W z) = φ x) := by
  by_cases z0 : z = 0
  · exact ⟨∅, 0, fun _ => r 0, Set.finite_empty, fun W x k _ => by simp [z0, place_ev_zero k.1.1.1]⟩
  obtain ⟨y, t, i, k⟩ := h.kl j ⊥ Ideal.isPrime_bot fun W x _ _ => .inl fun e => (sub_algebraMap_mem_pow_one_not_mem_pow_two x).2 (bot_le (a := a0_m x ^ 2) e)
  have y0 : y.1 ≠ 0 := fun e => (h.t0 t i).elim fun W k => by simpa [e, place_ev_zero k.1.1.1] using k.2
  obtain ⟨-, c, g, m, g0, -⟩ := h.me (mul_ne_zero y0 z0) (fun s a => by rw [map_mul, t.1 s a, j s a]) k
  have c0 : c ≠ 0 := fun z => (h.t0 m g0).elim fun W k => by simpa [z, place_ev_zero k.1.1.1] using k.2
  refine ⟨_, ‖c⁻¹‖, fun x => r c⁻¹ * a0_ev x g / a0_ev x y.2, ((finite_zeros_of_ne_zero g0).union (finite_zeros_of_ne_zero i)).image (·.1.1), fun W x R n => ?_⟩
  have u {w g} (m : (w, g) ∈ h.T) (n : a0_ev x g ≠ 0) : ‖X.ev W w‖ = 1 := by
    obtain ⟨-, a, c⟩ := m.2 W x R
    exact a.eq_of_not_lt fun l => n (c.symm.trans ((h.rd.2.1 _ _ a a).2.2.2 l))
  have n1 : a0_ev x y.2 ≠ 0 := fun e => n ⟨x, .inr e, rfl⟩
  have u1 := u t n1
  have u2 := u m fun e => n ⟨x, .inl e, rfl⟩
  have a := t.2 W x R
  have zW : z ∈ W := mul_div_cancel_left₀ z y0 ▸ (div_mem_and_ev_div R.1.1.1 (k W R.1) a.1 (by simp [← norm_pos_iff, u1])).1
  have e : X.ev W y.1 * X.ev W z = c⁻¹ * X.ev W (X.c c * (y.1 * z)) := by rw [place_ev_c_mul R.1.1.1 _ (k W R.1), place_ev_mul R.1.1.1 a.1 zW, inv_mul_cancel_left₀ c0]
  have q : ‖X.ev W z‖ = ‖c⁻¹‖ := by simpa [u1, u2] using congrArg norm e
  refine ⟨zW, q, fun l => eq_div_of_mul_eq n1 ?_⟩
  rw [← a.2.2, ← show r _ = a0_ev x g from (m.2 W x R).2.2, ← (h.rd.2.1 _ _ l u2.le).2.1, ← e, (h.rd.2.1 _ _ u1.le (q.trans_le l)).2.1, mul_comm]
def discCoordinate₂ (v : SheetVertexData X) : X.Ω := X.c v.ρ⁻¹ * (v.t - X.c (X.ev v.V v.t))
theorem norm_add_lt_one_of_lt_one₂ {a b : Qb p} (h : ‖a‖ < 1) (k : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h k)
theorem ac_pow_mul {g : X.Au} {j : ℕ} (a : v.ShiftsReductionBy g j) (k : ℕ) : v.ShiftsReductionBy (g ^ k) (j * k) := by
  induction k with
  | zero => exact ⟨by simp, fun W _ => by simp⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ, mul_smul, a.1, ih.1], fun W m => ?_⟩
    have b := a.2 _ (ih.1 ▸ Set.smul_mem_smul_set (a := g ^ k) m)
    rw [pow_succ', mul_smul]
    exact ⟨by convert norm_add_lt_one_of_lt_one₂ b.1 (ih.2 W m).1 using 2; ring, by convert norm_add_lt_one_of_lt_one₂ b.2 (ih.2 W m).2 using 2; push_cast; ring⟩
theorem place_mem_of_discCoordinate_norm_le_one (n : v.ρ ≠ 0) (k : IsPlaceTrivialOnConstants ℚ_[p] W) (a : discCoordinate₂ v ∈ W) (b : ‖X.ev W (discCoordinate₂ v)‖ ≤ 1) (c : v.b - 1 ∈ W) (d : ‖X.ev W (v.b - 1)‖ < 1) : W ∈ v.P := by
  have e : v.t = X.c v.ρ * discCoordinate₂ v + X.c (X.ev v.V v.t) := by rw [discCoordinate₂, ← mul_assoc, ← map_mul, mul_inv_cancel₀ n, map_one, one_mul, sub_add_cancel]
  have f := mul_mem (c_mem_valuationSubring k v.ρ) a
  have q := place_ev_add k f (c_mem_valuationSubring k (X.ev v.V v.t))
  rw [← e, place_ev_c_mul k _ a, placeValue_const k] at q
  refine ⟨⟨k, e ▸ add_mem f (c_mem_valuationSubring k _), mem_closedBall_iff_norm.2 ?_⟩, ?_⟩
  · rw [q, add_sub_cancel_right, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) b
  · rwa [place_ev_sub k (by simpa using add_mem c (one_mem _)) (one_mem _), placeValue_one k] at d
theorem exists_gauss_valuation_of_sheet (h : VertexSubgroupData A U v χ r H) : ∃ Z : X.ValuationRings, (∀ c, (X.c c ∈ Z ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → Z.valuation (discCoordinate₂ v - X.c c) = 1)) ∧ v.y ∈ Z ∧ Z.valuation (v.y ^ p - v.y - discCoordinate₂ v ^ 2) < 1 ∧
    Z.valuation (v.b - 1) < 1 ∧ (∀ z z', z ∈ Z → Z.valuation z' < 1 → ∃ W ∈ v.P, (z ∈ W ∧ ‖X.ev W z‖ ≤ 1) ∧ z' ∈ W ∧ ‖X.ev W z'‖ < 1) ∧
    ∀ g j, X.res g ∈ padicInertiaSubgroup p → v.ShiftsReductionBy g j → Z.valuation (g v.y - v.y + j) < 1 ∧ ∀ z, (∀ s ∈ U.J, s z = z) → z ∈ Z → g z ∈ Z ∧ (j = 0 → Z.valuation (g z - z) < 1) := by
  have : ∀ a, ∃ W ∈ v.P, r (v.S W) = a := fun a => by
    obtain ⟨z, n, rfl⟩ := h.rd.2.2 a
    obtain ⟨W, k, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h.sh n
    exact ⟨W, k, rfl⟩
  choose ω o1 o2 using this
  have G {B : Set (PrimeFieldAlgClosure p)} (f : B.Finite) : ∀ᶠ W in ((hyperfilter _).map ω : Ultrafilter X.ValuationRings), W ∈ v.P ∧ r (v.S W) ∉ B :=
    (f.eventually_cofinite_notMem.filter_mono hyperfilter_le_cofinite).mono fun a n => ⟨o1 a, (o2 a).symm ▸ n⟩
  generalize ((hyperfilter _).map ω : Ultrafilter X.ValuationRings) = 𝒰 at G
  have P : ∀ᶠ W in (𝒰 : Filter X.ValuationRings), W ∈ v.P := (G Set.finite_empty).mono fun _ => And.left
  obtain ⟨Z, hZ⟩ := exists_valuationSubring_of_ultrafilter 𝒰 (P.mono fun W k => k.1.1)
  have es {W} (k : W ∈ v.P) : discCoordinate₂ v ∈ W ∧ X.ev W (discCoordinate₂ v) = v.S W := VertexSubgroupData.es k
  have ym {W} (k : W ∈ v.P) := (h.vx.2.2.2.1 W k).2
  refine ⟨Z, fun c => ⟨(hZ _).1.trans ⟨fun a => ?_, fun a => P.mono fun W k => ⟨c_mem_valuationSubring k.1.1 c, (placeValue_const k.1.1 c).symm ▸ a⟩⟩, fun a => ?_⟩, (hZ _).1.2 (P.mono fun W k => ⟨(ym k).1, (h.yn k).2.1⟩),
    (hZ _).2.2 (P.mono fun W k => ?_), (hZ _).2.2 (P.mono fun W k => ?_), fun z z' a b => (P.and (((hZ _).1.1 a).and ((hZ _).2.1 b))).exists, fun g j i ac => ?_⟩
  · obtain ⟨W, k, -, b⟩ := (P.and a).exists
    rwa [placeValue_const k.1.1] at b
  · have e {W} (k : W ∈ v.P) : X.ev W (discCoordinate₂ v - X.c c) = v.S W - c := by rw [place_ev_sub k.1.1 (es k).1 (c_mem_valuationSubring k.1.1 c), (es k).2, placeValue_const k.1.1]
    refine ((Z.valuation_le_one_iff _).2 ((hZ _).1.2 (P.mono fun W k => ⟨sub_mem (es k).1 (c_mem_valuationSubring k.1.1 c), e k ▸ (unitBallSubring₃ p).sub_mem (h.yn k).1 a⟩))).eq_of_not_lt fun l => ?_
    obtain ⟨W, ⟨k, n⟩, -, b⟩ := ((G (Set.finite_singleton (r c))).and ((hZ _).2.1 l)).exists
    exact n ((s2_eq h.rd (h.yn k).1 a).2 (e k ▸ b))
  · have a := sub_mem (pow_mem (ym k).1 p) (ym k).1
    exact ⟨sub_mem a (pow_mem (es k).1 2), by rw [place_ev_sub k.1.1 a (pow_mem (es k).1 2), place_ev_sub k.1.1 (pow_mem (ym k).1 p) (ym k).1, place_ev_pow k.1.1 (ym k).1, place_ev_pow k.1.1 (es k).1, (es k).2]; exact (ym k).2⟩
  · have a := (s0_val h.sh W k.1).1
    exact ⟨sub_mem a (one_mem _), by rw [place_ev_sub k.1.1 a (one_mem _), placeValue_one k.1.1]; exact k.2⟩
  have b {W} (k : W ∈ v.P) : ∃ Y ∈ v.P, g • Y = W := ac.1.ge k
  have c {W} (k : W ∈ v.P) {z} (m : z ∈ W) (n : ‖X.ev W z‖ ≤ 1) : g z ∈ g • W ∧ ‖X.ev (g • W) (g z) - X.ev W z‖ < 1 :=
    ⟨apply_mem_smul_valuationSubring_iff.2 m, ev_smul_apply_eq_res_ev k.1.1 g m ▸ (wildInertiaAndTameGroup_holds p h.hp _).2.1.1 i _ n⟩
  refine ⟨(hZ _).2.2 (P.mono fun W k => ?_), fun z f m => ?_⟩
  · obtain ⟨Y, y, rfl⟩ := b k
    have d := c y (ym y).1 (h.yn y).2.1
    have a := sub_mem d.1 (ym k).1
    refine ⟨add_mem a (natCast_mem _ j), ?_⟩
    rw [place_ev_add k.1.1 a (natCast_mem _ j), place_ev_sub k.1.1 d.1 (ym k).1, ← map_natCast X.c, placeValue_const k.1.1]
    convert norm_add_lt_one_of_lt_one₂ d.2 ((norm_neg _).trans_lt (ac.2 Y y).2) using 2; ring
  obtain ⟨B, M, φ, fB, K⟩ := gaussValuation_key h f
  have K' {W} (k : W ∈ v.P ∧ r (v.S W) ∉ B) : ∃ x, v.R r W x ∧ x.1.1 ∉ B := (h.yn k.1).2.2.imp fun x q => ⟨q, q.2 ▸ k.2⟩
  have l : M ≤ 1 := by
    obtain ⟨W, k, -, n⟩ := ((G fB).and ((hZ _).1.1 m)).exists
    obtain ⟨x, q, u⟩ := K' k
    exact (K W x q u).2.1 ▸ n
  have E : ∀ᶠ W in (𝒰 : Filter X.ValuationRings), (g z ∈ W ∧ ‖X.ev W (g z)‖ ≤ 1) ∧ (j = 0 → g z - z ∈ W ∧ ‖X.ev W (g z - z)‖ < 1) := (G fB).mono fun W k => by
    obtain ⟨Y, y, rfl⟩ := b k.1
    have e := (s2_eq h.rd (h.yn k.1).1 (h.yn y).1).2 (ac.2 Y y).1
    obtain ⟨x, q, u⟩ := K' ⟨y, e ▸ k.2⟩
    obtain ⟨a1, a2, a3⟩ := K Y x q u
    have d := c y a1 (a2.trans_le l)
    refine ⟨⟨d.1, s2_nr (a2.trans_le l) d.2⟩, fun j0 => ?_⟩
    obtain ⟨b1, b2, b3⟩ := K _ x ⟨k.1, by rw [q.2, e, h.ad (h.yn y).2.1 (ac.2 Y y).2, j0, Nat.cast_zero, add_zero]⟩ u
    refine ⟨sub_mem d.1 b1, ?_⟩
    rw [place_ev_sub k.1.1.1 d.1 b1]
    convert norm_add_lt_one_of_lt_one₂ d.2 ((s2_eq h.rd (a2.trans_le l) (b2.trans_le l)).1 ((a3 l).trans (b3 l).symm)) using 2; ring
  exact ⟨(hZ _).1.2 (E.mono fun _ => And.left), fun j0 => (hZ _).2.2 (E.mono fun _ a => a.2 j0)⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
