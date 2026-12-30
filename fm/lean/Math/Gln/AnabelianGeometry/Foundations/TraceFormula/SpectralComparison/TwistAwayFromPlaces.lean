import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TrivialCharacter
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem powerSum_add₂ (A B : Multiset Om) (n : ℕ) : psm (A + B) n = psm A n + psm B n := by simp [psm]

theorem count_eq_of_powerSum_eq [CharZero Om] {A B : Multiset Om} (h : ∀ n, 1 ≤ n → psm A n = psm B n) {a : Om} (ha : a ≠ 0) : A.count a = B.count a := by
  have := newton_multiset_eq_of_card_eq_of_powerSums_eq (A := A + Multiset.replicate B.card 0) (B := B + Multiset.replicate A.card 0) (by simp [add_comm]) fun j => by
    rw [powerSum_add₂, powerSum_add₂, h _ (by omega)]; simp [psm]
  simpa [Multiset.count_replicate, ha.symm] using congrArg (Multiset.count a) this

theorem exists_powerSum_eq_ite_dvd [CharZero Om] [IsAlgClosed Om] {d : ℕ} (hd : 1 ≤ d) (A : Multiset Om) : ∃ R : Multiset Om, ∀ n, psm R n = if d ∣ n then d * psm A (n / d) else 0 := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [psm]⟩
  | cons γ A ih =>
    obtain ⟨R, hR⟩ := ih
    have : NeZero ((d : ℕ) : Om) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om d
    obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq γ hd
    refine ⟨(Finset.range d).val.map (fun i => ζ ^ i * δ) + R, fun n => ?_⟩
    have e : psm ((Finset.range d).val.map fun i => ζ ^ i * δ) n = (∑ i ∈ Finset.range d, (ζ ^ n) ^ i) * δ ^ n := by
      rw [psm, Multiset.map_map, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, mul_pow, ← pow_mul, mul_comm i n]
    rw [powerSum_add₂, hR, e]
    split_ifs with h
    · rw [(hζ.pow_eq_one_iff_dvd n).2 h]
      simp [psm, ← pow_mul, Nat.mul_div_cancel' h, mul_add]
    · have := mul_geom_sum (ζ ^ n) d
      rw [← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun t => h ((hζ.pow_eq_one_iff_dvd n).1 t))]; simp

theorem exists_sn_eq_sn_add_psm [CharZero Om] [IsAlgClosed Om] (A : Sat ka K Om) {S S' : ValuationSubringSet K} (h : S ⊆ S') (hS : S'.Finite) (hd : ∀ V : P ka K, 1 ≤ V.deg)
    (hf : ∀ n, 1 ≤ n → {V : P ka K | V.1 ∉ S ∧ V.deg ∣ n}.Finite) : ∃ R : Multiset Om, ∀ n, 1 ≤ n → A.sn S n = A.sn S' n + psm R n := by
  choose R hR using fun V : P ka K => exists_powerSum_eq_ite_dvd (hd V) (A V)
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) hS
  refine ⟨∑ V ∈ T.filter (·.1 ∉ S), R V, fun n hn => ?_⟩
  have e : ∀ U : Finset (P ka K), psm (∑ V ∈ U, R V) n = ∑ V ∈ U, psm (R V) n := fun U => by
    induction U using Finset.induction_on with
    | empty => simp [psm]
    | insert a U ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, powerSum_add₂, ih]
  rw [e, Sat.sn, Sat.sn, finsum_cond_eq_sum_of_cond_iff _ (t := (hf n hn).toFinset) (by simp),
    finsum_cond_eq_sum_of_cond_iff _ (t := (hf n hn).toFinset.filter fun V => ¬ V.1 ∈ S') (fun {V} _ => by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun a => ⟨⟨fun b => a.1 (h b), a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩),
    ← Finset.sum_filter_add_sum_filter_not (hf n hn).toFinset fun V => V.1 ∈ S', add_comm]
  simp only [hR, ← Finset.sum_filter]
  congr 2
  ext V
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hT]
  tauto

theorem eventually_mul_rpow_lt_pow_div_two {r c de : ℝ} (hr : 1 < r) (hd : 0 < de) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → c * r ^ (2 * n * (1 - de)) < r ^ (2 * n) / 2 := by
  have r0 : 0 < r := by linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos r0 (-2 * de)).le (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))).const_mul c
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (this.eventually (gt_mem_nhds (show c * 0 < 1 / 2 by simp)))
  refine ⟨M, fun n hn => ?_⟩
  have e : r ^ (2 * n * (1 - de)) = (r ^ (-2 * de)) ^ n * r ^ (2 * n) := by
    rw [← Real.rpow_mul_natCast r0.le, ← Real.rpow_natCast, ← Real.rpow_add r0]; congr 1; push_cast; ring
  rw [e, ← mul_assoc]
  have := mul_lt_mul_of_pos_right (hM n hn) (pow_pos r0 (2 * n))
  linarith

theorem ok_mono_of_finite {C : CoordinateChart K} {S S' : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) (h1 : S ⊆ S') (h2 : S'.Finite) : IsAdmissibleCurveCoordinates C ka S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h2, fun V hV => h.2.2.2.2.2.1 V fun a => hV (h1 a), h.2.2.2.2.2.2⟩

theorem eq_twist_away_of_eq_twist_away (hR : RankinSelbergForAll) (hX : _root_.PadicSections.G.FunctionFieldLanglands.B2.ChartPointsAndPlaces) {l : ℕ} [Fact l.Prime] {C : CoordinateChart K} [Fact C.p.Prime] {S S' : ValuationSubringSet K} (j : HR.Qb →+* PadicAlgCl l) {sq : PadicAlgCl l}
    (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hs : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (h1 : S ⊆ S') (h2 : S'.Finite) {A A' : Sat ka K (PadicAlgCl l)}
    (cA : Cusp k sq S A) (cA' : Cusp k sq S A') {c : PadicAlgCl l} (hc : c ≠ 0) (e : ∀ V : P ka K, V.1 ∉ S' → A V = A'.tw c V) : ∀ V : P ka K, V.1 ∉ S → A V = A'.tw c V := by
  obtain ⟨B, B', L, -, -, r⟩ := (hR l ka K C S j sq h hl hs).2.2.1 _ _ A A' cA cA'
  obtain ⟨D, D', L', -, d, r'⟩ := (hR l ka K C S' j sq (ok_mono_of_finite h h1 h2) hl hs).2.2.1 _ _ A A' (cusp_mono₂ (fun V a => h1 a) cA) (cusp_mono₂ (fun V a => h1 a) cA')
  obtain ⟨-, pl, -, p⟩ := hX l ka K C S j sq h hl hs
  obtain ⟨R, q⟩ := exists_sn_eq_sn_add_psm (A.mul A'.inv) h1 h2 (one_le_place_deg₃ h) fun n hn => ((p n hn).1.image pl).subset fun V hV =>
    Set.nonempty_of_ncard_ne_zero (s := {z ∈ RationalChartPoints C S n | pl z = V}) (by rw [(p n hn).2.2 V hV.1 hV.2]; exact Nat.one_le_iff_ne_zero.1 (one_le_place_deg₃ h V))
  have m := (r' c).2 e
  have t := count_eq_of_powerSum_eq (A := B' + D) (B := B + D' + R) (fun n hn => by
    have := q n hn
    rw [L.2 n hn, L'.2 n hn] at this
    simp only [powerSum_add₂]; linear_combination this) (a := sq ^ 2 * c) (mul_ne_zero (by rw [hs]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ h.1.ne_zero)) hc)
  simp only [Multiset.count_add, Multiset.count_eq_zero.2 (d _ m)] at t
  have := Multiset.count_pos.2 m
  exact (r c).1 (Multiset.count_pos.1 (by omega))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
