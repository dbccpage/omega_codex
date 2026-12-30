import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.InertPlaces
import Gln.Functoriality.SmallRank.Analysis.PowerSums.VandermondeBound
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
namespace RankinSelbergGoodPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation residueCard_eq_pow_inertiaDeg₂ cpow_pow)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
variable {k k' : Fld} [NumberField k] [NumberField k']
def IsRankinSelbergGoodPlace (X Y : Isob k) (δ : ℝ) (v : AutomorphicTensorProduct.Pl k) : Prop :=
  SphI X v ∧ (∀ ρ ∈ Y, ((uu ρ).loc v).Sph) ∧
  satI Y v = tens (satI X v) ((satI X v).map (starRingEnd ℂ)) ∧ ∀ α ∈ satI X v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ
theorem sph_ae (I : In) (X : Isob k) : ∀ᶠ v in cofinite, SphI X v :=
  ((Filter.eventually_all_finset X.toFinset).2 fun ρ _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ).mono fun v hv ρ hρ =>
    hv ρ (Multiset.mem_toFinset.2 hρ)
theorem dual_at (I : In) {X : Isob k} (u : AutomorphicTensorProduct.Unit X) {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) :
    SphI (dualI X) v ∧ satI (dualI X) v = (satI X v).map (starRingEnd ℂ) := by
  refine ⟨fun ρ hρ => ?_, ?_⟩
  · obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hρ
    exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 (u π hπ) v (s π hπ)).1
  · unfold satI dualI
    rw [Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun π hπ => ?_
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 (u π hπ) v (s π hπ)]
    exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 (u π hπ) v (s π hπ)).2
theorem eventually_isRankinSelbergGoodPlace [IsCMField k] (I : In) (F : Fl) {X : Isob k} (u : AutomorphicTensorProduct.Unit X) (Y : Isob k) (δ : ℝ) (hT : IsTensorAtGoodPlaces X (dualI X) Y)
    (hδ : ∀ᶠ v in cofinite, ∀ α ∈ satI X v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) : ∀ᶠ v in cofinite, IsRankinSelbergGoodPlace X Y δ v := by
  have cc : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun a b e => by rw [← cc a, ← cc b, e]
  have a1 := sph_ae I X
  have a2 : ∀ᶠ v in cofinite, SphI X (cv v) := inj.tendsto_cofinite.eventually a1
  have a3 : ∀ᶠ v in cofinite, ∀ ρ ∈ Y, ((uu ρ).loc v).Sph :=
    ((Filter.eventually_all_finset Y.toFinset).2 fun ρ _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (U ρ)).mono fun v hv ρ hρ =>
      hv ρ (Multiset.mem_toFinset.2 hρ)
  filter_upwards [a1, a2, a3, hδ] with v s1 s2 s3 s4
  have d1 := dual_at I u s1
  have d2 := dual_at I u s2
  have t := (hT.2 v ⟨s1, s2⟩ ⟨d1.1, d2.1⟩).2
  refine ⟨s1, s3, ?_, s4⟩
  rw [t, d1.2]
theorem card_isobaricSatakeParameters (I : In) {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) : (satI X v).card = rank X := by
  unfold satI rank
  rw [Multiset.card_bind]
  congr 1
  refine Multiset.map_congr rfl fun π hπ => ?_
  show (sat (π.f.loc v)).card = π.rk
  rw [(sa_spec I.glob π v (s π hπ)).2]
  simp [ms]
section
variable {X Y : Isob k} {δ : ℝ} {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem norm_trPow_satake_le (I : In) {v : AutomorphicTensorProduct.Pl k} (g : IsRankinSelbergGoodPlace X Y δ v) (j : ℕ) :
    ‖trPow (satI X v) j‖ ≤ ((rank X : ℝ) + 1) * (SymplecticTransfer.qv v ^ δ) ^ j := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_q v]
  refine (DirichletSeriesPositivity.norm_trPow_le _ _ j g.2.2.2).trans ?_
  have : ((satI X v).card : ℝ) ≤ (rank X : ℝ) + 1 := by rw [card_isobaricSatakeParameters I g.1]; linarith
  gcongr
theorem trPow_add (s t : Multiset ℂ) (j : ℕ) : trPow (s + t) j = trPow s j + trPow t j := by
  simp [trPow]
theorem summable_rankinSelberg_norm_sq_trace (I : In) (S : Finset (AutomorphicTensorProduct.Pl k)) (X : Isob k) (u : AutomorphicTensorProduct.Unit X) (hS : ∀ v ∉ S, SphI X v) {s : ℝ} (hs : 1 < s) :
    Summable fun v : {v // v ∉ S} => ‖trPow (satI X v.1) 1‖ ^ 2 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-s) := by
  have hG := I.glob
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  induction X using Multiset.induction_on with
  | empty => simp [satI, trPow, summable_zero]
  | cons π X ih =>
    have a := ih (fun ρ m => u ρ (Multiset.mem_cons_of_mem m)) fun v hv ρ m => hS v hv ρ (Multiset.mem_cons_of_mem m)
    have sS : RankinSelbergTheory.Sat π.f S (sa hG π) := fun v hv => (sa_spec hG π v (hS v hv π (Multiset.mem_cons_self _ _))).1
    have J := (I.js k π.rk π.f S _ π.2 (u π (Multiset.mem_cons_self _ _)) sS).2 s hs
    have J1 := J.comp_injective (i := fun v : {v // v ∉ S} => ((v, 0) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
    have J2 : Summable fun v : {v // v ∉ S} => ‖trPow (sat (π.f.loc v.1)) 1‖ ^ 2 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-s) := by
      refine J1.congr fun v => ?_
      have e : trPow (sat (π.f.loc v.1)) 1 = ∑ i, sa hG π v.1 i := by
        rw [(sa_spec hG π v.1 (hS v.1 v.2 π (Multiset.mem_cons_self _ _))).2]
        show ((ms _).map (· ^ 1)).sum = _
        simp only [pow_one, Multiset.map_id']
        exact sum_multiset_of_tuple _
      simp [e]
    refine ((J2.add a).mul_left 2).of_nonneg_of_le (fun v => mul_nonneg (by positivity) (Real.rpow_pos_of_pos (qp _) _).le) fun v => ?_
    have e : satI (π ::ₘ X) v.1 = sat (π.f.loc v.1) + satI X v.1 := Multiset.cons_bind _ _ _
    rw [e, trPow_add]
    have p := Real.rpow_pos_of_pos (qp v.1) (-s)
    have b := norm_add_le (trPow (sat (π.f.loc v.1)) 1) (trPow (satI X v.1) 1)
    have c : ‖trPow (sat (π.f.loc v.1)) 1 + trPow (satI X v.1) 1‖ ^ 2 ≤ 2 * (‖trPow (sat (π.f.loc v.1)) 1‖ ^ 2 + ‖trPow (satI X v.1) 1‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) b 2
      nlinarith [sq_nonneg (‖trPow (sat (π.f.loc v.1)) 1‖ - ‖trPow (satI X v.1) 1‖)]
    calc _ ≤ 2 * (‖trPow (sat (π.f.loc v.1)) 1‖ ^ 2 + ‖trPow (satI X v.1) 1‖ ^ 2) * (SymplecticTransfer.qv v.1 : ℝ) ^ (-s) := by gcongr
      _ = _ := by ring
theorem st_S1 (I : In) (u : AutomorphicTensorProduct.Unit X) (hS : ∀ v ∉ S, IsRankinSelbergGoodPlace X Y δ v) :
    ∀ s, max (1 + 2 * δ) (4 * δ + 1 / 2) < s → Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ))
      (fun v j => ‖trPow (satI X v.1) j‖ ^ 4) s) :=
  as_S1 (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v j => trPow (satI X v.1) j) δ _ (st_places I S)
    (fun v j => norm_trPow_satake_le I (hS v.1 v.2) j) fun _ hs => summable_rankinSelberg_norm_sq_trace I S X u (fun v hv => (hS v hv).1) hs
theorem one_sub_two_mul_exponent_le (I : In) (u : AutomorphicTensorProduct.Unit X) (hS : ∀ v ∉ S, IsRankinSelbergGoodPlace X Y δ v) {s₁ : ℝ}
    (h1 : max (1 + 2 * δ) (4 * δ + 1 / 2) < s₁) (ρ : CF k) (m : ρ ∈ Y) : 1 - 2 * yy ρ ≤ s₁ := by
  let q : {v // v ∉ S} → ℝ := fun v => (SymplecticTransfer.qv v.1 : ℝ)
  let c : {v // v ∉ S} → ℕ → ℝ := fun v j => ‖trPow (satI X v.1) j‖ ^ 4
  have hD := st_S1 I u hS s₁ h1
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  have D0 : ∀ x, 0 ≤ logEulerSeriesTerm q c s₁ x := fun x => by
    have := qp x.1.1
    simp only [logEulerSeriesTerm, q, c]
    positivity
  have h4 : 4 * δ < s₁ := by
    have := (max_lt_iff.1 h1).2
    linarith
  refine exponent_bound_of_eulerProduct_bounded I Y S (fun v hv => (hS v hv).2.1) s₁ (Real.exp (∑' p, logEulerSeriesTerm q c s₁ p)) (fun s hs L hL => ?_) ρ m
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw (satI Y v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI Y v.1) ((satI Y v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    refine eul_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun a ha => ?_
    obtain ⟨-, -, e1, e2⟩ := hS v.1 v.2
    rw [e1] at ha
    have b := tt_bd _ e2 ha
    have q1 := one_lt_q v.1
    have p4 : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) < 1 := by
      have : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) = SymplecticTransfer.qv v.1 ^ (4 * δ - s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (qp _).le, ← Real.rpow_add (qp _), ← Real.rpow_add (qp _)]
        congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_lt_one_of_one_lt_of_neg q1 (by linarith)
    have p0 := Real.rpow_pos_of_pos (qp v.1) (-s)
    calc _ ≤ (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) := by
          rw [pow_two ‖a‖]; gcongr
      _ < 1 := p4
  choose ρ' r1 r2 using ex
  refine prod_le_of (logEulerSeriesTerm q c s₁) hD D0 _ _ ρ' r1 r2 (fun v m => ?_) hL
  obtain ⟨-, -, e1, -⟩ := hS v.1 v.2
  have hy : (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (qp v.1).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [e1, pw_tens_conj_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [logEulerSeriesTerm, q, c]
  refine div_le_div_of_nonneg_right ?_ m0.le
  have e4 : (‖pw (satI X v.1) (m + 1)‖ ^ 2) ^ 2 = ‖trPow (satI X v.1) (m + 1)‖ ^ 4 := by
    rw [← pow_mul]; rfl
  rw [e4]
  exact mul_le_mul_of_nonneg_left hy (by positivity)
end
end RankinSelbergGoodPlaces
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
namespace RankinSelbergGoodPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation residueCard_eq_pow_inertiaDeg₂ cpow_pow)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem st_c (I : In) (C : CycExt k k' 2 s σ η) {X Y : Isob k} {δ : ℝ} {S : Finset (AutomorphicTensorProduct.Pl k)}
    (hS : ∀ v ∉ S, IsRankinSelbergGoodPlace X Y δ v) (d0 : 0 < δ) (hg : ∀ v ∉ S, IsSplitOrInertPlace C.le σ v) (Tm : AutomorphicTensorProduct.Pl k' → Multiset ℂ)
    (hT : ∀ v ∉ S, ∀ w ∈ ov C.le v, Tm w = (satI Y v).map (· ^ fd C.le w)) (f : ℂ → ℂ) (x₀ s₁ s₂ : ℝ)
    (df : DifferentiableOn ℂ f {z | s₁ < z.re}) (h1 : s₁ < s₂)
    (hf : ∀ z : ℂ, x₀ < z.re → HasProd (fun v : {v // v ∉ S} => (evq v.1 (aE C.le Tm v.1) z)⁻¹) (f z)) :
    Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v j => cc (satI X v.1) (HasUniquePlaceAbove C.le v.1) j) s₂) := by
  let P := {v // v ∉ S}
  let q : P → ℝ := fun v => (SymplecticTransfer.qv v.1 : ℝ)
  let c : P → ℕ → ℝ := fun v j => cc (satI X v.1) (HasUniquePlaceAbove C.le v.1) j
  have hq : DirichletSeriesPositivity.Places q := st_places I S
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [hq.1 v]
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have c0 : ∀ v j, 0 ≤ c v j := fun v j => cc_nonneg _ _ _
  have p4 : ∀ v, q v ^ (4 * δ) = (q v ^ δ) ^ 4 := fun v => by
    rw [mul_comm, Real.rpow_mul (q0 v).le]; exact_mod_cast Real.rpow_natCast _ 4
  set N : ℝ := (rank X : ℝ) + 1 with hN
  have N1 : 1 ≤ N := by rw [hN]; linarith [(Nat.cast_nonneg (rank X) : (0 : ℝ) ≤ rank X)]
  have tb : ∀ (v : P) j, ‖pw (satI X v.1) j‖ ≤ N * (q v ^ δ) ^ j := fun v j => norm_trPow_satake_le I (hS v.1 v.2) j
  have cb : ∀ v j, c v j ≤ N ^ 4 * (q v ^ (4 * δ)) ^ j := fun v j => by
    have r1 : 1 ≤ q v ^ δ := Real.one_le_rpow (q1 v) d0.le
    have r0 : 0 ≤ (q v ^ δ) ^ j := by positivity
    rw [p4, ← pow_mul, mul_comm 4 j, pow_mul]
    simp only [c, CMBaseChange.cc]
    split_ifs
    · have := pow_le_pow_left₀ (norm_nonneg _) (tb v (2 * j)) 2
      refine this.trans ?_
      have e : (N * (q v ^ δ) ^ (2 * j)) ^ 2 = N ^ 2 * ((q v ^ δ) ^ j) ^ 4 := by ring
      rw [e]
      have h4 : 0 ≤ ((q v ^ δ) ^ j) ^ 4 := by positivity
      have h5 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ N1 (by norm_num)
      exact mul_le_mul_of_nonneg_right h5 h4
    · have := pow_le_pow_left₀ (norm_nonneg _) (tb v j) 4
      refine this.trans (le_of_eq ?_)
      ring
  set x₁ := max x₀ (4 * δ + 2) with hx₁
  have l1 : x₀ ≤ x₁ := le_max_left _ _
  have l2 : 4 * δ + 2 ≤ x₁ := le_max_right _ _
  have hsum : Summable (logEulerSeriesTerm q c x₁) := DirichletSeriesPositivity.ser_summable hq c0 cb (by
      refine ((hq.2.1 (x₁ - 4 * δ) (by linarith)).mul_left (N ^ 4)).of_nonneg_of_le
        (fun v => mul_nonneg (c0 _ _) (Real.rpow_pos_of_pos (q0 v) _).le) fun v => ?_
      have := q0 v
      rw [neg_sub, sub_eq_add_neg, Real.rpow_add this, ← mul_assoc]
      gcongr
      simpa using cb v 1) (by linarith)
  have id : ∀ z : ℂ, x₁ < z.re → Complex.exp (∑' x, logEulerSeriesTermComplex q c z x) = f z := fun z hz => by
    refine HasProd.unique (exp_of_local q c (fun v => (evq v.1 (aE C.le Tm v.1) z)⁻¹) q1 c0 x₁ hsum z hz.le fun v => ?_)
      (hf z (by linarith))
    obtain ⟨-, -, e1, e2⟩ := hS v.1 v.2
    refine loc_log C.le Tm v.1 (hg v.1 v.2) _ (fun w hw => ?_) e2 _ ?_
    · rw [hT v.1 v.2 w hw, e1]
    · have hq' := one_lt_q v.1
      rw [norm_q]
      have : (SymplecticTransfer.qv v.1 ^ δ) ^ 4 * SymplecticTransfer.qv v.1 ^ (-z.re) = SymplecticTransfer.qv v.1 ^ (4 * δ - z.re) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (q0 v).le, ← Real.rpow_add (q0 v)]
        congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq' (by linarith)
  exact DirichletSeriesPositivity.landauExp P q c f s₁ x₁ q1 c0 hsum df id s₂ h1
end RankinSelbergGoodPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange RankinSelbergGoodPlaces
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation residueCard_eq_pow_inertiaDeg₂ cpow_pow)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
theorem anK (I : In) (F : Fl) (T : T1N) (H : AsH) : AnK := by
  intro k _ _ hb k' _ _ s σ ξ C ok X δ uX d0 hδ
  have hPl := F.places
  obtain ⟨Y, hT⟩ := T k hb X (dualI X)
  have g1 := eventually_isRankinSelbergGoodPlace I F uX Y δ hT hδ
  have ex : ∀ ρ : CF k, ∃ B : Isob k', AutomorphicTensorProduct.Unit B ∧ WBC C.le {U ρ} B := fun ρ => by
    obtain ⟨B, uB, wB, -⟩ := I.bc k k' 2 s σ ξ C Nat.prime_two hb.1 ok {U ρ} (unit_one.2 (unitaryNormalisation_unitary ρ))
    exact ⟨B, uB, wB⟩
  choose Bρ uB wB using ex
  have lt : max (1 + 2 * δ) (4 * δ + 1 / 2) < 1 + 4 * δ := max_lt (by linarith) (by linarith)
  obtain ⟨s₁, m1, m2⟩ := exists_between lt
  obtain ⟨s₂, m3, m4⟩ := exists_between m2
  have f1 := Filter.eventually_cofinite.1 g1
  have ub := one_sub_two_mul_exponent_le (S := f1.toFinset) I uX (fun v hv => by
    by_contra c
    exact hv (f1.mem_toFinset.2 c)) m1
  have hM : ∀ p ∈ UnitaryBaseChangeMembers Bρ Y, -p.1 ≤ (s₁ - 1) / 2 ∧ p.2.f.Unitary := fun p hp => by
    obtain ⟨ρ, m, h2⟩ := Multiset.mem_bind.1 hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h2
    exact ⟨by have := ub ρ m; simp only; linarith, uB ρ x hx⟩
  obtain ⟨SC, hSC⟩ := as_cont I hPl H C (UnitaryBaseChangeMembers Bρ Y) hM
  have g2 : ∀ᶠ v in cofinite, IsRankinSelbergGoodPlace X Y δ v ∧ IsSplitOrInertPlace C.le σ v ∧ ∀ w ∈ ov C.le v, (∀ ρ ∈ Y, ((uu ρ).loc (und C.le w)).Sph) →
      TM (UnitaryBaseChangeMembers Bρ Y) w = (satI Y (und C.le w)).map (· ^ fd C.le w) :=
    g1.and ((eventually_goodPlace_quadratic hPl C).and (BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le (eventually_baseChange_satake_eq_map_pow I C.le wB Y)))
  have f2 := Filter.eventually_cofinite.1 g2
  let S₀ : Finset (AutomorphicTensorProduct.Pl k) := SC ∪ f2.toFinset
  have hS₀ : ∀ v ∉ S₀, IsRankinSelbergGoodPlace X Y δ v ∧ IsSplitOrInertPlace C.le σ v ∧ ∀ w ∈ ov C.le v, (∀ ρ ∈ Y, ((uu ρ).loc (und C.le w)).Sph) →
      TM (UnitaryBaseChangeMembers Bρ Y) w = (satI Y (und C.le w)).map (· ^ fd C.le w) := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_right _ (f2.mem_toFinset.2 c))
  have hS : ∀ v ∉ S₀, IsRankinSelbergGoodPlace X Y δ v := fun v hv => (hS₀ v hv).1
  obtain ⟨f, x₀, df, hf⟩ := hSC S₀ Finset.subset_union_left
  have e : 1 + 2 * ((s₁ - 1) / 2) = s₁ := by ring
  rw [e] at df
  have S2 := st_c I C hS d0 (fun v hv => (hS₀ v hv).2.1) (TM (UnitaryBaseChangeMembers Bρ Y)) (fun v hv w hw => by
    have u' := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw
    have := (hS₀ v hv).2.2 w hw (by rw [u']; exact (hS v hv).2.1)
    rwa [u'] at this) f x₀ s₁ s₂ df m3 hf
  have S1 := DirichletSeriesPositivity.ser_first (st_S1 I uX hS s₂ (m1.trans m3))
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  refine ⟨s₂, m4, (Finset.summable_compl_iff S₀).1 S1, ?_⟩
  let fn : AutomorphicTensorProduct.Pl k → ℝ := fun v => if SplitIn C.le v then 0 else ‖trPow (satI X v) 2‖ ^ 2 * (SymplecticTransfer.qv v : ℝ) ^ (-s₂)
  have a : Summable fn := (Finset.summable_compl_iff S₀).1 ((DirichletSeriesPositivity.ser_first S2).of_nonneg_of_le (fun v => by
      have := qp v.1
      simp only [fn]
      split_ifs <;> positivity) fun v => ?_)
  · exact (a.subtype {v | ¬ SplitIn C.le v}).congr fun v => by
      have : ¬ SplitIn C.le v.1 := v.2
      simp [fn, this]
  · have p := Real.rpow_pos_of_pos (qp v.1) (-s₂)
    simp only [fn]
    split_ifs with hs
    · exact mul_nonneg (cc_nonneg _ _ _) p.le
    · have i : HasUniquePlaceAbove C.le v.1 := (hPl k k' 2 s σ ξ C Nat.prime_two v.1).2.2.1.1 hs
      rw [CMBaseChange.cc, if_pos ⟨i, odd_one⟩]
      exact le_rfl
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
namespace DL
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open DirichletSeriesPositivity (trPow)
theorem nodes (r : ℕ) (hr : 0 < r) : ∃ C > 0, ∀ {ι : Type} (u : Finset ι) (g c : ι → ℂ), (∀ w ∈ u, g w ^ r = 1) →
    Set.InjOn g u → ∀ w₀ ∈ u, ‖c w₀‖ ≤ C * ∑ i : Fin r, ‖∑ w ∈ u, g w ^ (i : ℕ) * c w‖ := by
  have hz := Complex.isPrimitiveRoot_exp r hr.ne'
  have : NeZero r := ⟨hr.ne'⟩
  generalize Complex.exp (2 * Real.pi * Complex.I / r) = z at hz
  let ζ : Fin r → ℂ := fun j => z ^ (j : ℕ)
  have inj : Function.Injective ζ := fun a b e => Fin.ext (hz.pow_inj a.2 b.2 e)
  obtain ⟨C, p, V⟩ := TotallyRealAndCMFunctoriality.vandermonde_norm_bound ζ inj
  refine ⟨C, p, fun {ι} u g c h1 h2 w₀ m => ?_⟩
  have cover : ∀ w ∈ u, ∃ j, ζ j = g w := fun w hw => by
    obtain ⟨i, hi, e⟩ := hz.eq_pow_of_pow_eq_one (h1 w hw)
    exact ⟨⟨i, hi⟩, e⟩
  let a : Fin r → ℂ := fun j => ∑ w ∈ u, if g w = ζ j then c w else 0
  have e1 : ∀ i : ℕ, ∑ j, ζ j ^ i * a j = ∑ w ∈ u, g w ^ i * c w := fun i => by
    simp only [a, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨j, e⟩ := cover w hw
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro b _ hb
      have : g w ≠ ζ b := fun e' => hb (inj (e'.symm.trans e.symm))
      simp [this]
    · simp
  obtain ⟨j₀, e₀⟩ := cover w₀ m
  have e2 : a j₀ = c w₀ := by
    simp only [a]
    rw [Finset.sum_eq_single w₀]
    · simp [e₀]
    · intro b hb ne
      have : g b ≠ ζ j₀ := fun e' => ne (h2 hb m (e'.trans e₀))
      simp [this]
    · intro h; exact absurd m h
  have := V a j₀
  rw [e2] at this
  simpa only [e1] using this
theorem key (r : ℕ) (C : ℝ) (C0 : 0 < C) (n : ℕ) (x : ℝ) (y : Fin r → ℝ) (hy : ∀ i, 0 ≤ y i) (hx : 0 ≤ x)
    (h : x ≤ C * ∑ i, y i) (p : ℝ) (p0 : 0 ≤ p) (ps : Fin r → ℝ) (hp : ∀ i, p ≤ ps i) :
    x ^ (n + 1) * p ≤ C ^ (n + 1) * (r : ℝ) ^ n * ∑ i, y i ^ (n + 1) * ps i := by
  have h2 := pow_le_pow_left₀ hx h (n + 1)
  have h3 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin r))) (f := y) (fun _ _ => hy _) n
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [mul_pow] at h2
  have h4 : ∑ i, y i ^ (n + 1) * p ≤ ∑ i, y i ^ (n + 1) * ps i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (pow_nonneg (hy i) _)
  calc x ^ (n + 1) * p ≤ C ^ (n + 1) * ((r : ℝ) ^ n * ∑ i, y i ^ (n + 1)) * p :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) p0
    _ = C ^ (n + 1) * (r : ℝ) ^ n * ∑ i, y i ^ (n + 1) * p := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
theorem trPow_map (t : Multiset ℂ) (z : ℂ) (m : ℕ) : trPow (t.map (· * z)) m = z ^ m * trPow t m := by
  simp only [trPow, Multiset.map_map, Function.comp_def, mul_pow]
  rw [← Multiset.sum_map_mul_left]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => mul_comm _ _)
theorem trPow_fs {ι : Type} (u : Finset ι) (t : ι → Multiset ℂ) (m : ℕ) : trPow (∑ w ∈ u, t w) m = ∑ w ∈ u, trPow (t w) m := by
  induction u using Finset.induction_on with
  | empty => simp [trPow]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RankinSelbergGoodPlaces.trPow_add, ih]
variable {k M : Fld} [NumberField k] [NumberField M]
theorem sat_nz (I : In) {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) : ∀ a ∈ satI X v, a ≠ 0 := fun a ha => by
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 ha
  have e := BaseChangeAndInduction.UnitarityOfLifts.sa_spec I.glob π v (s π hπ)
  rw [e.2] at m
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
  exact RankinSelbergTheory.hecke_ne e.1 i
theorem sat_split (I : In) {h : k ≤ M} {B : Isob M} {A : Isob k} (W : IsWeakAutomorphicInduction h B A) :
    ∀ᶠ v in cofinite, SplitIn h v → satI A v = ∑ w ∈ ov h v, satI B w := by
  filter_upwards [W, RankinSelbergGoodPlaces.sph_ae I A, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h (RankinSelbergGoodPlaces.sph_ae I B)] with v e1 e2 e3 sp
  refine BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (sat_nz I e2) (fun a ha => ?_) ?_
  · obtain ⟨w, hw, m⟩ := Multiset.mem_sum.1 ha
    exact sat_nz I (e3 w hw) a m
  · refine e1.trans ((BaseChangeAndInduction.Ai.finprod_places_over_eq_prod (h := h) v _).trans ?_)
    rw [BaseChangeAndInduction.Ai.eulerPoly_sum₂]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [((TotallyRealFunctoriality.split_places_finite_extension k M h).2.1 v sp w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw)).1, Polynomial.expand_one]
theorem pow_ev {G : Type} [Monoid G] (f : G →* ℂˣ) (x : G) (i : ℕ) : (((f ^ i) x : ℂˣ) : ℂ) = ((f x : ℂˣ) : ℂ) ^ i := by
  simp [MonoidHom.pow_apply]
theorem tw_split (I : In) {h : k ≤ M} (b : CF M) (ϑ : Hecke M) (i : ℕ) {A : Isob k} (W : IsWeakAutomorphicInduction h (twI (ϑ.pow i) {b}) A) :
    ∀ᶠ v in cofinite, SplitIn h v → satI A v = ∑ w ∈ ov h v, (sat (b.f.loc w)).map (· * (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ i) := by
  filter_upwards [sat_split I W, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h (TotallyRealFunctoriality.eventually_satake_twist I.glob (ϑ.pow i) {b})] with v e1 e2 sp
  rw [e1 sp]
  refine Finset.sum_congr rfl fun w hw => ?_
  have e : (lch (ϑ.pow i) w (SymplecticTransfer.unif w) : ℂ) = (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ i := by
    rw [BaseChangeAndInduction.localCharacter_npow]
    exact pow_ev _ _ _
  rw [e2 w hw, e, AutomorphicTensorProduct.isobaric_satake_singleton]
theorem localCharacter_uniformizer_pow_eq_one (ϑ : Hecke M) {r : ℕ} (hr : ∀ a, ϑ.χ a ^ r = 1) (w : AutomorphicTensorProduct.Pl M) : (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ r = 1 := by
  have : (ϑ.loc w (SymplecticTransfer.unif w)) ^ r = 1 := by rw [Hecke.loc_apply]; exact hr _
  have e := congrArg Units.val this
  rw [Units.val_pow_eq_pow_val, Units.val_one] at e
  exact e
theorem unitary_pow_of_finite_order (ϑ : Hecke M) {r : ℕ} (r0 : 0 < r) (hr : ∀ a, ϑ.χ a ^ r = 1) (i : ℕ) : UH (ϑ.pow i) := fun a => by
  have e := congrArg Units.val (hr a)
  rw [Units.val_pow_eq_pow_val, Units.val_one] at e
  have u : ‖(ϑ.χ a : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e r0.ne'
  show ‖((ϑ.χ a ^ (i : ℤ) : ℂˣ) : ℂ)‖ = 1
  simp [u]
theorem temperedAlmostEverywhere_of_norm_satake_le_one (I : In) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (h : ∀ᶠ v in cofinite, ∀ α ∈ satI A v, ‖α‖ ≤ 1) : IsTemperedAlmostEverywhere₃ A := by
  filter_upwards [h, RankinSelbergGoodPlaces.sph_ae I A] with v a s
  refine ⟨s, fun α hα => ?_⟩
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 hα
  have st := BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 (u π hπ) v (s π hπ)
  have m1 : (starRingEnd ℂ) α ∈ (sat (π.f.loc v)).map (·⁻¹) := st ▸ Multiset.mem_map_of_mem _ m
  obtain ⟨β, hβ, eb⟩ := Multiset.mem_map.1 m1
  have e : ‖β‖⁻¹ = ‖α‖ := by
    have h5 := congrArg (fun z : ℂ => ‖z‖) eb
    simpa only [Complex.norm_conj, norm_inv] using h5
  have mβ : β ∈ satI A v := Multiset.mem_bind.2 ⟨π, hπ, hβ⟩
  have h1 := a α hα
  have h2 := a β mβ
  have p : 0 < ‖β‖ := norm_pos_iff.2 (sat_nz I s β mβ)
  have h3 : 1 ≤ ‖β‖⁻¹ := (one_le_inv₀ p).2 h2
  linarith
theorem stable_sat (I : In) {b : CF M} (u : b.f.Unitary) {w : AutomorphicTensorProduct.Pl M} (s : (b.f.loc w).Sph) : DirichletSeriesPositivity.Stable (sat (b.f.loc w)) := by
  have st := BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp b.f b.2 u w s
  have := congrArg (Multiset.map (·⁻¹)) st
  simpa [DirichletSeriesPositivity.Stable, Multiset.map_map, Function.comp_def] using this
theorem big (I : In) (δ R : ℝ) (hδ : 0 < δ) : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, R ≤ (SymplecticTransfer.qv v : ℝ) ^ δ := by
  have h : Summable fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ) ^ (-2 : ℝ) :=
    (Finset.summable_compl_iff (∅ : Finset (AutomorphicTensorProduct.Pl k))).1 ((st_places I ∅).2.1 2 (by norm_num))
  have t := (h.tendsto_cofinite_zero.rpow_const (p := δ / 2) (.inr (by linarith)))
  rw [Real.zero_rpow (by linarith)] at t
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < (|R| + 1)⁻¹ by positivity))] with v hv
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_q v]
  rw [← Real.rpow_mul q0.le, show -2 * (δ / 2) = -δ by ring, Real.rpow_neg q0.le,
    inv_lt_inv₀ (by positivity) (by positivity)] at hv
  linarith [le_abs_self R]
theorem eventually_good_place₃ [IsCMField k] (I : In) (F : Fl) (X : Isob k) : ∀ᶠ v in cofinite, Gd X v := by
  have cc : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun a b e => by rw [← cc a, ← cc b, e]
  exact (RankinSelbergGoodPlaces.sph_ae I X).and (inj.tendsto_cofinite.eventually (RankinSelbergGoodPlaces.sph_ae I X))
end DL
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange DL
open DirichletSeriesPositivity (trPow)
theorem del109 (I : In) (F : Fl) (D : DelC) (an : AnK) (chi : ChiE) : Del109 := by
  intro k _ _ hb M _ h gal ai b ub r5 A uA wA
  by_cases A0 : A = 0
  · subst A0
    exact Filter.Eventually.of_forall fun v => ⟨fun π m => absurd m (Multiset.notMem_zero _), by simp [satI]⟩
  obtain ⟨δ, d0, hδ⟩ := D k hb A uA A0
  have gA := eventually_good_place₃ I F A
  rcases d0.eq_or_lt with rfl | dpos
  · exact temperedAlmostEverywhere_of_norm_satake_le_one I uA (gA.mono fun v g α hα => by simpa using (hδ v g).1 α hα)
  exfalso
  obtain ⟨k', _, _, s, σ, ξ, C, ϑ, r, ok, r0, hr, ns⟩ := chi k hb M h gal
  let z : AutomorphicTensorProduct.Pl M → ℂ := fun w => (lch ϑ w (SymplecticTransfer.unif w) : ℂ)
  have root : ∀ w, z w ^ r = 1 := fun w => localCharacter_uniformizer_pow_eq_one ϑ hr w
  have n1 : ∀ w, ‖z w‖ = 1 := fun w => Complex.norm_eq_one_of_pow_eq_one (root w) r0.ne'
  have ex : ∀ i : ℕ, ∃ T : Isob k, AutomorphicTensorProduct.Unit T ∧ IsWeakAutomorphicInduction h (twI (ϑ.pow i) {b}) T := fun i => by
    obtain ⟨T, u, w, -⟩ := ai (cf (b.f.tw (ϑ.pow i)) b.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (unitary_pow_of_finite_order ϑ r0 hr i) ub)
    exact ⟨T, u, w⟩
  choose Sg uS wS using ex
  let Qs : Set (AutomorphicTensorProduct.Pl k) := {v | SplitIn h v ∧ ¬ SplitIn C.le v ∧ ∀ w ∈ ov h v, ∀ w' ∈ ov h v, w ≠ w' →
    (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ 2 ≠ (lch ϑ w' (SymplecticTransfer.unif w') : ℂ) ^ 2}
  have ns' : ¬ Summable fun v : Qs => (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := ns
  have inf : ∃ᶠ v in cofinite, v ∈ Qs := frequently_cofinite_iff_infinite.2 fun f => by
    have : Finite Qs := f.to_subtype
    exact ns' Summable.of_finite
  have eA : ∀ᶠ v in cofinite, SplitIn h v → satI A v = ∑ w ∈ ov h v, sat (b.f.loc w) := by
    filter_upwards [sat_split I wA] with v e sp
    rw [e sp]
    exact Finset.sum_congr rfl fun w _ => AutomorphicTensorProduct.isobaric_satake_singleton b w
  have eS : ∀ i : ℕ, ∀ᶠ v in cofinite, SplitIn h v → satI (Sg i) v = ∑ w ∈ ov h v, (sat (b.f.loc w)).map (· * z w ^ i) :=
    fun i => tw_split I b ϑ i (wS i)
  have bS : ∀ i : ℕ, ∀ᶠ v in cofinite, ∀ α ∈ satI (Sg i) v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ := fun i => by
    by_cases S0 : Sg i = 0
    · exact Filter.Eventually.of_forall fun v α hα => by simp [S0, satI] at hα
    obtain ⟨δ', -, hδ'⟩ := D k hb (Sg i) (uS i) S0
    have gS := eventually_good_place₃ I F (Sg i)
    obtain ⟨v, hv, ⟨a1, a2⟩, a3, a4⟩ := (inf.and_eventually (((eS i).and eA).and (gA.and gS))).exists
    obtain ⟨α, m, e⟩ := (hδ' v a4).2
    rw [a1 hv.1] at m
    obtain ⟨w, hw, m2⟩ := Multiset.mem_sum.1 m
    obtain ⟨β, mβ, rfl⟩ := Multiset.mem_map.1 m2
    have mA : β ∈ satI A v := by
      rw [a2 hv.1]
      exact Multiset.mem_sum.2 ⟨w, hw, mβ⟩
    have b1 := (hδ v a3).1 β mA
    rw [norm_mul, norm_pow, n1, one_pow, mul_one] at e
    rw [e] at b1
    have le : δ' ≤ δ := (Real.rpow_le_rpow_left_iff (one_lt_q v)).1 b1
    filter_upwards [gS] with v g α hα
    exact ((hδ' v g).1 α hα).trans (Real.rpow_le_rpow_of_exponent_le (one_lt_q v).le le)
  choose sx hs s1 s2 using fun i : Fin r => an k hb k' s σ ξ C ok (Sg i) δ (uS i) dpos (bS i)
  obtain ⟨c, c0, R, L⟩ := TotallyRealAndCMFunctoriality.lower
  obtain ⟨C₁, p1, V⟩ := nodes r r0
  have sm1 : Summable fun v : AutomorphicTensorProduct.Pl k => ∑ i : Fin r, ‖trPow (satI (Sg i) v) 1‖ ^ 4 * (SymplecticTransfer.qv v : ℝ) ^ (-sx i) :=
    summable_sum fun i _ => s1 i
  have sm2 : Summable fun v : {v // ¬ SplitIn C.le v} => ∑ i : Fin r, ‖trPow (satI (Sg i) v.1) 2‖ ^ 2 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-sx i) :=
    summable_sum fun i _ => s2 i
  let ι : Qs → {v // ¬ SplitIn C.le v} := fun v => ⟨v.1, v.2.2.1⟩
  have ιi : Function.Injective ι := fun a b e => Subtype.ext (congrArg (fun x : {v // ¬ SplitIn C.le v} => x.1) e)
  have sm := ((sm1.comp_injective (Subtype.val_injective (p := (· ∈ Qs)))).mul_left (c⁻¹ * (C₁ ^ 4 * (r : ℝ) ^ 3))).add
    ((sm2.comp_injective ιi).mul_left (c⁻¹ * (C₁ ^ 2 * (r : ℝ) ^ 1)))
  have ev : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, Gd A v ∧ (SplitIn h v → satI A v = ∑ w ∈ ov h v, sat (b.f.loc w)) ∧
      (∀ i : Fin r, SplitIn h v → satI (Sg i) v = ∑ w ∈ ov h v, (sat (b.f.loc w)).map (· * z w ^ (i : ℕ))) ∧
      (∀ w ∈ ov h v, (b.f.loc w).Sph) ∧ R ≤ (SymplecticTransfer.qv v : ℝ) ^ δ :=
    gA.and (eA.and ((Filter.eventually_all.2 fun i : Fin r => eS i).and
      ((BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h (BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob b)).and (big I δ R dpos))))
  refine ns' (sm.of_norm_bounded_eventually ?_)
  filter_upwards [(Subtype.val_injective (p := (· ∈ Qs))).tendsto_cofinite.eventually ev] with v ⟨g, e1, e3, sph, bg⟩
  obtain ⟨sp, -, dist⟩ := v.2
  have q1 := one_lt_q v.1
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v.1 := by linarith
  have top := hδ v.1 g
  obtain ⟨α, m, eα⟩ := top.2
  rw [e1 sp] at m
  obtain ⟨w₀, hw₀, m⟩ := Multiset.mem_sum.1 m
  have mm : DirichletSeriesPositivity.IsMaxMod (sat (b.f.loc w₀)) (SymplecticTransfer.qv v.1 ^ δ) :=
    ⟨⟨α, m, eα⟩, fun β hβ => top.1 β (by rw [e1 sp]; exact Multiset.mem_sum.2 ⟨w₀, hw₀, hβ⟩)⟩
  have card : (sat (b.f.loc w₀)).card ≤ 5 := by
    rw [(BaseChangeAndInduction.UnitarityOfLifts.sa_spec I.glob b w₀ (sph w₀ hw₀)).2]
    simpa [ms] using r5
  have l := L _ _ card (stable_sat I ub (sph w₀ hw₀)) mm bg
  have T : ∀ (i : Fin r) (m : ℕ), trPow (satI (Sg i) v.1) m = ∑ w ∈ ov h v.1, (z w ^ m) ^ (i : ℕ) * trPow (sat (b.f.loc w)) m := fun i m => by
    rw [e3 i sp, trPow_fs]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [trPow_map, ← pow_mul, ← pow_mul, mul_comm (i : ℕ) m]
  have inj2 : Set.InjOn (fun w => z w ^ 2) (ov h v.1 : Set (AutomorphicTensorProduct.Pl M)) := fun a ha c hc e => by
    by_contra ne
    exact dist a ha c hc ne e
  have inj1 : Set.InjOn (fun w => z w ^ 1) (ov h v.1 : Set (AutomorphicTensorProduct.Pl M)) := fun a ha c hc e => by
    refine inj2 ha hc ?_
    have e' : z a = z c := by simpa using e
    simp only [e']
  have rt : ∀ m w, (z w ^ m) ^ r = 1 := fun m w => by rw [← pow_mul, mul_comm, pow_mul, root, one_pow]
  have k1 := V (ov h v.1) (fun w => z w ^ 1) (fun w => trPow (sat (b.f.loc w)) 1) (fun w _ => rt 1 w) inj1 w₀ hw₀
  have k2 := V (ov h v.1) (fun w => z w ^ 2) (fun w => trPow (sat (b.f.loc w)) 2) (fun w _ => rt 2 w) inj2 w₀ hw₀
  simp only [← T] at k1 k2
  have hp : ∀ i, (SymplecticTransfer.qv v.1 : ℝ) ^ (-(1 + 4 * δ)) ≤ (SymplecticTransfer.qv v.1 : ℝ) ^ (-sx i) := fun i =>
    Real.rpow_le_rpow_of_exponent_le q1.le (by linarith [hs i])
  have pp := Real.rpow_pos_of_pos q0 (-(1 + 4 * δ))
  have K1 := key r C₁ p1 3 _ _ (fun _ => norm_nonneg _) (norm_nonneg _) k1 _ pp.le _ hp
  have K2 := key r C₁ p1 1 _ _ (fun _ => norm_nonneg _) (norm_nonneg _) k2 _ pp.le _ hp
  have e2 : (SymplecticTransfer.qv v.1 : ℝ)⁻¹ = ((SymplecticTransfer.qv v.1 : ℝ) ^ δ) ^ 4 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-(1 + 4 * δ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_neg_one]
    congr 1; push_cast; ring
  rw [Real.norm_of_nonneg (by positivity), e2]
  have l2 := mul_le_mul_of_nonneg_right l pp.le
  rw [add_mul] at l2
  have : ((SymplecticTransfer.qv v.1 : ℝ) ^ δ) ^ 4 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-(1 + 4 * δ)) ≤ c⁻¹ * (‖trPow (sat (b.f.loc w₀)) 1‖ ^ 4 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-(1 + 4 * δ)) +
      ‖trPow (sat (b.f.loc w₀)) 2‖ ^ 2 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-(1 + 4 * δ))) := by
    rw [le_inv_mul_iff₀ c0, ← mul_assoc]
    exact l2
  refine this.trans ?_
  simp only [Function.comp, ι]
  rw [mul_assoc c⁻¹, mul_assoc c⁻¹, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add K1 K2) (by positivity)
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
