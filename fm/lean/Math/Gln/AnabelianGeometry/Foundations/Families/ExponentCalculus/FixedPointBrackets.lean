import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.SupportedElements

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace BracketAtFixedPoints

open SupportedGroupRingBracket

section Gen

variable {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
  {ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p} {m b : ℕ}

theorem tr_congr (w : FrobeniusWitness C PL Gla m b) {a a' : ℕ} (h : a = a') :
    C.tr (w.g ^ a) w.s w.s (w.hpow a) = C.tr (w.g ^ a') w.s w.s (w.hpow a') := by
  subst h; rfl

theorem frobenius_definableValue_eq_pow (hH : (CurveFamilyPointData C PL Gla m b).HasPeriodicPoints) (hFr : MemberFrobeniusRelations C PL ze m b Gla) (hLk : WitnessPlacesFrobeniusBijection C PL m b Gla)
    {M : ℕ} (w : FrobeniusWitness C PL Gla m b) (d : ℕ) (hd : d ∈ DgG w) (x gx : Fin M → CuspOrPoint (CurveFamilyPointData C PL Gla m b) n w)
    (hgx : ∀ i, gx i = frA (CurveFamilyPointData C PL Gla m b) n w d (x i))
    (ta : (s : {s // s ∈ PL}) → (Fin M → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p)
    (hta : ta ∈ DXf C PL ze m b M) :
    ta ⟨w.s, w.hs⟩ (fun i => plH C PL Gla m b w (gx i)) =
      ta ⟨w.s, w.hs⟩ (fun i => plH C PL Gla m b w (x i)) ^ (p ^ d) := by
  have hd1 : 1 ≤ d := hH.1.1 w d hd
  obtain ⟨j, hj1, hdj, hg⟩ := hd
  have hwd : 0 < w.d := by
    rcases Nat.eq_zero_or_pos w.d with h0 | h0
    · rw [hdj, h0, zero_mul] at hd1; omega
    · exact h0
  have hdd : d / w.d = j := by rw [hdj]; exact Nat.mul_div_cancel_left j hwd
  have hdD : d ∈ DgG w := ⟨j, hj1, hdj, hg⟩
  exact (hFr M (w.g ^ j) ⟨w.s, w.hs⟩ d (w.hpow j) hg (by rw [hdj]; exact (hLk w).2.2 j hj1)
    (fun i => plH C PL Gla m b w (x i)) (fun i => plH C PL Gla m b w (gx i)) (by
      intro i
      have h2 := (hLk w).2.1 d (x i) hdD
      rw [← hgx i, tr_congr w hdd] at h2
      exact h2)).1 ta hta

theorem definable_value_mem_finiteField_of_fixedPoint (hH : (CurveFamilyPointData C PL Gla m b).HasPeriodicPoints) (hFr : MemberFrobeniusRelations C PL ze m b Gla) (hLk : WitnessPlacesFrobeniusBijection C PL m b Gla)
    {M : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 M) (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 M)
    (ta : (s : {s // s ∈ PL}) → (Fin M → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p)
    (hta : ta ∈ DXf C PL ze m b M) :
    ta (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t) ^ (p ^ t.1.2.1) = ta (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t) :=
  (frobenius_definableValue_eq_pow hH hFr hLk t.1.1 t.1.2.1 ht.1.1 t.2 t.2 (fun i => (ht.2 i).symm) ta hta).symm

end Gen

variable (X : ExponentCalculusContext p l n π)

theorem curveFamilyPointData_hyp2_of_HB (hB : ExponentCalculusHypotheses X) : (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).HasPeriodicPoints := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem X1_of_HB (hB : ExponentCalculusHypotheses X) : X1 X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem X2_of_HB (hB : ExponentCalculusHypotheses X) : X2 X.C X.PL X.Gla X.ze X.m X.b X.PP X.RR X.r₀ X.AF := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem X3_of_HB (hB : ExponentCalculusHypotheses X) : X3 X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem X5_of_HB (hB : ExponentCalculusHypotheses X) : X5 X.C X.PL X.ze X.m X.b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem memberFrobeniusRelations_of_HB (hB : ExponentCalculusHypotheses X) : MemberFrobeniusRelations X.C X.PL X.ze X.m X.b X.Gla := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem witnessPlacesFrobeniusBijection_of_HB (hB : ExponentCalculusHypotheses X) : WitnessPlacesFrobeniusBijection X.C X.PL X.m X.b X.Gla := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hB; exact h
theorem eventually_te_eq_om_of_HB (hB : ExponentCalculusHypotheses X) :
    ∀ᶠ o in X.AF, ∃ h : X.io o.1.1 (X.ze X.b o.1.1) ≠ 0, X.te (Units.mk0 _ h) = X.om := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h
theorem prime_of_HB (hB : ExponentCalculusHypotheses X) : p.Prime := hB.1
theorem one_lt_q_of_HB (hB : ExponentCalculusHypotheses X) : 1 < X.q' := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hB; exact h

theorem dvd_pow_sub_one_of_fixedPoint (hB : ExponentCalculusHypotheses X) {M : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (hz : ∃ h : X.io t.1.1.s (X.ze X.b t.1.1.s) ≠ 0, X.te (Units.mk0 _ h) = X.om) :
    X.q' ∣ p ^ t.1.2.1 - 1 := by
  have hzd : (fun (s : {s // s ∈ X.PL}) (_ : Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) => X.ze X.b s.1) ∈
      DXf X.C X.PL X.ze X.m X.b M :=
    (X5_of_HB X hB).1 0 M Fin.elim0 _ ((X5_of_HB X hB).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.1)
  have hf : X.ze X.b t.1.1.s ^ (p ^ t.1.2.1) = X.ze X.b t.1.1.s :=
    definable_value_mem_finiteField_of_fixedPoint (curveFamilyPointData_hyp2_of_HB X hB) (memberFrobeniusRelations_of_HB X hB) (witnessPlacesFrobeniusBijection_of_HB X hB) t ht _ hzd
  obtain ⟨hp, -, -, -, -, hq1, -, -, -, -, -, hom, -⟩ := hB
  obtain ⟨hz0, hzo⟩ := hz
  have hpd : p ^ t.1.2.1 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hz1 : X.io t.1.1.s (X.ze X.b t.1.1.s) ^ (p ^ t.1.2.1 - 1) = 1 := by
    have h2 : X.io t.1.1.s (X.ze X.b t.1.1.s) ^ (p ^ t.1.2.1) = X.io t.1.1.s (X.ze X.b t.1.1.s) := by
      rw [← map_pow, hf]
    rw [← pow_sub_one_mul hpd] at h2
    exact mul_right_cancel₀ hz0 (h2.trans (one_mul _).symm)
  have hu : (Units.mk0 _ hz0) ^ (p ^ t.1.2.1 - 1) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz1, Units.val_one])
  have hom1 : (X.om : Qb) ^ (p ^ t.1.2.1 - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hzo, ← map_pow, hu, map_one, Units.val_one]
  have hdv : l ^ X.b ∣ p ^ t.1.2.1 - 1 := hom.dvd_of_pow_eq_one _ hom1
  have hab : ab p l X.b ∣ t.1.2.1 := by
    unfold ab
    apply orderOf_dvd_of_pow_eq_one
    have h3 := (ZMod.natCast_eq_zero_iff (p ^ t.1.2.1 - 1) (l ^ X.b)).2 hdv
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h3
    exact h3
  obtain ⟨c, hc⟩ := hab
  rw [hq1, hc, pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ ab p l X.b) 1 c

theorem ex_pos (hB : ExponentCalculusHypotheses X) {M : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (hq : X.q' ∣ p ^ t.1.2.1 - 1) :
    1 ≤ (p ^ t.1.2.1 - 1) / X.q' := by
  have hd : 1 ≤ t.1.2.1 := (curveFamilyPointData_hyp2_of_HB X hB).1.1 t.1.1 t.1.2.1 ht.1.1
  have hp := (prime_of_HB X hB).two_le
  have hq' := one_lt_q_of_HB X hB
  have h1 : 1 ≤ p ^ t.1.2.1 - 1 := by
    have : p ≤ p ^ t.1.2.1 := Nat.le_self_pow (by omega) p
    omega
  exact Nat.succ_le_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hq) (by omega))

theorem chq (hB : ExponentCalculusHypotheses X) {M : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (hq : X.q' ∣ p ^ t.1.2.1 - 1)
    (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (hbe : be ∈ DXf X.C X.PL X.ze X.m X.b M)
    (hne : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ≠ 0) :
    chR X be t ^ X.q' = 1 := by
  have hf := definable_value_mem_finiteField_of_fixedPoint (curveFamilyPointData_hyp2_of_HB X hB) (memberFrobeniusRelations_of_HB X hB) (witnessPlacesFrobeniusBijection_of_HB X hB) t ht be hbe
  have hp := prime_of_HB X hB
  have h1 : X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
      ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hne)
  have hb1 : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^ (p ^ t.1.2.1 - 1) = 1 := by
    have h2 := hf
    rw [← pow_sub_one_mul (pow_ne_zero _ hp.ne_zero)] at h2
    exact mul_right_cancel₀ hne (h2.trans (one_mul _).symm)
  unfold chR
  rw [dif_pos h1]
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← map_pow, ← pow_mul, Nat.div_mul_cancel hq, hb1,
    map_one]

theorem pow_mod_eq {G : Type*} [Monoid G] {c : G} {q : ℕ} (hc : c ^ q = 1) (j : ℕ) : c ^ j = c ^ (j % q) := by
  conv_lhs => rw [← Nat.div_add_mod j q, pow_add, pow_mul, hc, one_pow, one_mul]

def UUs (hB : ExponentCalculusHypotheses X) (N : ℕ) : Subring (PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N) → UnitsGroupRing₂) where
  carrier := SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N
  mul_mem' ha hb := ((X1_of_HB X hB N).1 _ ha _ hb).2
  add_mem' ha hb := ((X1_of_HB X hB N).1 _ ha _ hb).1
  one_mem' := (X1_of_HB X hB N).2.2.1
  neg_mem' ha := (X1_of_HB X hB N).2.1 _ ha
  zero_mem' := by
    have h := ((X1_of_HB X hB N).1 _ (X1_of_HB X hB N).2.2.1 _ ((X1_of_HB X hB N).2.1 _ (X1_of_HB X hB N).2.2.1)).1
    simpa using h

theorem mem_iff_mem_supportedFixedPointFunctions (hB : ExponentCalculusHypotheses X) (N : ℕ) (φ : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N) → UnitsGroupRing₂) :
    φ ∈ UUs X hB N ↔ φ ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N := Iff.rfl

theorem lambda_closed_fixed_point_ring (hB : ExponentCalculusHypotheses X) (N : ℕ) : IsLambdaClosedSubring (UUs X hB N) :=
  fun e he i => (X1_of_HB X hB N).2.2.2.1 e he i

theorem congr {N : ℕ} {φ ψ : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N) → UnitsGroupRing₂}
    (hφ : φ ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N) (hs : ∀ t, ψ t ∈ ppS X.PP)
    (ha : ∀ᶠ o in X.AF, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N),
      (⟨tsub X.C X.PL X.Gla X.m X.b t, fun j => furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t (Fin.castAdd N j)⟩ :
        (s : {s // s ∈ X.PL}) × (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1))) = o →
      uMap X.PP (ψ t) = uMap X.PP (φ t)) : ψ ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N := by
  obtain ⟨-, e, he, hev⟩ := hφ
  refine ⟨fun t => hs t, e, he, ?_⟩
  filter_upwards [hev, ha] with o h1 h2 t ht hto
  rw [h2 t ht hto, h1 t ht hto]

theorem fixedPointBracket_pow {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (k : ℕ)
    (hne : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ≠ 0) :
    brB X (fun s x => be s x ^ k) t = MonoidAlgebra.single (X.te (chR X be t ^ k)) 1 :=
  bracket_pow X be t k hne

def IsBracketExponentNowhereZero (i : ℕ) : Prop :=
  ∀ N, ∀ be ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + N), (∀ s x, be s x ≠ 0) →
    brB X (fun s x => be s x ^ i) ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N

theorem isBracketExponentNowhereZero_zero (hB : ExponentCalculusHypotheses X) : IsBracketExponentNowhereZero X 0 := by
  intro N be hbe hnz
  have e : brB X (fun s x => be s x ^ 0) = 1 := by
    funext t
    rw [fixedPointBracket_pow X be t 0 (hnz _ _), pow_zero, map_one, Pi.one_apply, MonoidAlgebra.one_def]
  rw [e]; exact (UUs X hB N).one_mem

theorem isBracketExponentNowhereZero_add (hB : ExponentCalculusHypotheses X) {i j : ℕ} (hi : IsBracketExponentNowhereZero X i) (hj : IsBracketExponentNowhereZero X j) : IsBracketExponentNowhereZero X (i + j) := by
  intro N be hbe hnz
  have e : brB X (fun s x => be s x ^ (i + j)) =
      brB X (fun s x => be s x ^ i) * brB X (fun s x => be s x ^ j) := by
    funext t
    rw [Pi.mul_apply, fixedPointBracket_pow X be t _ (hnz _ _), fixedPointBracket_pow X be t _ (hnz _ _), fixedPointBracket_pow X be t _ (hnz _ _),
      MonoidAlgebra.single_mul_single, pow_add, map_mul, mul_one]
  rw [e]
  exact (UUs X hB N).mul_mem (hi N be hbe hnz) (hj N be hbe hnz)

theorem isBracketExponentNowhereZero_mul (hB : ExponentCalculusHypotheses X) {i : ℕ} (hi : IsBracketExponentNowhereZero X i) (c : ℕ) : IsBracketExponentNowhereZero X (i * c) := by
  induction c with
  | zero => rw [mul_zero]; exact isBracketExponentNowhereZero_zero X hB
  | succ c ih => rw [mul_add, mul_one]; exact isBracketExponentNowhereZero_add X hB ih hi

theorem isBracketExponentNowhereZero_mod (hB : ExponentCalculusHypotheses X) {i j : ℕ} (hi : IsBracketExponentNowhereZero X i) (h : i % X.q' = j % X.q') : IsBracketExponentNowhereZero X j := by
  intro N be hbe hnz
  refine congr X (hi N be hbe hnz) (fun t => bracket_mem₂ X hB _ t) ?_
  filter_upwards [eventually_te_eq_om_of_HB X hB] with o ho t ht hto
  subst hto
  have hq := dvd_pow_sub_one_of_fixedPoint X hB t ht ho
  have hc := chq X hB t ht hq be hbe (hnz _ _)
  rw [fixedPointBracket_pow X be t j (hnz _ _), fixedPointBracket_pow X be t i (hnz _ _), pow_mod_eq hc j, pow_mod_eq hc i, h]

theorem isBracketExponentNowhereZero_q (hB : ExponentCalculusHypotheses X) : IsBracketExponentNowhereZero X X.q' := by
  intro N be hbe hnz
  refine congr X (UUs X hB N).one_mem (fun t => bracket_mem₂ X hB _ t) ?_
  filter_upwards [eventually_te_eq_om_of_HB X hB] with o ho t ht hto
  subst hto
  have hq := dvd_pow_sub_one_of_fixedPoint X hB t ht ho
  have hc := chq X hB t ht hq be hbe (hnz _ _)
  rw [fixedPointBracket_pow X be t _ (hnz _ _), hc, map_one, Pi.one_apply, MonoidAlgebra.one_def]

theorem fixedPointBracket_zero {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (k : ℕ) (hk : 1 ≤ k) (hex : 1 ≤ (p ^ t.1.2.1 - 1) / X.q')
    (h0 : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) = 0) :
    brB X (fun s x => be s x ^ k) t = 0 :=
  bracket_zero₃ X be t k hk hex h0

theorem fixedPointBracket_congr {M : ℕ} (be be' : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (h : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) =
      be' (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t)) :
    brB X be t = brB X be' t :=
  bracket_congr X be be' t h

end BracketAtFixedPoints
end HR
end G
end PadicSections
