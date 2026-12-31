import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.AsaiFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.NonsplitPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.EulerProductPoleOrder
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec D N fam_eul eulerFactor_pair_eq_eulerPoly_tensor partOrd od poleOrder_one enum_sum prr fam)
open CyclicBaseChange.AsaiFactorProduct (E E0 summable_of_unitary_of_spherical qp tri_norm)
theorem norm_of {ι : Type} (r : ι × ℕ → ℝ) (hr : Summable r) (F : ι → ℂ) (ρ : ι → ℝ)
    (h1 : ∀ i, HasSum (fun m => r (i, m)) (ρ i)) (hF : ∀ i, ‖F i‖ = Real.exp (ρ i)) {L : ℂ} (hL : HasProd F L) :
    ‖L‖ = Real.exp (∑' p, r p) := by
  have a : HasSum ρ (∑' p, r p) := hr.hasSum.prod_fiberwise h1
  have c := (continuous_norm.tendsto _).comp hL
  have d := (Real.continuous_exp.tendsto _).comp a
  refine tendsto_nhds_unique c (d.congr fun t => ?_)
  simp only [Function.comp, norm_prod, hF]
  rw [Real.exp_sum]
theorem small {q s a : ℝ} (q1 : 1 < q) (s1 : 1 < s) (a0 : 0 ≤ a) (ha : a ^ 2 < q) : a * q ^ (-s) < 1 := by
  have q0 : 0 < q := by linarith
  have l : q ^ (-s) ≤ q⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
  have aq : a < q := by
    by_contra h
    have h := not_lt.1 h
    nlinarith
  calc a * q ^ (-s) ≤ a * q⁻¹ := mul_le_mul_of_nonneg_left l a0
    _ < q * q⁻¹ := mul_lt_mul_of_pos_right aq (inv_pos.2 q0)
    _ = 1 := mul_inv_cancel₀ q0.ne'
theorem rp {q : ℝ} (q0 : 0 < q) (s : ℝ) (m : ℕ) : (q ^ (-s)) ^ (m + 1) = q ^ (-(((m : ℝ) + 1) * s)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
variable {k : Fld} [NumberField k]
theorem qc (v : AutomorphicTensorProduct.Pl k) (s : ℝ) : (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
theorem lXY (I : In) (X Y : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) (S : Finset (AutomorphicTensorProduct.Pl k))
    (gX : ∀ v ∉ S, SphI X v) (gY : ∀ v ∉ S, SphI Y v) :
    ∃ h : ℂ → ℂ, ContinuousAt h 1 ∧ h 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI X v.1) (satI Y v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (h s / (s - 1) ^ N X Y) := by
  have hG := I.glob
  have mX : ∀ i : X.toEnumFinset, i.1.1 ∈ X := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have mY : ∀ i : Y.toEnumFinset, i.1.1 ∈ Y := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sX : ∀ i : X.toEnumFinset, RankinSelbergTheory.Sat i.1.1.f S (sa hG i.1.1) := fun i w hw => (sa_spec hG i.1.1 w (gX w hw _ (mX i))).1
  have sY : ∀ i : Y.toEnumFinset, RankinSelbergTheory.Sat i.1.1.f S (sa hG i.1.1) := fun i w hw => (sa_spec hG i.1.1 w (gY w hw _ (mY i))).1
  choose H c0 n0 P using fun p : X.toEnumFinset × Y.toEnumFinset =>
    partOrd I.part p.1.1.1.f p.2.1.1.f S _ _ p.1.1.1.2 p.2.1.1.2 (uX _ (mX p.1)) (uY _ (mY p.2)) (sX p.1) (sY p.2) 1 (by simp)
  have eN : ∑ p : X.toEnumFinset × Y.toEnumFinset, od p.1.1.1.f p.2.1.1.f 1 = N X Y := by
    rw [Fintype.sum_prod_type, N, ← enum_sum X (fun x => (Y.map fun y => if dualI {x} = {y} then 1 else 0).sum)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← enum_sum Y (fun y => if dualI {x.1.1} = {y} then 1 else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := poleOrder_one x.1.1 y.1.1
    simpa using this
  refine ⟨fun s => ∏ p, H p s, tendsto_finsetProd _ fun p _ => c0 p, Finset.prod_ne_zero_iff.2 fun p _ => n0 p, fun s hs => ?_⟩
  have L := hasProd_prod (s := Finset.univ) fun p _ => P p s hs
  have e1 : (fun v : {v // v ∉ S} => ∏ p : X.toEnumFinset × Y.toEnumFinset,
      (RankinSelbergTheory.eul (sa hG p.1.1.1 v.1) (sa hG p.2.1.1 v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) =
      fun v : {v // v ∉ S} => ((eulerPolynomial₂ (tens (satI X v.1) (satI Y v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := by
    funext v
    rw [← fam_eul X Y uX uY v.1, Polynomial.eval_prod, Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [fam, eulerFactor_pair_eq_eulerPoly_tensor]
    rw [(sa_spec hG p.1.1.1 v.1 (gX v.1 v.2 _ (mX p.1))).2, (sa_spec hG p.2.1.1 v.1 (gY v.1 v.2 _ (mY p.2))).2, BaseChangeAndInduction.UnitarityOfLifts.eval_tens]
  have e2 : ∏ p : X.toEnumFinset × Y.toEnumFinset, H p s / (s - 1) ^ od p.1.1.1.f p.2.1.1.f 1 = (∏ p, H p s) / (s - 1) ^ N X Y := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eN]
  rw [e2] at L
  have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : X.toEnumFinset × Y.toEnumFinset,
      (RankinSelbergTheory.eul (sa hG p.1.1.1 v.1) (sa hG p.2.1.1 v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) _ := L
  rwa [e1] at L'
def c (X Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (s : ℝ) (x : {v // v ∉ S} × ℕ) : ℝ :=
  (pw (satI X x.1.1) (x.2 + 1) * pw (satI Y x.1.1) (x.2 + 1)).re * SymplecticTransfer.qv x.1.1 ^ (-(((x.2 : ℝ) + 1) * s)) / ((x.2 : ℝ) + 1)
theorem c_abs (X Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (s : ℝ) (x) : ‖c X Y S s x‖ ≤ E X S s x + E Y S s x := by
  obtain ⟨v, m⟩ := x
  have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) := (Real.rpow_pos_of_pos (qp v.1) _).le
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set a := pw (satI X v.1) (m + 1)
  set b := pw (satI Y v.1) (m + 1)
  have r : |(a * b).re| ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  simp only [c, E, Real.norm_eq_abs]
  rw [abs_div, abs_mul, abs_of_nonneg y0, abs_of_pos m0, ← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r y0) m0.le
theorem c_sum (I : In) {X Y : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) (S : Finset (AutomorphicTensorProduct.Pl k))
    (gX : ∀ v ∉ S, SphI X v) (gY : ∀ v ∉ S, SphI Y v) (s : ℝ) (hs : 1 < s) : Summable (c X Y S s) :=
  Summable.of_norm_bounded ((summable_of_unitary_of_spherical I uX S gX s hs).add (summable_of_unitary_of_spherical I uY S gY s hs)) (c_abs X Y S s)
theorem T_norm (I : In) {X Y : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) (S : Finset (AutomorphicTensorProduct.Pl k))
    (gX : ∀ v ∉ S, SphI X v) (gY : ∀ v ∉ S, SphI Y v) (hb : ∀ v ∉ S, ∀ b ∈ satI Y v, ‖b‖ = 1) (s : ℝ) (hs : 1 < s) {L : ℂ}
    (hL : HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI X v.1) (satI Y v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L) :
    ‖L‖ = Real.exp (∑' p, c X Y S s p) := by
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1) *
      (pw (tens (satI X v.1) (satI Y v.1)) (m + 1)).re) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI X v.1) (satI Y v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    refine tri_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun w hw => ?_
    obtain ⟨a, ha, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_mul, hb v.1 v.2 b hb', mul_one]
    exact small (one_lt_q v.1) hs (norm_nonneg _) (satake_normSq_lt I uX (gX v.1 v.2) a ha)
  choose ρ r1 r2 using ex
  refine norm_of _ (c_sum I uX uY S gX gY s hs) _ ρ (fun v => ?_) r2 hL
  convert r1 v using 2 with m
  simp only [c]
  rw [powerSum_tensor₂, rp (qp v.1)]
  ring
theorem spherical_dual_and_satake_eq_map_conj (I : In) {B : Isob k} (uB : AutomorphicTensorProduct.Unit B) {v : AutomorphicTensorProduct.Pl k} (g : SphI B v) :
    SphI (B.map D) v ∧ satI (B.map D) v = (satI B v).map (starRingEnd ℂ) := by
  constructor
  · intro π hπ
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hπ
    exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp c.f c.2 (uB c hc) v (g c hc)).1
  · rw [satI, satI, Multiset.map_bind]
    simp only [Multiset.bind, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun π hπ => ?_
    simp only [Function.comp]
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 (uB π hπ) v (g π hπ)]
    exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 (uB π hπ) v (g π hπ)).2
theorem Q_norm (I : In) {B : Isob k} (uB : AutomorphicTensorProduct.Unit B) (S : Finset (AutomorphicTensorProduct.Pl k)) (gB : ∀ v ∉ S, SphI B v) (s : ℝ) (hs : 1 < s) {L : ℂ}
    (hL : HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI B v.1) (satI (B.map D) v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L) :
    ‖L‖ = Real.exp (∑' p, E B S s p) := by
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw (satI B v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI B v.1) (satI (B.map D) v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc, (spherical_dual_and_satake_eq_map_conj I uB (gB v.1 v.2)).2]
    refine CMBaseChange.eul_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun a ha => ?_
    have a2 := satake_normSq_lt I uB (gB v.1 v.2) a ha
    have q1 := one_lt_q v.1
    have l : SymplecticTransfer.qv v.1 ^ (-s) ≤ (SymplecticTransfer.qv v.1)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
    have q0 := qp v.1
    calc ‖a‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) ≤ ‖a‖ ^ 2 * (SymplecticTransfer.qv v.1)⁻¹ := mul_le_mul_of_nonneg_left l (by positivity)
      _ < SymplecticTransfer.qv v.1 * (SymplecticTransfer.qv v.1)⁻¹ := mul_lt_mul_of_pos_right a2 (inv_pos.2 q0)
      _ = 1 := mul_inv_cancel₀ q0.ne'
  choose ρ r1 r2 using ex
  refine norm_of _ (summable_of_unitary_of_spherical I uB S gB s hs) _ ρ (fun v => ?_) r2 hL
  convert r1 v using 2 with m
  simp only [E]
  rw [rp (qp v.1)]
theorem nb (h : ℂ → ℂ) (c : ContinuousAt h 1) (n0 : h 1 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : ℝ, 0 ≤ b ∧ ∀ s : ℝ, 1 < s → s < 1 + δ → |Real.log ‖h s‖| ≤ b := by
  have c' : ContinuousAt (fun s : ℝ => h s) 1 := by
    refine ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) (g := h) ?_ Complex.continuous_ofReal.continuousAt
    simpa using c
  have g : ContinuousAt (fun s : ℝ => Real.log ‖h s‖) 1 :=
    ContinuousAt.log c'.norm (by simpa using n0)
  obtain ⟨δ, d0, H⟩ := Metric.continuousAt_iff.1 g 1 one_pos
  refine ⟨δ, d0, |Real.log ‖h ((1 : ℝ) : ℂ)‖| + 1, by positivity, fun s h1 h2 => ?_⟩
  have := H (x := s) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at this
  have a := abs_sub_abs_le_abs_sub (Real.log ‖h s‖) (Real.log ‖h ((1 : ℝ) : ℂ)‖)
  linarith
theorem T_eq {N : ℕ} {x T s : ℝ} (s1 : 1 < s) (e : x / (s - 1) ^ N = Real.exp T) (x0 : 0 ≤ x) :
    T = Real.log x - N * Real.log (s - 1) := by
  have p : 0 < (s - 1) ^ N := pow_pos (by linarith) _
  have x1 : x ≠ 0 := by
    rintro rfl
    rw [zero_div] at e
    exact (Real.exp_pos T).ne e
  have := congrArg Real.log e
  rw [Real.log_exp, Real.log_div x1 p.ne', Real.log_pow] at this
  exact this.symm
theorem lim_eq (N1 N2 N3 : ℕ) (h1 h2 h3 : ℂ → ℂ) (c1 : ContinuousAt h1 1) (c2 : ContinuousAt h2 1) (c3 : ContinuousAt h3 1)
    (n1 : h1 1 ≠ 0) (n2 : h2 1 ≠ 0) (n3 : h3 1 ≠ 0) (T1 T2 T3 : ℝ → ℝ)
    (e1 : ∀ s : ℝ, 1 < s → ‖h1 s‖ / (s - 1) ^ N1 = Real.exp (T1 s))
    (e2 : ∀ s : ℝ, 1 < s → ‖h2 s‖ / (s - 1) ^ N2 = Real.exp (T2 s))
    (e3 : ∀ s : ℝ, 1 < s → ‖h3 s‖ / (s - 1) ^ N3 = Real.exp (T3 s))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ s : ℝ, 1 < s → |T1 s - T2 s| ≤ K + ε * T3 s) : N1 = N2 := by
  obtain ⟨d1, p1, b1, z1, B1⟩ := nb h1 c1 n1
  obtain ⟨d2, p2, b2, z2, B2⟩ := nb h2 c2 n2
  obtain ⟨d3, p3, b3, z3, B3⟩ := nb h3 c3 n3
  have hN : (0 : ℝ) < (N3 : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / (2 * ((N3 : ℝ) + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε * N3 ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ε2 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg N3 : (0 : ℝ) ≤ N3)]
  obtain ⟨K, hK⟩ := hb ε ε0
  by_contra hne
  set δ := min d1 (min d2 d3) with hδ
  have δ0 : 0 < δ := lt_min p1 (lt_min p2 p3)
  set b := b1 + b2 + b3 with hbb
  set R := max (5 * b + 2 * |K| + 1) (-Real.log δ + 1) with hR
  have R1 : 5 * b + 2 * |K| + 1 ≤ R := le_max_left _ _
  have R2 : -Real.log δ + 1 ≤ R := le_max_right _ _
  have R0 : 0 < R := by have := abs_nonneg K; linarith
  have ed : Real.exp (-R) < δ := by
    rw [← Real.lt_log_iff_exp_lt δ0]; linarith
  set s := 1 + Real.exp (-R) with hs
  have s1 : 1 < s := by have := Real.exp_pos (-R); linarith
  have sd : s - 1 = Real.exp (-R) := by rw [hs]; ring
  have ls : Real.log (s - 1) = -R := by rw [sd, Real.log_exp]
  have l1 := T_eq s1 (e1 s s1) (norm_nonneg _)
  have l2 := T_eq s1 (e2 s s1) (norm_nonneg _)
  have l3 := T_eq s1 (e3 s s1) (norm_nonneg _)
  rw [ls] at l1 l2 l3
  have a1 := abs_le.1 (B1 s s1 (by have := min_le_left d1 (min d2 d3); linarith))
  have a2 := abs_le.1 (B2 s s1 (by have := (min_le_right d1 (min d2 d3)).trans (min_le_left d2 d3); linarith))
  have a3 := abs_le.1 (B3 s s1 (by have := (min_le_right d1 (min d2 d3)).trans (min_le_right d2 d3); linarith))
  have k1 := hK s s1
  have kK := le_abs_self K
  have dd : (1 : ℝ) ≤ |(N1 : ℝ) - N2| := by
    have : (1 : ℤ) ≤ |(N1 : ℤ) - N2| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
    exact_mod_cast this
  have big : R ≤ |(N1 : ℝ) - N2| * R := by nlinarith
  have t : (N1 - N2 : ℝ) * R = T1 s - T2 s - Real.log ‖h1 s‖ + Real.log ‖h2 s‖ := by rw [l1, l2]; ring
  have u : |(N1 : ℝ) - N2| * R ≤ |T1 s - T2 s| + 2 * b := by
    have e : |(N1 : ℝ) - N2| * R = |((N1 : ℝ) - N2) * R| := by rw [abs_mul, abs_of_pos R0]
    rw [e, t]
    have f1 := neg_abs_le (T1 s - T2 s)
    have f2 := le_abs_self (T1 s - T2 s)
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have w : ε * T3 s ≤ b / 2 + R / 2 := by
    have hb0 : 0 ≤ b := by linarith
    have x1 : ε * Real.log ‖h3 s‖ ≤ ε * b := mul_le_mul_of_nonneg_left (by linarith [a3.2]) ε0.le
    have x2 : ε * b ≤ 1 / 2 * b := mul_le_mul_of_nonneg_right ε2 hb0
    have x3 : ε * N3 * R ≤ 1 / 2 * R := mul_le_mul_of_nonneg_right ε1 R0.le
    have x4 : ε * T3 s = ε * Real.log ‖h3 s‖ + ε * N3 * R := by rw [l3]; ring
    linarith
  have hb0 : 0 ≤ b := by linarith
  linarith
end UnitaryTraceFormula.EulerProductPoleOrder
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.EulerProductPoleOrder
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec D N uu yy U unitaryNormalisation_unitary f_eq)
open CyclicBaseChange.AsaiFactorProduct (E E0 summable_of_unitary_of_spherical qp)
variable {k : Fld} [NumberField k]
theorem q2 (v : AutomorphicTensorProduct.Pl k) : (2 : ℝ) ≤ SymplecticTransfer.qv v := by
  have h := one_lt_q v
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂] at h ⊢
  have : 1 < Nat.card (𝓞 k ⧸ v.asIdeal) := by exact_mod_cast h
  exact_mod_cast this
theorem term (A B Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (a n ε : ℝ) (ε0 : 0 < ε) (s : ℝ) (x : {v // v ∉ S} × ℕ) (Mx : ℝ) (hM : 0 ≤ Mx)
    (hA : ‖pw (satI A x.1.1) (x.2 + 1)‖ ≤ a) (hY : ‖pw (satI Y x.1.1) (x.2 + 1)‖ ≤ n)
    (hs : satI A x.1.1 = satI B x.1.1 ∨ SymplecticTransfer.qv x.1.1 ^ (-(((x.2 : ℝ) + 1) * s)) / ((x.2 : ℝ) + 1) ≤ Mx) :
    ‖c A Y S s x - c B Y S s x‖ ≤ n * (a + 1 / ε) * Mx + n * ε * E B S s x := by
  obtain ⟨v, m⟩ := x
  simp only at hA hY hs
  have a0 : 0 ≤ a := (norm_nonneg _).trans hA
  have n0 : 0 ≤ n := (norm_nonneg _).trans hY
  have e0 := E0 B S s (v, m)
  have R0 : 0 ≤ n * (a + 1 / ε) * Mx + n * ε * E B S s (v, m) := by positivity
  rcases hs with hs | hs
  · have : c A Y S s (v, m) = c B Y S s (v, m) := by simp only [c, hs]
    rw [this, sub_self, norm_zero]; exact R0
  · have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) := (Real.rpow_pos_of_pos (qp v.1) _).le
    have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set W := SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) / ((m : ℝ) + 1) with hW
    have W0 : 0 ≤ W := by positivity
    set p := pw (satI A v.1) (m + 1) with hp
    set r := pw (satI B v.1) (m + 1) with hr
    set t := pw (satI Y v.1) (m + 1) with ht
    have e : c A Y S s (v, m) - c B Y S s (v, m) = ((p * t).re - (r * t).re) * W := by
      simp only [c, hW, hp, hr, ht]; ring
    have eE : E B S s (v, m) = ‖r‖ ^ 2 * W := by
      simp only [E, hW, hr]; ring
    have b1 : |(p * t).re| ≤ a * n := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul hA hY (norm_nonneg _) a0)
    have b2 : |(r * t).re| ≤ ‖r‖ * n := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hY (norm_nonneg _))
    have b3 : ‖r‖ ≤ ε * ‖r‖ ^ 2 + 1 / ε := by
      have h : 0 ≤ (ε * ‖r‖ - 1) ^ 2 / ε + ‖r‖ := by positivity
      have e' : (ε * ‖r‖ - 1) ^ 2 / ε + ‖r‖ = ε * ‖r‖ ^ 2 + 1 / ε - ‖r‖ := by field_simp; ring
      linarith
    have b4 : |(p * t).re - (r * t).re| ≤ n * (a + 1 / ε) + n * ε * ‖r‖ ^ 2 := by
      have := abs_sub (p * t).re (r * t).re
      have g : ‖r‖ * n ≤ (ε * ‖r‖ ^ 2 + 1 / ε) * n := mul_le_mul_of_nonneg_right b3 n0
      nlinarith
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg W0, eE]
    calc |(p * t).re - (r * t).re| * W ≤ (n * (a + 1 / ε) + n * ε * ‖r‖ ^ 2) * W := mul_le_mul_of_nonneg_right b4 W0
      _ = n * (a + 1 / ε) * W + n * ε * (‖r‖ ^ 2 * W) := by ring
      _ ≤ n * (a + 1 / ε) * Mx + n * ε * (‖r‖ ^ 2 * W) := by
        have : 0 ≤ n * (a + 1 / ε) := by positivity
        have := mul_le_mul_of_nonneg_left hs this
        linarith
theorem cmp (A B Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (a n ε : ℝ) (ε0 : 0 < ε) (s : ℝ) (M : {v // v ∉ S} × ℕ → ℝ) (hM : Summable M) (M0 : ∀ p, 0 ≤ M p)
    (sA : Summable (c A Y S s)) (sB : Summable (c B Y S s)) (sE : Summable (E B S s))
    (h : ∀ x, ‖c A Y S s x - c B Y S s x‖ ≤ n * (a + 1 / ε) * M x + n * ε * E B S s x) :
    |(∑' p, c A Y S s p) - ∑' p, c B Y S s p| ≤ n * (a + 1 / ε) * (∑' p, M p) + n * ε * ∑' p, E B S s p := by
  rw [← sA.tsum_sub sB, ← Real.norm_eq_abs, ← tsum_mul_left, ← tsum_mul_left, ← (hM.mul_left _).tsum_add (sE.mul_left _)]
  exact tsum_of_norm_bounded ((hM.mul_left _).add (sE.mul_left _)).hasSum h
theorem card_satake_eq_rank₃ (I : In) {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (g : SphI X v) : Multiset.card (satI X v) = rank X := by
  rw [satI, Multiset.card_bind, rank]
  congr 1
  exact Multiset.map_congr rfl fun π hπ => BaseChangeAndInduction.UnitarityOfLifts.card_sat I.glob π.f π.2 v (g π hπ)
theorem sat_sub {X : Isob k} {π : CF k} (h : π ∈ X) {v : AutomorphicTensorProduct.Pl k} {z : ℂ} (hz : z ∈ sat (π.f.loc v)) : z ∈ satI X v :=
  Multiset.mem_bind.2 ⟨π, h, hz⟩
theorem innerProduct_singleton_eq_count₂ (X : Isob k) (π : CF k) : BaseChangeAndInduction.ipI X {π} = X.count π := by
  rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm]; simp [BaseChangeAndInduction.ipI]
theorem rank_zero {C : Isob k} (h : rank C = 0) : C = 0 := by
  induction C using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    exfalso
    rw [rank, Multiset.map_cons, Multiset.sum_cons] at h
    have : 0 < a.rk := a.2
    omega
theorem norm_multiset_prod_eq_one₂ (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self _ _), one_mul]
    exact ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
theorem norm_prod_map_mul (s : Multiset ℂ) (c : ℂ) : ‖(s.map (· * c)).prod‖ = ‖s.prod‖ * ‖c‖ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, ih, Multiset.card_cons, norm_mul, norm_mul, pow_succ]
    ring
section cm
variable [IsCMField k]
theorem cnt (I : In) {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (S : Finset (AutomorphicTensorProduct.Pl k)) (gA : ∀ v ∉ S, SphI A v) (gB : ∀ v ∉ S, SphI B v)
    (hA : ∀ v ∉ S, ∀ x ∈ satI A v, ‖x‖ = 1) (hs : ∀ v ∉ S, Split v → satI A v = satI B v) (d : AutomorphicTensorProduct.Pl k → ℝ) (hd : Summable d) (d0 : ∀ v, 0 ≤ d v)
    (hq : ∀ v ∉ S, ¬ Split v → (SymplecticTransfer.qv v : ℝ)⁻¹ ≤ d v) {π : CF k} (hπ : π ∈ A) : A.count π = B.count π := by
  have uπ : AutomorphicTensorProduct.Unit ({π} : Isob k) := fun ρ h => by rw [Multiset.mem_singleton.1 h]; exact uA π hπ
  have gπ : ∀ v ∉ S, SphI ({π} : Isob k) v := fun v hv ρ h => by rw [Multiset.mem_singleton.1 h]; exact gA v hv π hπ
  set Y : Isob k := ({π} : Isob k).map D with hY
  have uY : AutomorphicTensorProduct.Unit Y := BaseChangeAndInduction.UnitarityOfLifts.unit_D _ uπ
  have uBD : AutomorphicTensorProduct.Unit (B.map D) := BaseChangeAndInduction.UnitarityOfLifts.unit_D _ uB
  have gY : ∀ v ∉ S, SphI Y v := fun v hv => (spherical_dual_and_satake_eq_map_conj I uπ (gπ v hv)).1
  have gBD : ∀ v ∉ S, SphI (B.map D) v := fun v hv => (spherical_dual_and_satake_eq_map_conj I uB (gB v hv)).1
  have hb : ∀ v ∉ S, ∀ b ∈ satI Y v, ‖b‖ = 1 := fun v hv b hb => by
    rw [(spherical_dual_and_satake_eq_map_conj I uπ (gπ v hv)).2] at hb
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
    have : z ∈ sat (π.f.loc v) := by simpa [satI] using hz
    rw [RCLike.norm_conj]
    exact hA v hv z (sat_sub hπ this)
  obtain ⟨h1, c1, n1, P1⟩ := lXY I A Y uA uY S gA gY
  obtain ⟨h2, c2, n2, P2⟩ := lXY I B Y uB uY S gB gY
  obtain ⟨h3, c3, n3, P3⟩ := lXY I B (B.map D) uB uBD S gB gBD
  have nrm : ∀ (h : ℂ → ℂ) (N : ℕ) (s : ℝ), 1 < s → ‖h s / ((s : ℂ) - 1) ^ N‖ = ‖h s‖ / (s - 1) ^ N := fun h N s hs => by
    rw [norm_div, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have L := lim_eq _ _ _ h1 h2 h3 c1 c2 c3 n1 n2 n3 (fun s => ∑' p, c A Y S s p) (fun s => ∑' p, c B Y S s p) (fun s => ∑' p, E B S s p)
    (fun s hs => by rw [← nrm _ _ _ hs]; exact T_norm I uA uY S gA gY hb s hs (P1 s (by simpa using hs)))
    (fun s hs => by rw [← nrm _ _ _ hs]; exact T_norm I uB uY S gB gY hb s hs (P2 s (by simpa using hs)))
    (fun s hs => by rw [← nrm _ _ _ hs]; exact Q_norm I uB S gB s hs (P3 s (by simpa using hs)))
    ?_
  · rw [hY, BaseChangeAndInduction.UnitarityOfLifts.N_dual, BaseChangeAndInduction.UnitarityOfLifts.N_dual, innerProduct_singleton_eq_count₂, innerProduct_singleton_eq_count₂] at L
    exact L
  intro ε ε0
  set a : ℝ := (rank A : ℝ) with ha
  set n : ℝ := (π.rk : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set ε' : ℝ := ε / (n + 1) with hε'
  have ε'0 : 0 < ε' := by positivity
  have nε : n * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  let M : {v // v ∉ S} × ℕ → ℝ := fun x => d x.1.1 * (1 / 2) ^ x.2
  have hM : Summable M := Summable.mul_of_nonneg (f := fun v : {v // v ∉ S} => d v.1) (g := fun m : ℕ => ((1 : ℝ) / 2) ^ m)
    (hd.comp_injective Subtype.val_injective) (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun v => d0 _) (fun m => by positivity)
  have M0 : ∀ p, 0 ≤ M p := fun p => mul_nonneg (d0 _) (by positivity)
  refine ⟨n * (a + 1 / ε') * ∑' p, M p, fun s s1 => ?_⟩
  have C := cmp A B Y S a n ε' ε'0 s M hM M0 (c_sum I uA uY S gA gY s s1) (c_sum I uB uY S gB gY s s1) (summable_of_unitary_of_spherical I uB S gB s s1) fun x => ?_
  · have e0 : 0 ≤ ∑' p, E B S s p := tsum_nonneg (E0 B S s)
    have := mul_le_mul_of_nonneg_right nε e0
    exact C.trans (by linarith)
  · obtain ⟨v, m⟩ := x
    refine term A B Y S a n ε' ε'0 s (v, m) (M (v, m)) (M0 _) ?_ ?_ ?_
    · have := norm_powerSum_le_card₃ _ (hA v.1 v.2) (m + 1)
      rwa [card_satake_eq_rank₃ I (gA v.1 v.2)] at this
    · have := norm_powerSum_le_card₃ _ (hb v.1 v.2) (m + 1)
      rw [card_satake_eq_rank₃ I (gY v.1 v.2)] at this
      simpa [rank, hY, D, hn] using this
    · by_cases sp : Split v.1
      · exact Or.inl (hs v.1 v.2 sp)
      · refine Or.inr ?_
        have q1 := one_lt_q v.1
        have q0 := qp v.1
        have qq := q2 v.1
        have m0 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) := (Real.rpow_pos_of_pos q0 _).le
        have i0 : 0 ≤ (SymplecticTransfer.qv v.1)⁻¹ := by positivity
        have i2 : (SymplecticTransfer.qv v.1)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) qq
        have l1 : SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) ≤ ((SymplecticTransfer.qv v.1)⁻¹) ^ (m + 1) := by
          rw [← rp q0]
          refine pow_le_pow_left₀ (Real.rpow_pos_of_pos q0 _).le ?_ _
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
        calc SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) / ((m : ℝ) + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s)) := div_le_self y0 m0
          _ ≤ ((SymplecticTransfer.qv v.1)⁻¹) ^ (m + 1) := l1
          _ = (SymplecticTransfer.qv v.1)⁻¹ * ((SymplecticTransfer.qv v.1)⁻¹) ^ m := pow_succ' _ _
          _ ≤ d v.1 * (1 / 2) ^ m := mul_le_mul (hq v.1 v.2 sp) (pow_le_pow_left₀ i0 i2 m) (pow_nonneg i0 m) (d0 _)
theorem unitary_of_satake_eq_at_split (I : In) {A B : Isob k} (S : Finset (AutomorphicTensorProduct.Pl k)) (gA : ∀ v ∉ S, SphI A v) (hA : ∀ v ∉ S, ∀ x ∈ satI A v, ‖x‖ = 1)
    (hs : ∀ v ∉ S, Split v → satI A v = satI B v) : AutomorphicTensorProduct.Unit B := by
  intro σ hσ
  have hG := I.glob
  have hE := I.exp
  obtain ⟨v, hv, vS, sph⟩ : ∃ v, Split v ∧ v ∉ S ∧ SphI ({U σ} : Isob k) v := by
    have f := Set.infinite_iff_frequently_cofinite.1 (split_infinite k)
    obtain ⟨v, a, b, c⟩ := (f.and_eventually (S.finite_toSet.eventually_cofinite_notMem.and (sph_ev I ({U σ} : Isob k)))).exists
    exact ⟨v, a, b, c⟩
  have hu : ((uu σ).loc v).Sph := sph (U σ) (Multiset.mem_singleton_self _)
  obtain ⟨-, s2⟩ := BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation hG hE σ v hu
  set c : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (-(yy σ : ℂ)) with hc
  have z1 : ∀ z ∈ sat (σ.f.loc v), ‖z‖ = 1 := fun z hz => hA v vS z (by rw [hs v vS hv]; exact sat_sub hσ hz)
  have p1 := norm_multiset_prod_eq_one₂ _ z1
  have ne : ∀ a ∈ sat ((uu σ).loc v), a ≠ 0 := fun a ha e => by
    have := z1 (a * c) (by rw [s2]; exact Multiset.mem_map_of_mem _ ha)
    simp [e] at this
  have p2 := CMBaseChange.nprod _ (BaseChangeAndInduction.UnitarityOfLifts.sat_conj hE (uu σ) σ.2 (unitaryNormalisation_unitary σ) v hu) ne
  rw [s2, norm_prod_map_mul, p2, one_mul, BaseChangeAndInduction.UnitarityOfLifts.card_sat hG (uu σ) σ.2 v hu, hc, norm_q] at p1
  have p3 := (pow_eq_one_iff_of_nonneg (Real.rpow_pos_of_pos (qp v) _).le σ.2.ne').1 p1
  have p4 := congrArg Real.log p3
  rw [Real.log_rpow (qp v), Real.log_one] at p4
  have lq : 0 < Real.log (SymplecticTransfer.qv v) := Real.log_pos (one_lt_q v)
  have y0 : yy σ = 0 := by
    have : (-((yy σ : ℂ)).re) = 0 := (mul_eq_zero.1 p4).resolve_right lq.ne'
    simpa using this
  have e := f_eq σ
  rw [y0, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero] at e
  show σ.f.Unitary
  rw [e]
  exact unitaryNormalisation_unitary σ
theorem core (I : In) {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (tA : ∀ π ∈ A, IsTemperedAlmostEverywhere₃ ({π} : Isob k))
    (h : ∀ᶠ v in cofinite, Split v → satI A v = satI B v) : A = B := by
  obtain ⟨D0, d, hd, d0, hq⟩ := exists_summable_majorant_nonsplit (k := k)
  have hT : ∀ᶠ v in cofinite, ∀ x ∈ satI A v, ‖x‖ = 1 := by
    have : ∀ᶠ v in cofinite, ∀ π ∈ A.toFinset, Tp ({π} : Isob k) v :=
      (Filter.eventually_all_finset _).2 fun π hπ => tA π (Multiset.mem_toFinset.1 hπ)
    filter_upwards [this] with v hv x hx
    obtain ⟨π, hπ, hz⟩ := Multiset.mem_bind.1 hx
    exact (hv π (Multiset.mem_toFinset.2 hπ)).2 x (by simpa [satI] using hz)
  have all := (sph_ev I A).and ((sph_ev I B).and (hT.and h))
  set S : Finset (AutomorphicTensorProduct.Pl k) := (eventually_cofinite.1 all).toFinset ∪ D0 with hS
  have gS : ∀ v ∉ S, SphI A v ∧ SphI B v ∧ (∀ x ∈ satI A v, ‖x‖ = 1) ∧ (Split v → satI A v = satI B v) := fun v hv => by
    by_contra hn
    exact hv (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hn))
  have uB : AutomorphicTensorProduct.Unit B := unitary_of_satake_eq_at_split I S (fun v hv => (gS v hv).1) (fun v hv => (gS v hv).2.2.1) (fun v hv => (gS v hv).2.2.2)
  have hc : ∀ π ∈ A, A.count π = B.count π := fun π hπ =>
    cnt I uA uB S (fun v hv => (gS v hv).1) (fun v hv => (gS v hv).2.1) (fun v hv => (gS v hv).2.2.1) (fun v hv => (gS v hv).2.2.2) d hd d0
      (fun v hv => hq v fun m => hv (Finset.mem_union_right _ m)) hπ
  have le : A ≤ B := Multiset.le_iff_count.2 fun π => by
    by_cases hπ : π ∈ A
    · exact (hc π hπ).le
    · rw [Multiset.count_eq_zero_of_notMem hπ]; exact Nat.zero_le _
  obtain ⟨v, hv, vS⟩ : ∃ v, Split v ∧ v ∉ S := by
    have f := Set.infinite_iff_frequently_cofinite.1 (split_infinite k)
    exact (f.and_eventually S.finite_toSet.eventually_cofinite_notMem).exists
  have rk : rank A = rank B := by
    rw [← card_satake_eq_rank₃ I (gS v vS).1, ← card_satake_eq_rank₃ I (gS v vS).2.1, (gS v vS).2.2.2 hv]
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 le
  have r0 : rank C = 0 := by
    rw [hC] at rk
    simp only [rank, Multiset.map_add, Multiset.sum_add] at rk ⊢
    omega
  rw [hC, rank_zero r0, add_zero]
end cm
end UnitaryTraceFormula.EulerProductPoleOrder
end
end
