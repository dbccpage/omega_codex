import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise

theorem c3_tr {Q F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Field F] (af : Q →* RingAut F) (hO : ∀ z, IsOpen {f | af f z = z})
    (R : Subring F) (hR : ∀ d, ∀ a ∈ R, af d a ∈ R) (P P' : Ideal R) [P.IsPrime] [P'.IsPrime] (h : ∀ a : R, (∀ d, af d a = a) → (a ∈ P ↔ a ∈ P')) : ∃ d, ∀ a ∈ P, (⟨_, hR d a.1 a.2⟩ : R) ∈ P' := by
  let _ := MulSemiringAction.compHom F af
  have : IsInvariantSubring Q R := ⟨fun d a m => hR d a m⟩
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul Q R := continuousSMul_iff_stabilizer_isOpen.2 fun a => by
    convert hO a using 1
    exact Set.ext fun d => Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring R Q) R Q := ⟨fun b o => ⟨⟨b, o⟩, rfl⟩⟩
  obtain ⟨d, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subring R Q) (G := Q) P P' (Ideal.ext fun a => h a fun d => congrArg Subtype.val (a.2 d))
  exact ⟨d, fun a m => Ideal.smul_mem_pointwise_smul d a P m⟩

theorem c3_hs {K : Type} [NormedField K] [CompleteSpace K] {c r : ℕ → K} {t : K} {M : ℝ} (t1 : ‖t‖ < 1) (hc : ∀ n, ‖c n‖ ≤ M) (hr : ∀ n, ‖r n‖ ≤ M) (e : ∀ n, r n = c n + t * r (n + 1)) :
    HasSum (fun n => c n * t ^ n) (r 0) := by
  have k : ∀ n, r 0 - ∑ j ∈ Finset.range n, c j * t ^ j = r n * t ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← sub_sub, ih, e n]; ring
  have b : ∀ {a : K} n, ‖a‖ ≤ M → ‖a * t ^ n‖ ≤ M * ‖t‖ ^ n := fun n h => by rw [norm_mul, norm_pow]; gcongr
  refine (hasSum_iff_tendsto_nat_of_summable_norm (((summable_geometric_of_lt_one (norm_nonneg t) t1).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => b n (hc n))).2
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) t1).const_mul M)))
  rw [norm_sub_rev, k]
  exact b n (hr n)

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (W : ValuationSubring F) (R : Subring F)
def fractionsUnitDenominatorAt : Subring F where
  carrier := {a | ∃ b ∈ R, W.valuation b = 1 ∧ a * b ∈ R}
  mul_mem' := fun ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], mul_mul_mul_comm _ b _ c ▸ mul_mem h3 k3⟩
  add_mem' := fun {s t} ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], by
    convert add_mem (mul_mem h3 k1) (mul_mem k3 h1) using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  neg_mem' := fun ⟨b, h1, h2, h3⟩ => ⟨b, h1, h2, by rw [neg_mul]; exact neg_mem h3⟩
structure c3H (z : F → ℂ_[p]) : Prop where
  cm : ∀ c : Qb p, algebraMap _ F c ∈ R
  cs : ∀ c : Qb p, z (algebraMap _ _ c) = c
  ad : ∀ {a b}, a ∈ R → b ∈ R → z (a + b) = z a + z b
  mu : ∀ {a b}, a ∈ R → b ∈ R → z (a * b) = z a * z b
  le : ∀ {a}, a ∈ R → ‖z a‖ ≤ v a
variable {v W R} {z : F → ℂ_[p]} {a b w : F}
theorem mem_fractionsUnitDenominatorAt_of_mem (h : a ∈ R) : a ∈ fractionsUnitDenominatorAt W R := ⟨1, one_mem _, map_one _, by rwa [mul_one]⟩
theorem deriv_div_mem_fractionsUnitDenominatorAt {D : Derivation (Qb p) F F} {e : F} (h : ∀ a ∈ R, D a / e ∈ R) (m : a ∈ fractionsUnitDenominatorAt W R) : D a / e ∈ fractionsUnitDenominatorAt W R := by
  obtain ⟨b, h1, h2, h3⟩ := m
  refine ⟨b * b, mul_mem h1 h1, by simp [h2], ?_⟩
  convert sub_mem (mul_mem (h _ h3) h1) (mul_mem h3 (h _ h1)) using 1
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring
theorem mem_of_mem_fractionsUnitDenominatorAt_of_val_le_one (pt : IsSpecialFibrePoint₂ p v W) (h : ∀ a ∈ R, v a ≤ 1 → a ∈ W) (m : a ∈ fractionsUnitDenominatorAt W R) (o : v a ≤ 1) : a ∈ W := by
  obtain ⟨b, -, h2, h3⟩ := m
  have := (W.valuation_le_one_iff _).2 (h _ h3 (by rwa [map_mul, abv_eq_one_of_valuation_eq_one pt h2, mul_one]))
  rwa [map_mul, h2, mul_one, W.valuation_le_one_iff] at this
namespace c3H
variable (H : c3H v R z)
include H
theorem nat (n : ℕ) : z n = n := by simpa using H.cs n
theorem one : z 1 = 1 := by simpa using H.nat 1
theorem sub (m : a ∈ R) (m' : b ∈ R) : z (a - b) = z a - z b := by rw [eq_sub_iff_add_eq, ← H.ad (sub_mem m m') m', sub_add_cancel]
theorem pow (m : a ∈ R) (n : ℕ) : z (a ^ n) = z a ^ n := by
  induction n with
  | zero => simp [H.one]
  | succ n ih => rw [pow_succ, H.mu (pow_mem m n) m, ih, pow_succ]
theorem ext (pt : IsSpecialFibrePoint₂ p v W) (u : ∀ b ∈ R, W.valuation b = 1 → ‖z b‖ = 1) : ∃ y, c3H v (fractionsUnitDenominatorAt W R) y ∧ ∀ a ∈ R, y a = z a := by
  have u0 : ∀ b ∈ R, W.valuation b = 1 → z b ≠ 0 := fun b m o e => by simpa [e] using u b m o
  have : ∀ a, ∃ r, ∀ b ∈ R, W.valuation b = 1 → a * b ∈ R → r * z b = z (a * b) := fun a => by
    by_cases h : a ∈ fractionsUnitDenominatorAt W R
    · obtain ⟨c, h1, h2, h3⟩ := h
      refine ⟨z (a * c) / z c, fun b k1 _ k3 => ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (u0 c h1 h2), ← H.mu h3 k1, ← H.mu k3 h1, mul_right_comm]
    · exact ⟨0, fun b k1 k2 k3 => (h ⟨b, k1, k2, k3⟩).elim⟩
  choose y hy using this
  have e : ∀ a ∈ R, y a = z a := fun a m => by simpa [H.one] using hy a 1 (one_mem _) (map_one _) (by rwa [mul_one])
  have k : ∀ {b c}, b ∈ R → c ∈ R → W.valuation b = 1 → W.valuation c = 1 → ∀ a r, a * (b * c) ∈ R → z (a * (b * c)) = r * (z b * z c) → y a = r := fun h1 k1 h2 k2 a r m o => by
    rw [← hy a _ (mul_mem h1 k1) (by rw [map_mul, h2, k2, mul_one]) m, H.mu h1 k1] at o
    exact mul_right_cancel₀ (mul_ne_zero (u0 _ h1 h2) (u0 _ k1 k2)) o
  refine ⟨y, ⟨fun c => mem_fractionsUnitDenominatorAt_of_mem (H.cm c), fun c => (e _ (H.cm c)).trans (H.cs c), fun {s t} ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ?_, fun {s t} ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ?_,
    fun {s} ⟨b, h1, h2, h3⟩ => ?_⟩, e⟩
  · have q : (s + t) * (b * c) = s * b * c + t * c * b := by ring
    refine k h1 k1 h2 k2 _ _ (q ▸ add_mem (mul_mem h3 k1) (mul_mem k3 h1)) ?_
    rw [q, H.ad (mul_mem h3 k1) (mul_mem k3 h1), H.mu h3 k1, H.mu k3 h1, ← hy s b h1 h2 h3, ← hy t c k1 k2 k3]; ring
  · refine k h1 k1 h2 k2 _ _ (mul_mul_mul_comm s b t c ▸ mul_mem h3 k3) ?_
    rw [mul_mul_mul_comm, H.mu h3 k3, ← hy s b h1 h2 h3, ← hy t c k1 k2 k3]; ring
  · have := H.le h3
    rwa [← hy s b h1 h2 h3, norm_mul, u b h1 h2, map_mul, abv_eq_one_of_valuation_eq_one pt h2, mul_one, mul_one] at this
variable {r : ℕ → F} {c : ℕ → Qb p} (mw : w ∈ R) (mr : ∀ n, r n ∈ R) (e : ∀ n, r n = algebraMap _ F (c n) + w * r (n + 1))
include mw mr e
theorem stp (n : ℕ) : z (r n) = c n + z w * z (r (n + 1)) := by rw [e n, H.ad (H.cm _) (mul_mem mw (mr _)), H.mu mw (mr _), H.cs]
theorem remainder_and_coeff_le (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (w1 : v w = 1) (w0 : z w = 0) (n : ℕ) : v (r n) ≤ v (r 0) ∧ ‖c n‖ ≤ v (r 0) := by
  have k : ∀ n, ‖c n‖ ≤ v (r n) := fun n => by simpa [H.stp mw mr e n, w0, PadicComplex.norm_extends] using H.le (mr n)
  refine (fun h => ⟨h, (k n).trans h⟩) ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    have := abv_sub_le_of_le_of_le na le_rfl ((vc _).trans_le (k n))
    rw [sub_eq_iff_eq_add'.2 (e n), map_mul, w1, one_mul] at this
    exact this.trans ih
theorem sum {M : ℝ} (w1 : ‖z w‖ < 1) (h : ∀ n, v (r n) ≤ M ∧ ‖c n‖ ≤ M) : HasSum (fun n => (c n : ℂ_[p]) * z w ^ n) (z (r 0)) :=
  c3_hs (r := fun n => z (r n)) w1 (fun n => (PadicComplex.norm_extends p _).trans_le (h n).2) (fun n => (H.le (mr n)).trans (h n).1) (H.stp mw mr e)
end c3H
variable (K : Set (Qb p)) (w) in
def isClosedUnderDivisionWithRemainder (G : Set F) : Prop := ∀ g ∈ G, ∃ c ∈ K, ∃ g' ∈ G, g = algebraMap _ F c + w * g'
theorem c3_seq {K : Set (Qb p)} {G : Set F} (h : isClosedUnderDivisionWithRemainder w K G) (m : a ∈ G) : ∃ (r : ℕ → F) (c : ℕ → Qb p), r 0 = a ∧ ∀ n, r n ∈ G ∧ c n ∈ K ∧ r n = algebraMap _ F (c n) + w * r (n + 1) := by
  choose! c hc g hg e using h
  have : ∀ n, g^[n] a ∈ G := fun n => by
    induction n with
    | zero => exact m
    | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  exact ⟨fun n => g^[n] a, fun n => c (g^[n] a), rfl, fun n => ⟨this n, hc _ (this n), by simp only [Function.iterate_succ_apply']; exact e _ (this n)⟩⟩
theorem c3_cl (K : Subfield (Qb p)) {G : Set F} (hK : ∀ c ∈ K, algebraMap _ F c ∈ G) (h : ∀ g ∈ G, ∃ c ∈ K, ∃ g' ∈ Subring.closure G, g = algebraMap _ F c + w * g') : isClosedUnderDivisionWithRemainder w (K : Set (Qb p)) (Subring.closure G) := fun g m => by
  induction m using Subring.closure_induction with
  | mem g m => exact h g m
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | neg _ _ i => obtain ⟨c, m, g, m', rfl⟩ := i; exact ⟨_, neg_mem m, _, neg_mem m', by rw [map_neg]; ring⟩
  | add _ _ _ _ i j => obtain ⟨c, m, g, m', rfl⟩ := i; obtain ⟨d, n, k, n', rfl⟩ := j; exact ⟨_, add_mem m n, _, add_mem m' n', by rw [map_add]; ring⟩
  | mul _ _ _ o i j =>
    obtain ⟨c, m, g, m', rfl⟩ := i
    obtain ⟨d, n, k, n', rfl⟩ := j
    exact ⟨_, mul_mem m n, _, add_mem (mul_mem m' o) (mul_mem (Subring.subset_closure (hK c m)) n'), by rw [map_mul]; ring⟩
omit [Algebra (Qb p) F] in
theorem c3_fr (na : IsNonarchimedean v) (p1 : v p < 1) (h : v a ≤ 1) (k : ℕ) : v ((a - 1) ^ p ^ k - (a ^ p ^ k - 1)) < 1 := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨a - 1, abv_sub_le_of_le_of_le na h v.map_one.le⟩ : integralElementsSubring₂ na) 1 k
  replace e : (a - 1 + 1) ^ p ^ k = (a - 1) ^ p ^ k + 1 ^ p ^ k + p * (a - 1) * 1 * c := congrArg Subtype.val e
  rw [sub_add_cancel] at e
  rw [e, show ∀ x y : F, x - (x + 1 ^ p ^ k + y - 1) = -y from fun _ _ => by ring, v.map_neg, mul_one, mul_assoc, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) p1 ((integralElementsSubring₂ na).mul_mem (abv_sub_le_of_le_of_le na h v.map_one.le) c.2)
theorem expansion_coeff_mem_finite_extension {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y s : F} (H : dsW v D L y W) (hs : s ∈ chartLocalRing L y W) (hu : IsParameterAt L W s) {e : Qb p} (e0 : e ≠ 0) (m : e • a ∈ chartLocalRing L y W) :
    ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set F), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ (∀ g ∈ G, e • g ∈ chartLocalRing L y W) ∧ isClosedUnderDivisionWithRemainder s (K : Set (Qb p)) G := by
  obtain ⟨φ, r⟩ := H.ser ⟨s, hs⟩ hu
  have := H.finiteDimensional_adjoin_coeff _ hu φ r ⟨_, m⟩
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) e)
  let K := IntermediateField.adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ ⟨_, m⟩)) ⊔ IntermediateField.adjoin ℚ_[p] {e}
  refine ⟨K, {g | ∃ o : e • g ∈ chartLocalRing L y W, ∀ n, PowerSeries.coeff n (φ ⟨_, o⟩) ∈ K}, inferInstance, ⟨m, fun n => (le_sup_left : _ ≤ K) (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩)⟩, fun g o => o.1, ?_⟩
  rintro g ⟨o, k⟩
  obtain ⟨c, b, q⟩ := H.ex ⟨s, hs⟩ hu ⟨_, o⟩
  simp only [q, r] at k
  refine ⟨e⁻¹ * c, mul_mem (inv_mem ((le_sup_right : _ ≤ K) (IntermediateField.mem_adjoin_simple_self _ e))) (by simpa using k 0), e⁻¹ • b.1, ?_, ?_⟩
  · simp only [Set.mem_ofPred, smul_inv_smul₀ e0]
    exact ⟨b.2, fun n => by simpa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using k (n + 1)⟩
  · rw [map_mul, ← Algebra.smul_def, mul_smul_comm, ← smul_add, eq_inv_smul_iff₀ e0]
    exact congrArg Subtype.val q
end ProPGrothendieck.CurveTowers.C
