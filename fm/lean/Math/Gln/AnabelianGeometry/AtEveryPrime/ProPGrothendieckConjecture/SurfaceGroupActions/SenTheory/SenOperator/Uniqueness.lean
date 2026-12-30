import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E]

theorem norm_padicInt_coe_le_inv_prime_sq_atEveryPrime {x : ℤ_[p]} (hx : ‖x‖ < (p : ℝ)⁻¹) : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := norm_coe_le_inv_prime_pow_two_of_norm_lt hx

theorem exp_zC_eq_zC_iff_atEveryPrime (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p) {l c : ℤ_[p]} (h : ‖l‖ < (p : ℝ)⁻¹) : exp (zC p l) = zC p c ↔ exp (l : ℚ_[p]) = c := by
  have := map_exp_of_continuous_atEveryPrime ex hp (by simp) (by simp) (algebraMap ℚ_[p] ℂ_[p]) (continuous_algebraMap _ _) (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime h) (by simpa using norm_padicInt_coe_le_inv_prime_sq_atEveryPrime h)
  show exp (algebraMap ℚ_[p] ℂ_[p] l) = algebraMap ℚ_[p] ℂ_[p] c ↔ _
  rw [← this, (algebraMap ℚ_[p] ℂ_[p]).injective.eq_iff]

end

section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (V : X.ValuationRings) {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p])

def IsExponentialBasisAtEveryPrime (P : (Mx (Fin d) ℂ_[p])ˣ) (A : Mx (Fin d) ℂ_[p]) : Prop :=
  EventuallyInStabilizer X V fun s => ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (X.χ s : ℤ_[p]) → unU X ρ s * X.res s • P.1 = P * exp ((l : ℚ_[p]) • A)
variable {X V ρ}

theorem eventuallyInStabilizer_exists_small_exp_eq_chi_atEveryPrime (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p) {ε : ℝ} (h : 0 < ε) : EventuallyInStabilizer X V fun s => ∃ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ ∧ exp (l : ℚ_[p]) = (X.χ s : ℤ_[p]) ∧ ‖l‖ ≤ ε := by
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p h
  refine ⟨{X.c (X.ζ (m + 2))}, Set.finite_singleton _, fun s hs _ => ?_⟩
  have e := mem_Fx_iff_forall_apply_eq.1 hs _ rfl
  have z := (X.ep (m + 2)).1
  have p1 : 1 < p ^ (m + 2) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  rw [← c_res_eq_apply_c, X.c.injective.eq_iff, padicCyclotomicChar_bar _ _ z.pow_eq_one] at e
  have e1 := z.pow_inj (ZMod.val_lt _) p1 (e.trans (pow_one _).symm)
  have e2 : (p : ℤ_[p]) ^ (m + 2) ∣ (X.χ s : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact (ZMod.val_eq_one p1 _).1 e1
  obtain ⟨l, a, b, c⟩ := exp_log_atEveryPrime ex hp ((pow_dvd_pow _ (by omega)).trans e2)
  exact ⟨l, a, b, c ▸ ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (by omega)).trans e2))).trans hm.le⟩

theorem senOperator_iff_exists_isExponentialBasis_atEveryPrime (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p) {Θ : Mx (Fin d) ℂ_[p]} : X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ ↔ ∃ (P : (Mx (Fin d) ℂ_[p])ˣ) (A : Mx (Fin d) ℂ_[p]), Θ * P = P * A ∧ IsExponentialBasisAtEveryPrime X V ρ P A := by
  have e : ∀ l : ℤ_[p], zC p l • Θ = (l : ℚ_[p]) • Θ := fun l => Matrix.ext fun i j => (Algebra.smul_def (l : ℚ_[p]) (Θ i j)).symm
  constructor
  · rintro ⟨P, h⟩
    let Q : (Mx (Fin d) ℂ_[p])ˣ := P
    have q : Θ * Q = Q * (Q⁻¹.1 * (Θ * Q)) := (Units.mul_inv_cancel_left _ _).symm
    refine ⟨Q, _, q, EventuallyInStabilizer.mono h fun s k l a b => ?_⟩
    rw [← exp_smul_mul_unit_eq_unit_mul_exp_smul Q q, ← e]
    exact k l a ((exp_zC_eq_zC_iff_atEveryPrime ex hp a).2 b)
  · rintro ⟨P, A, q, h⟩
    refine ⟨P, EventuallyInStabilizer.mono h fun s k l a b => ?_⟩
    have := k l a ((exp_zC_eq_zC_iff_atEveryPrime ex hp a).1 b)
    rw [← exp_smul_mul_unit_eq_unit_mul_exp_smul P q, ← e] at this
    exact this

theorem eventually_res_smul_eq_of_isExponentialBasis_atEveryPrime (ex : PadicExponentialAtEveryPrime) (ev : PlaceValuesAndConjugacyAtEveryPrime) (tb : TateBound₃AtEveryPrime) (hp : 2 ≤ p) {S} (r : X.IsFixingGroupRep S ρ) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {P A} (h : IsExponentialBasisAtEveryPrime X V ρ P A) : EventuallyInStabilizer X V fun s => X.res s • A = A := by
  have p0 : (0 : ℝ) < ((p : ℝ)⁻¹ ^ 2) := inv_prime_pow_two_pos
  obtain ⟨ε, ε0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A p0
  obtain ⟨T, hT, k⟩ := (h.and (eventuallyInStabilizer_exists_small_exp_eq_chi_atEveryPrime ex hp ε0)).and (R := fun s => s ∈ X.PointwiseFixingSubgroup S) ⟨S, r.1, fun _ a _ => a⟩
  obtain ⟨U, hU⟩ := ((ev p X hp).1 V v).2.2.2 T hT
  obtain ⟨M, hM⟩ := tb p hp U
  obtain ⟨g, g1, g2, -⟩ := hM 1 one_pos
  obtain ⟨t, t1, t2, rfl⟩ := hU g g1.1
  refine ⟨T, hT, fun s s1 s2 => ?_⟩
  obtain ⟨⟨a1, l, l1, l2, l3⟩, a2⟩ := k s s1 s2
  obtain ⟨⟨b1, m, m1, m2, m3⟩, b2⟩ := k t t1 t2
  have m0 : (m : ℚ_[p]) ≠ 0 := fun z => g2 (Units.ext (Subtype.ext (by rw [z, exp_zero] at m2; exact m2.symm)))
  have c := (k (s * t) (mul_mem s1 t1) (by rw [mul_smul, t2, s2])).1.1 (l + m) ((PadicInt.nonarchimedean _ _).trans_lt (max_lt l1 m1)) (by
    rw [PadicInt.coe_add, ((ex p ℚ_[p] hp (by simp)).1 _ _ (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime l1) (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime m1)).2.2 (Commute.all _ _), l2, m2, map_mul]; rfl)
  have u : unU X ρ (s * t) = unU X ρ s * unU X ρ t := by
    unfold unU; rw [r.2.2.1 s a2 t b2]; exact Matrix.map_mul
  rw [u, map_mul, mul_smul, mul_assoc, ← galois_smul_unU (X.res s) t, ← smul_mul', b1 m m1 m2, smul_mul', ← mul_assoc, a1 l l1 l2, PadicInt.coe_add, add_smul,
    ((ex p _ hp norm_one_matrix_le_one).1 _ _ (hε l l3) (hε m m3)).2.2 (((Commute.refl A).smul_left _).smul_right _), mul_assoc, Units.mul_right_inj,
    (exp_unit_atEveryPrime ex hp norm_one_matrix_le_one (hε l l3)).mul_right_inj, act_exp_atEveryPrime ex hp norm_one_matrix_le_one norm_galois_smul_matrix _ (hε m m3)] at c
  have := ((ex p _ hp norm_one_matrix_le_one).1 _ _ ((norm_galois_smul_matrix (X.res s) _).trans_le (hε m m3)) (hε m m3)).2.1
  rw [c, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, act_smul norm_galois_smul_matrix] at this
  exact smul_right_injective _ m0 this

theorem isExponentialBasis_intertwine_atEveryPrime (ex : PadicExponentialAtEveryPrime) (dc : Decompletion₂) (ev : PlaceValuesAndConjugacyAtEveryPrime) (tb : TateBound₃AtEveryPrime) (hp : 2 ≤ p) {S} (r : X.IsFixingGroupRep S ρ) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {P A Q B} (h : IsExponentialBasisAtEveryPrime X V ρ P A) (h' : IsExponentialBasisAtEveryPrime X V ρ Q B) :
    A * (P⁻¹ * Q).1 = (P⁻¹ * Q).1 * B := by
  have p0 : (0 : ℝ) < ((p : ℝ)⁻¹ ^ 2) := inv_prime_pow_two_pos
  obtain ⟨T, hT, k⟩ := (h.and h').and ((eventually_res_smul_eq_of_isExponentialBasis_atEveryPrime ex ev tb hp r v h).and (eventually_res_smul_eq_of_isExponentialBasis_atEveryPrime ex ev tb hp r v h'))
  obtain ⟨U, hU⟩ := ((ev p X hp).1 V v).2.2.2 T hT
  obtain ⟨M, hM⟩ := tb p hp U
  obtain ⟨b, rfl⟩ : ∃ b, Q = P * b := ⟨P⁻¹ * Q, (mul_inv_cancel_left _ _).symm⟩
  rw [inv_mul_cancel_left]
  have q : ∀ σ ∈ U, σ • A = A ∧ σ • B = B ∧ ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (padicCyclotomicChar σ : ℤ_[p]) → exp ((l : ℚ_[p]) • A) * σ • b.1 = b * exp ((l : ℚ_[p]) • B) := fun σ hσ => by
    obtain ⟨s, s1, s2, rfl⟩ := hU σ hσ
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := k s s1 s2
    refine ⟨a3, a4, fun l l1 l2 => ?_⟩
    have := a2 l l1 l2
    rwa [Units.val_mul, smul_mul', ← mul_assoc, a1 l l1 l2, mul_assoc, mul_assoc, Units.mul_right_inj] at this
  set c := max M 1 with hc
  have c1 : 1 ≤ c := le_max_right _ _
  set δ := min ((p : ℝ)⁻¹ ^ 2) (1 / (c ^ 2 + 1)) with hδ
  have δ0 : 0 < δ := lt_min p0 (by positivity)
  have δ1 : δ ≤ ((p : ℝ)⁻¹ ^ 2) := min_le_left _ _
  have δ2 : c ^ 2 * δ < 1 := by
    have : δ ≤ 1 / (c ^ 2 + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  obtain ⟨ε, ε0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A δ0
  obtain ⟨η, η0, hη⟩ := exists_pos_forall_norm_smul_le (p := p) B δ0
  obtain ⟨g, g1, g2, g3, sl⟩ := hM (min ((p : ℝ)⁻¹ ^ 2) (min ε η)) (by positivity)
  simp only [lt_min_iff] at g3
  obtain ⟨l, l1, l2, l3⟩ := exp_log_atEveryPrime ex hp (prime_sq_dvd_iff_norm_le_inv_prime_pow_two.2 g3.1.le)
  have l0 : (l : ℚ_[p]) ≠ 0 := fun z => g2 (Units.ext (Subtype.ext (by rw [z, exp_zero] at l2; exact l2.symm)))
  have nA := hε l (l3 ▸ g3.2.1.le)
  have nB := hη l (l3 ▸ g3.2.2.le)
  set H := U.1 ⊓ padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker with hH
  have sl' : KernelImageSplittingBound nb g (FixedElements₂ H (Set.univ : Set ℂ_[p])) c := ⟨fun f hf N hN => by
    obtain ⟨a, a1, y, y1, e1, e2, e3, e4⟩ := sl.1 f hf N hN
    have : M * N ≤ c * N := mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg f).trans hN)
    exact ⟨a, a1, y, y1, e1, e2, le_trans e3 this, le_trans e4 this⟩, sl.2⟩
  have fe : ∀ x : Mx (Fin d) ℂ_[p], ‖(l : ℚ_[p]) • x‖ ≤ δ → ∀ t : padicAbsGaloisGroup p, t • x = x → t • exp ((l : ℚ_[p]) • x) = exp ((l : ℚ_[p]) • x) := fun x n t f => by
    rw [act_exp_atEveryPrime ex hp norm_one_matrix_le_one norm_galois_smul_matrix t (n.trans δ1), act_smul norm_galois_smul_matrix, f]
  have e := (q g g1.1).2.2 l l1 l2
  have := (dc _ _ norm_one_matrix_le_one norm_galois_smul_matrix (fixedSubringOfSubgroup _ H) g c δ (isClosed_fixedRing_of_isometry norm_galois_smul_matrix H) (fun x hx => ⟨trivial, fun t ht => by
      rw [← mul_smul, show t * g = g * (g⁻¹ * t * g) by group, mul_smul, hx.2 _ ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ g1) ht.1) g1, by
        simpa using (MonoidHom.normal_ker padicCyclotomicChar).conj_mem t ht.2 g⁻¹⟩]⟩) (Mx.sl (by positivity) sl') c1 δ2).2
    _ ⟨trivial, fun t ht => fe A nA t (q t ht.1.1).1⟩ _ ⟨trivial, fun t ht => fe B nB t (q t ht.1.1).2.1⟩ b ⟨trivial, fun t ht => by
      simpa using (q t ht.1.1).2.2 0 (by simp [(Fact.out : p.Prime).pos]) (by simp [MonoidHom.mem_ker.1 ht.2])⟩
    ((exp_norm_atEveryPrime ex hp norm_one_matrix_le_one (nA.trans δ1)).trans_le nA) ((exp_norm_atEveryPrime ex hp norm_one_matrix_le_one (nB.trans δ1)).trans_le nB) (fe A nA g (q g g1.1).1) (fe B nB g (q g g1.1).2.1) e
  rw [this] at e
  have y := (ey_holds₂_atEveryPrime p _ hp norm_one_matrix_le_one _ (nB.trans δ1)).1 _ b.1 (nA.trans δ1)
  rw [e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, mul_smul_comm, smul_mul_assoc] at y
  exact (smul_right_injective _ l0 y).symm

theorem senOperator_at_valuation_unique_atEveryPrime (ex : PadicExponentialAtEveryPrime) (dc : Decompletion₂) (ev : PlaceValuesAndConjugacyAtEveryPrime) (tb : TateBound₃AtEveryPrime) (hp : 2 ≤ p) {S} (r : X.IsFixingGroupRep S ρ) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {Θ Ξ : Mx (Fin d) ℂ_[p]} (h : X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ) (h' : X.IsSenOperatorAtValuationAtEveryPrime ρ V Ξ) : Θ = Ξ := by
  obtain ⟨P, A, a, h⟩ := (senOperator_iff_exists_isExponentialBasis_atEveryPrime ex hp).1 h
  obtain ⟨Q, B, b, h'⟩ := (senOperator_iff_exists_isExponentialBasis_atEveryPrime ex hp).1 h'
  have := congrArg (P.1 * ·) (isExponentialBasis_intertwine_atEveryPrime ex dc ev tb hp r v h h')
  simp only [← mul_assoc, ← a] at this
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel_left, ← b, Units.mul_left_inj] at this

end

end ProPGrothendieck.SenTheoryCharts
