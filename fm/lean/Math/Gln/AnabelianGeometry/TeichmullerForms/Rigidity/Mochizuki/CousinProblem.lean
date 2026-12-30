import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.MittagLeffler

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField Filter Topology Module

variable (k : Type) {Ω : Type} [NormedField k] [Field Ω] [Algebra k Ω] (t : Ω)

def CousinData.twist (m : ℕ) : Submodule k Ω := (outside k t).toSubmodule.comap (.mulLeft k (t⁻¹ ^ m))

variable {k t} in
theorem CousinData.mem_twist {m : ℕ} {x : Ω} : x ∈ twist k t m ↔ t⁻¹ ^ m * x ∈ outside k t := .rfl

open CousinData

variable [IsAlgClosed k] [IsParameter k t]

theorem exists_complement [CharZero k] [IsFunctionField k Ω] : ∃ z : Fin (genus k Ω) → Ω,
    (inside k t).toSubmodule ⊔ (outside k t).toSubmodule ⊔ .span k (Set.range z) = ⊤ := by
  classical
  set N := (inside k t).toSubmodule ⊔ (outside k t).toSubmodule
  let b := Basis.ofVectorSpace k (Ω ⧸ N)
  choose x hx using fun i => N.mkQ_surjective (b i)
  let I (v : Place k Ω) := ∃ c ∈ Metric.closedBall (0 : k) 1, (t - algebraMap k Ω c)⁻¹ ∉ v.ring
  have (y : Ω) : ∃ a : Place k Ω →₀ Ω, ∀ v, a v - (if I v then y else 0) ∈ v.stalk 0 := by
    refine ⟨.indicator (principalDivisor k y).support fun v _ => if I v then y else 0, fun v => ?_⟩
    by_cases h : v.ord y = 0 <;> by_cases hv : I v <;> simp [h, hv, Place.mem_stalk_of_le]
  choose a ha using this
  have free : LinearIndependent k fun i => (solvable 0).mkQ (a (x i)) := by
    refine linearIndependent_iff'.2 fun s c h => linearIndependent_iff'.1 b.linearIndependent s c ?_
    simp only [← hx, ← map_smul, ← map_sum] at h ⊢
    obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have key (v : Place k Ω) : f - (if I v then ∑ i ∈ s, c i • x i else 0) ∈ v.ring := by
      simpa [smul_sub, Finset.sum_apply', Place.mem_stalk_zero] using
        (v.stalk 0).add_mem (hf v) (Submodule.sum_smul_mem (t := s) _ c fun i _ => ha (x i) v)
    refine (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.mem_sup.2
      ⟨_, fun c hc v hv => ?_, f, fun c hc v hv => ?_, sub_add_cancel _ f⟩
    · simpa [show I v from ⟨c, hc, hv⟩] using neg_mem (key v)
    · simpa [show ¬I v from fun ⟨_, h, h'⟩ => h' (inv_sub_mem_outside t h c hc v hv)] using key v
  obtain ⟨e⟩ : Cardinal.mk (Basis.ofVectorSpaceIndex k (Ω ⧸ N)) ≤ .mk (Fin (genus k Ω)) := by
    refine free.cardinal_le_rank.trans ?_
    rw [rank_quotient_solvable, arithmeticGenus_eq, Divisor.defect, finrank_sections_zero]
    simp
  refine ⟨Function.extend e x 0, (N.map_mkQ_eq_top _).1 (top_unique (b.span_eq.ge.trans (Submodule.span_le.2 ?_)))⟩
  exact Set.range_subset_iff.2 fun i => ⟨x i, Submodule.subset_span ⟨e i, e.injective.extend_apply ..⟩, hx i⟩

namespace CousinData

theorem eventually_mem_twist {e : Ω} (he : e ∈ regular k t .univ) : ∀ᶠ m in atTop, e ∈ twist k t m := by
  obtain ⟨d, hd, h⟩ := exists_linearFactors_mul_mem_regular (k := k) (t := t⁻¹) (S := {0}ᶜ) (x := e)
    fun b hb v hv => he _ trivial v (inv_sub_notMem t hb hv)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t⁻¹ ^ n = d := Submonoid.mem_closure_singleton.1 (by simpa using hd)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [mem_twist, ← pow_sub_mul_pow _ hm, mul_assoc]
  exact mul_mem (pow_mem self_mem_regular _) (regular_antitone (Set.subset_univ _) h)

theorem mem_sections_of_mem_twist [IsFunctionField k Ω] {x : Ω} {m : ℕ} (hu : x ∈ inside k t)
    (hv : x ∈ twist k t m) : x ∈ sections (m • (principalDivisor k t)⁻) := by
  refine mem_sections.2 (or_iff_not_imp_left.2 fun hx v => ?_)
  rw [Finsupp.smul_apply, negPart_principalDivisor_apply, nsmul_eq_mul]
  obtain h | h := inside_or_outside t v
  · have := v.ord_nonneg_iff.2 (h _ hu)
    positivity
  · have := v.ord_nonneg_iff.2 (h _ (mem_twist.1 hv))
    rw [v.ord_mul (pow_ne_zero _ (IsParameter.ne_zero k t⁻¹)) hx, v.ord_pow, v.ord_inv, add_comm] at this
    exact this.trans (by gcongr; exact le_max_left ..)

variable [IsUltrametricDist k]

theorem triangle (x y : Ω) : gaussNorm k t (x + y) ≤ gaussNorm k t x + gaussNorm k t y :=
  (gaussNorm_add_le k t x y).trans (max_le_add_of_nonneg (gaussNorm_nonneg k t x) (gaussNorm_nonneg k t y))

theorem triangle_sum {ι : Type} [Fintype ι] {f : ι → Ω} {K : ι → ℝ} {δ : ℝ}
    (h : ∀ i, gaussNorm k t (f i) ≤ K i * δ) : gaussNorm k t (∑ i, f i) ≤ (∑ i, K i) * δ :=
  (Finset.le_sum_of_subadditive _ ((gaussNorm_eq_zero k t).2 rfl).le (triangle k t) _ f).trans
    ((Finset.sum_le_sum fun i _ => h i).trans (Finset.sum_mul ..).ge)

variable [CharZero k]

theorem exists_bounded_part (U V Z : Submodule k Ω) [FiniteDimensional k Z] (h : Z ≤ U ⊔ V) :
    ∃ K ≥ 0, ∀ z ∈ Z, ∃ u ∈ U, z - u ∈ V ∧ gaussNorm k t u ≤ K * gaussNorm k t z := by
  let b := finBasis k Z
  choose u hu v hv e using fun i => Submodule.mem_sup.1 (h (b i).2)
  choose K pos hK using fun i => exists_norm_apply_le k t Z (b.coord i)
  refine ⟨∑ i, gaussNorm k t (u i) * K i, Finset.sum_nonneg fun i _ => mul_nonneg (gaussNorm_nonneg k t _) (pos i).le,
    fun z hz => ⟨∑ i, b.repr ⟨z, hz⟩ i • u i, U.sum_smul_mem _ fun i _ => hu i, ?_, triangle_sum k t fun i => ?_⟩⟩
  · have := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← e, smul_add, Finset.sum_add_distrib] at this
    exact eq_sub_of_add_eq' this ▸ V.sum_smul_mem _ fun i _ => hv i
  · rw [gaussNorm_smul, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK i _) (gaussNorm_nonneg k t _)

variable [IsFunctionField k Ω]

theorem exists_bound (f : Ω →ₗ[k⟮t⟯] k⟮t⟯) : ∃ K ≥ 0, ∀ x, gaussNorm k t (f x).1 ≤ K * gaussNorm k t x := by
  have := IsFunctionField.finiteDimensional_adjoin (IsParameter.transcendental (k := k) (t := t))
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨y, hy⟩ : ∃ y, ∀ x, f x = Algebra.normalizedTrace k⟮t⟯ Ω (y * x) := by
    obtain ⟨y, rfl⟩ := ((Algebra.traceForm k⟮t⟯ Ω).toDual (traceForm_nondegenerate _ _)).surjective f
    refine ⟨(finrank k⟮t⟯ Ω : k⟮t⟯) • y, fun x => ?_⟩
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_mul_assoc, map_smul,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 finrank_pos.ne')]
    rfl
  have := gaussNorm_nonneg k t y
  refine ⟨‖((finrank k⟮t⟯ Ω).factorial : k)‖⁻¹ * gaussNorm k t y, by positivity, fun x => ?_⟩
  grw [hy, mul_assoc, ← gaussNorm_mul_le]
  exact GaussPoint.normalizedTrace_le k t (s := AdjoinSimple.gen k t) rfl (minpoly.natDegree_le _)

theorem exists_twisted_part : ∃ d, ∃ K ≥ 0, ∀ x, ∃ u ∈ inside k t,
    x - u ∈ twist k t d ∧ gaussNorm k t u ≤ K * gaussNorm k t x := by
  obtain ⟨n, e, f, he, sum⟩ : ∃ (n : ℕ) (e : Fin n → Ω) (f : Fin n → Ω →ₗ[k⟮t⟯] k⟮t⟯),
      (∀ i, e i ∈ regular k t .univ) ∧ ∀ x, ∑ i, e i * f i x = x := by
    have := IsFunctionField.finiteDimensional_adjoin (IsParameter.transcendental (k := k) (t := t))
    let b := finBasis k⟮t⟯ Ω
    choose d hd h₀ h using fun i => exists_polynomial_mul_mem_regular k t (b i)
    refine ⟨_, _, fun i => (⟨d i, algebra_adjoin_le_adjoin k _ (hd i)⟩ : k⟮t⟯)⁻¹ • b.coord i, h,
      fun x => (Finset.sum_congr rfl fun i _ => ?_).trans (b.sum_repr x)⟩
    change d i * b i * ((d i)⁻¹ * b.repr x i) = b.repr x i * b i
    field_simp [h₀ i]
  obtain ⟨d, hd⟩ := (eventually_all.2 fun i => eventually_mem_twist k t (he i)).exists
  choose K pos hK using fun i => exists_bound k t (f i)
  refine ⟨d, ∑ i, gaussNorm k t (e i) * K i,
    Finset.sum_nonneg fun i _ => mul_nonneg (gaussNorm_nonneg k t _) (pos i), fun x => ?_⟩
  choose u hu hv le using fun i => exists_mittagLeffler t (f i x).2
  refine ⟨∑ i, e i * u i, sum_mem fun i _ => mul_mem (regular_antitone (Set.subset_univ _) (he i)) (hu i), ?_,
    triangle_sum k t fun i => ?_⟩
  · rw [← sum x, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [mem_twist, ← mul_sub, ← mul_assoc]
    exact mul_mem (hd i) (hv i)
  · have := gaussNorm_nonneg k t (e i)
    grw [gaussNorm_mul_le, le, hK, mul_assoc]

theorem exists_section_near (m : ℕ) : ∃ K > 0, ∀ u ∈ inside k t, ∀ v ∈ twist k t m,
    ∃ w ∈ sections (m • (principalDivisor k t)⁻), gaussNorm k t (u - w) ≤ K * gaussNorm k t (u - v) := by
  obtain ⟨d, K, hK, split⟩ := exists_twisted_part k t
  obtain ⟨K', hK', part⟩ := exists_bounded_part k t (inside k t).toSubmodule (twist k t m)
    ((sections ((d + d) • (principalDivisor k t)⁻)).map (.mulLeft k (t⁻¹ ^ d)) ⊓
      ((inside k t).toSubmodule ⊔ twist k t m)) inf_le_right
  refine ⟨K + K' * K * (1 + K) + 1, by positivity, fun u hu v hv => ?_⟩
  obtain ⟨a, ha, ha', le₁⟩ := split (u - v)
  obtain ⟨b, hb, hb', le₂⟩ := split (t ^ d * (u - v - a))
  rw [mem_twist, mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (IsParameter.ne_zero k t), one_pow, one_mul] at hb'
  have rest (n) : u - v - a - t⁻¹ ^ d * b ∈ twist k t n := mem_twist.2 (mul_mem (pow_mem self_mem_regular n) hb')
  obtain ⟨c, hc, hc', le₃⟩ := part (t⁻¹ ^ d * b)
    ⟨⟨b, mem_sections_of_mem_twist k t hb (by
      simpa only [sub_sub_cancel, mem_twist, pow_add, mul_assoc] using sub_mem ha' (rest d)), rfl⟩,
    Submodule.mem_sup.2 ⟨_, (inside k t).sub_mem hu ha, _, neg_mem (add_mem hv (rest m)), by ring⟩⟩
  refine ⟨u - (a + c), mem_sections_of_mem_twist k t (sub_mem hu (add_mem ha hc)) ?_, ?_⟩
  · convert add_mem (add_mem hv (rest m)) hc' using 1
    ring
  have h₁ : t ∈ unitBall k t := (gaussNorm_self k t).le
  have h₂ : t⁻¹ ∈ unitBall k t := by simpa using inv_sub_mem_unitBall t (0 : k)
  grw [sub_sub_cancel, triangle, le₃, norm_mul_le_of_mem (pow_mem h₂ d), le₂, norm_mul_le_of_mem (pow_mem h₁ d),
    sub_eq_add_neg _ a, triangle, gaussNorm_neg, le₁]
  linarith [gaussNorm_nonneg k t (u - v)]

theorem exists_scalar_near : ∃ K > 0, ∀ u ∈ inside k t, ∀ v ∈ outside k t,
    ∃ c : k, gaussNorm k t (u - algebraMap k Ω c) ≤ K * gaussNorm k t (u - v) := by
  simpa [mem_twist, sections_zero] using exists_section_near k t 0

variable {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1)
include hp

theorem exists_contraction : ∃ q : ℕ, ∀ u ∈ inside k t, ∀ v ∈ outside k t, u ≠ 0 →
    gaussNorm k t (u - v) ≤ ‖(p : k)‖ * gaussNorm k t u →
      ∃ c : k, gaussNorm k t (u - algebraMap k Ω c) ^ q ≤ ‖(p : k)‖ * gaussNorm k t u ^ q := by
  have prime : p.Prime := Fact.out
  have p₀ : (p : k) ≠ 0 := Nat.cast_ne_zero.2 prime.ne_zero
  obtain ⟨K, hK, near⟩ := exists_scalar_near k t
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hK) hp
  have dvd (m : ℕ) (x : unitBall k t) : (p : unitBall k t) ^ m ∣ x ↔ gaussNorm k t x ≤ ‖(p : k)‖ ^ m := by
    have e (y : unitBall k t) : ((p : unitBall k t) ^ m * y).1 = (p : k) ^ m • y.1 := by simp [Algebra.smul_def]
    refine ⟨fun ⟨y, h⟩ => ?_, fun h => ⟨⟨((p : k) ^ m)⁻¹ • x.1, (gaussNorm_smul k t _ _).trans_le ?_⟩, Subtype.ext ?_⟩⟩
    · rw [h, e, gaussNorm_smul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) y.2
    · simpa using inv_mul_le_one_of_le₀ h (by positivity)
    · rw [e, smul_inv_smul₀ (pow_ne_zero m p₀)]
  have dvd₁ := dvd 1
  simp only [pow_one] at dvd₁
  have unit (u) (hu : u ∈ inside k t) (v) (hv : v ∈ outside k t) (h₁ : u ∈ unitBall k t)
      (h : gaussNorm k t (u - v) ≤ ‖(p : k)‖) : ∃ c : k, gaussNorm k t (u - algebraMap k Ω c) ^ p ^ n ≤ ‖(p : k)‖ := by
    have h₂ : v ∈ unitBall k t := by simpa using (unitBall k t).sub_mem h₁ (h.trans hp.le)
    have close : gaussNorm k t (u ^ p ^ n - v ^ p ^ n) ≤ _ :=
      (dvd _ _).1 (dvd_sub_pow_of_dvd_sub ((dvd₁ (⟨u, h₁⟩ - ⟨v, h₂⟩)).2 h) n)
    obtain ⟨c, hc⟩ := near _ (pow_mem hu (p ^ n)) _ (pow_mem hv (p ^ n))
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos prime.pos n)
    grw [close, pow_succ, hn.le, mul_inv_cancel_left₀ hK.ne', map_pow] at hc
    have h₃ : algebraMap k Ω c ∈ unitBall k t := by
      have : gaussNorm k t _ ≤ 1 := (unitBall k t).sub_mem (pow_mem h₁ (p ^ n)) (hc.trans hp.le)
      rwa [sub_sub_cancel, gaussNorm_pow, pow_le_one_iff_of_nonneg (gaussNorm_nonneg k t _) (NeZero.ne _)] at this
    have frobenius (x y : unitBall k t) (h : (p : unitBall k t) ∣ x ^ p ^ n - y ^ p ^ n) :
        (p : unitBall k t) ∣ (x - y) ^ p ^ n := by
      obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq prime (x - y) y n
      obtain ⟨s, e'⟩ := h
      rw [sub_add_cancel] at e
      exact ⟨s - (x - y) * y * r, by linear_combination e' - e⟩
    exact ⟨c, (gaussNorm_pow k t _ _).ge.trans ((dvd₁ _).1 (frobenius ⟨u, h₁⟩ ⟨_, h₃⟩ ((dvd₁ _).2 hc)))⟩
  refine ⟨p ^ n, fun u hu v hv h₀ h => ?_⟩
  obtain ⟨a, ha⟩ := exists_norm_eq_gaussNorm k t u
  have a₀ : a ≠ 0 := norm_ne_zero_iff.1 (ha ▸ (gaussNorm_eq_zero k t).not.2 h₀)
  obtain ⟨c, hc⟩ := unit _ (Subalgebra.smul_mem _ hu a⁻¹) _ (Subalgebra.smul_mem _ hv a⁻¹)
    ((gaussNorm_smul k t _ _).trans_le (by simp [← ha, a₀]))
    (by rwa [← smul_sub, gaussNorm_smul, norm_inv, inv_mul_le_iff₀' (by positivity), ha])
  refine ⟨a * c, ?_⟩
  rw [show u - algebraMap k Ω (a * c) = a • (a⁻¹ • u - algebraMap k Ω c) by simp [Algebra.smul_def, mul_sub, a₀]]
  grw [gaussNorm_smul, mul_pow, hc, ha, mul_comm]

theorem exists_scalar_near_uniform {u v : Ω} (hu : u ∈ inside k t) (hv : v ∈ outside k t) :
    ∃ c : k, gaussNorm k t (u - algebraMap k Ω c) ≤ ‖(p : k)‖⁻¹ * gaussNorm k t (u - v) := by
  obtain h | pos := (gaussNorm_nonneg k t (u - v)).eq_or_lt
  · obtain ⟨K, -, near⟩ := exists_scalar_near k t
    simpa [← h] using near u hu v hv
  have p₀ : 0 < ‖(p : k)‖ := norm_pos_iff.2 (NeZero.ne _)
  replace pos := mul_pos (inv_pos.2 p₀) pos
  by_contra! far
  obtain ⟨q, hq⟩ := exists_contraction k t hp
  have (n : ℕ) : ∃ c, gaussNorm k t (u - algebraMap k Ω c) ^ q ≤ ‖(p : k)‖ ^ n * gaussNorm k t u ^ q := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := hq _ (sub_mem hu (Subalgebra.algebraMap_mem _ c)) _
        (sub_mem hv (Subalgebra.algebraMap_mem _ c)) ((gaussNorm_eq_zero k t).not.1 (pos.trans (far c)).ne')
        (by simpa using (inv_mul_le_iff₀ p₀).1 (far c).le)
      exact ⟨c + c', by grw [map_add, ← sub_sub, hc', hc, pow_succ', mul_assoc]⟩
  refine (pow_pos pos q).not_ge <| (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one p₀.le hp).mul_const
    (gaussNorm k t u ^ q)) fun n => ?_).trans (zero_mul _).le
  obtain ⟨c, hc⟩ := this n
  exact (pow_le_pow_left₀ pos.le (far c).le q).trans hc

end CousinData

variable [IsUltrametricDist k] [CharZero k]

theorem exists_polar_near [IsFunctionField k Ω] : ∃ K > 0, ∀ u ∈ inside k t, ∀ v ∈ outside k t,
    ∃ w ∈ polar k t, gaussNorm k t (u - w) ≤ K * gaussNorm k t (u - t * v) := by
  obtain ⟨K, hK, h⟩ := exists_section_near k t 1
  exact ⟨K, hK, fun u hu v hv => by
    simpa [polar_eq_sections] using h u hu (t * v) (by simpa [mem_twist, IsParameter.ne_zero k t])⟩

theorem exists_constant_near {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1) :
    ∃ K > 0, ∀ u ∈ inside k t, ∀ v ∈ outside k t,
      ∃ c : k, gaussNorm k t (u - algebraMap k Ω c) ≤ K * gaussNorm k t (u - v) := by
  refine ⟨‖(p : k)‖⁻¹, inv_pos.2 (norm_pos_iff.2 (NeZero.ne _)), fun u hu v hv => ?_⟩
  obtain ⟨L, _, _, _, φ, s, u, v, rfl, rfl, rfl⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (_ : IsFunctionField k L) (φ : L →ₐ[k] Ω) (s u' v' : L), φ s = t ∧ φ u' = u ∧ φ v' = v := by
    have := IsParameter.isAlgebraic (k := k) (t := t)
    have := GaussPoint.isFunctionField_adjoin k t
    let L := adjoin k⟮t⟯ {u, v}
    have : FiniteDimensional k⟮t⟯ L := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨L, _, _, .of_finite k k⟮t⟯ L, L.val.restrictScalars k, algebraMap _ L (AdjoinSimple.gen k t),
      ⟨u, subset_adjoin _ _ (by simp)⟩, ⟨v, subset_adjoin _ _ (by simp)⟩, rfl, rfl, rfl⟩
  have : IsParameter k s := .of_transcendental fun h => IsParameter.transcendental (h.algHom φ)
  simpa [← GaussPoint.algHom_eq k s φ rfl] using exists_scalar_near_uniform k s hp (v := v)
    ((algHom_mem_regular_iff φ).1 hu) ((algHom_mem_regular_iff φ).1 (by rwa [map_inv₀]))

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
