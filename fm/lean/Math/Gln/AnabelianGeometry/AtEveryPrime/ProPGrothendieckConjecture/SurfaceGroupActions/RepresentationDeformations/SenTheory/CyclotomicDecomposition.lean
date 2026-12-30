import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.CyclotomicDecomposition
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.Density


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology

section
variable {p : ℕ} [hp : Fact p.Prime] {T : Subgroup (padicInertiaSubgroup p)} {γ : T}

theorem galois_rootOfUnity_eq_mul_pow_atEveryPrime (hγ : (cH γ : ℤ_[p]) = 1 + p ^ 2) {j : ℕ} {μ : ℂ_[p]} (h : μ ^ p ^ j = 1) : galoisExtendCompletion γ.1.1 μ = μ * μ ^ p ^ 2 := by
  rw [galois_rootOfUnity_eq_pow (c := 1 + p ^ 2) (by rw [hγ]; simp) h, pow_add, pow_one]

theorem norm_galois_sub_le_of_mem_cyclotomicLayer_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) (hγ : (cH γ : ℤ_[p]) = 1 + p ^ 2) {l : ℕ} {x : ℂ_[p]} (h : x ∈ cyclotomicLayer₂ T (l + 1)) : ‖galoisExtendCompletion γ.1.1 x - x‖ ≤ (p : ℝ) ^ (-(p + 1) / (p : ℝ) ^ l) * ‖x‖ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have g1 : γ ∈ cyclotomicCongruenceSubgroup T (0 + 1) := mem_cyclotomicCongruenceSubgroup_iff.2 (by simpa using hT.2.2.2 _)
  rcases l with _ | _ | l
  · rw [mem_cyclotomicLayer_iff.1 h _ g1, sub_self, norm_zero]; positivity
  · rw [mem_cyclotomicLayer_iff.1 h γ (mem_cyclotomicCongruenceSubgroup_iff.2 (by simp [hγ])), sub_self, norm_zero]; positivity
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (l + 2 + 0 + 1)
  obtain ⟨S, a, e, ha⟩ := exists_orthogonal_expansion_primitiveRoot_atEveryPrime (m := 0) (d := l + 2) hT hμ h
  have n1 := norm_primitiveRoot_sub_one₂ hμ
  have π0 : μ - 1 ≠ 0 := by rw [← norm_ne_zero_iff, n1]; positivity
  set u := galoisExtendCompletion γ.1.1 (μ - 1) / (μ - 1) with hu
  have u1 : ‖u‖ = 1 := by rw [norm_div, norm_galoisExtendCompletion_apply, div_self (norm_ne_zero_iff.2 π0)]
  have u2 : ‖1 - u‖ = (p : ℝ) ^ (-(p + 1) / (p : ℝ) ^ (l + 1 + 1)) := by
    have : 1 - u = -(μ * (μ ^ p ^ 2 - 1)) / (μ - 1) := by
      rw [hu, map_sub, map_one, galois_rootOfUnity_eq_mul_pow_atEveryPrime hγ hμ.pow_eq_one]; field_simp; ring
    rw [this, norm_div, norm_neg, norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ hμ.pow_eq_one, one_mul, n1, norm_primitiveRoot_sub_one₂ (k := l) (hμ.pow (pow_pos hp.out.pos _) (by ring)), ← Real.rpow_sub p0]
    congr 1
    have := (sub_pos.2 p1).ne'
    field_simp; ring
  have : galoisExtendCompletion γ.1.1 x - x = ∑ i ∈ S, -(1 - u ^ i) * (a i * (μ - 1) ^ i) := by
    rw [e, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_cyclotomicLayer_iff.1 (ha i hi).1 γ g1
    rw [map_mul, map_pow, hi', hu, div_pow]
    field_simp; ring
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [norm_mul, norm_neg, ← u2]
  exact mul_le_mul (AbsoluteGrothendieck.GaussFields.H1.af1_norm_one_sub_pow_le u1.le i) (ha i hi).2.2 (norm_nonneg _) (norm_nonneg _)
attribute [local instance] isUltrametricDist_prod_padicComplex

theorem hasBoundedDecomposition_mul_rootOfUnity_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) (hγ : (cH γ : ℤ_[p]) = 1 + p ^ 2) {m j : ℕ} {μ b : ℂ_[p]} (h : μ ^ p ^ j = 1) (hb : b ∈ cyclotomicLayer₂ T (m + 2)) :
    hasBoundedDecomposition γ (m + 2) ((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1))) * ‖b‖) (b * μ) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have p1 : (1 : ℝ) < p := by linarith
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  have nm : ∀ b, ‖b * μ‖ = ‖b‖ := fun b => by rw [norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ h, mul_one]
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h)
  have hμ := hk ▸ IsPrimitiveRoot.orderOf μ
  by_cases hm : k ≤ m + 2
  · refine ⟨(b * μ, 0), ⟨Subfield.mul_mem _ hb (cyclotomicLayer_mono₂ hm (rootOfUnity_mem_cyclotomicLayer hμ.pow_eq_one)), zero_mem _⟩, ?_, by simp [addGaloisDifferenceHom]⟩
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), nm]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow p1.le (by positivity))
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 + 2 := ⟨k - 3, by omega⟩
  have hν : IsPrimitiveRoot (μ ^ p ^ 2) (p ^ (k + 1)) := hμ.pow (pow_pos hp.out.pos _) (by ring)
  have n1 := norm_primitiveRoot_sub_one₂ hν
  have n0 : 0 < ‖μ ^ p ^ 2 - 1‖ := by rw [n1]; positivity
  have ν0 := norm_pos_iff.1 n0
  have νK : μ ^ p ^ 2 ∈ cyclotomicLayer₂ T (k + 1 + 1) := cyclotomicLayer_mono₂ (by omega) (rootOfUnity_mem_cyclotomicLayer hν.pow_eq_one)
  rw [← nm]
  refine hasBoundedDecomposition_of_approximation _ {f | ∃ b ∈ cyclotomicLayer₂ T (k + 1 + 1), f = b * μ} _ ((p : ℝ) ^ (-(p + 1) / (p : ℝ) ^ (k + 1)) / ‖μ ^ p ^ 2 - 1‖) (by positivity) (by positivity) ?_ ?_ _
    ⟨b, cyclotomicLayer_mono₂ (by omega) hb, rfl⟩
  · rw [div_lt_one n0, n1, Real.rpow_lt_rpow_left_iff p1, neg_div, neg_div, neg_lt_neg_iff]
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [mul_pos (pow_pos p0 k) (show (0 : ℝ) < (p + 1) * (p - 1) - p by nlinarith)]
  rintro _ ⟨b, hb, rfl⟩
  have xK := div_mem hb (sub_mem νK (one_mem _))
  set x := b / (μ ^ p ^ 2 - 1) with hx
  have e : b * μ - addGaloisDifferenceHom γ (0, x * μ) = -(μ ^ p ^ 2 * (galoisExtendCompletion γ.1.1 x - x)) * μ := by
    have : b = x * (μ ^ p ^ 2 - 1) := (div_mul_cancel₀ _ ν0).symm
    show b * μ - (0 + (galoisExtendCompletion γ.1.1 (x * μ) - x * μ)) = _
    rw [map_mul, galois_rootOfUnity_eq_mul_pow_atEveryPrime hγ h]
    linear_combination μ * this
  refine ⟨_, ⟨(0, x * μ), ⟨zero_mem _, Subfield.mul_mem _ (cyclotomicLayer_le_cyclotomicKernelFixedField xK) (cyclotomicLayer_le_cyclotomicKernelFixedField (rootOfUnity_mem_cyclotomicLayer h))⟩, ?_, rfl⟩, ⟨_, neg_mem (mul_mem νK (sub_mem (galois_mem_cyclotomicLayer xK γ) xK)), e⟩, ?_⟩
  · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), nm, nm, norm_div, div_eq_inv_mul, n1, neg_div, Real.rpow_neg p0.le, inv_inv]
    gcongr
    · exact p1.le
    · exact p1.le
    · omega
  · rw [e, nm, nm, norm_neg, norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ hν.pow_eq_one, one_mul]
    refine (norm_galois_sub_le_of_mem_cyclotomicLayer_atEveryPrime hT hγ xK).trans_eq ?_
    rw [norm_div]; ring

theorem hasBoundedDecomposition_of_mem_cyclotomicLayer_atEveryPrime (hT : IsTameOpenInertiaSubgroupAtEveryPrime T) (hγ : (cH γ : ℤ_[p]) = 1 + p ^ 2) {m d : ℕ} {f : ℂ_[p]} (hf : f ∈ cyclotomicLayer₂ T (d + (m + 1) + 1)) :
    hasBoundedDecomposition γ (m + 2) (((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2 * ‖f‖) f := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (d + (m + 1) + 1)
  obtain ⟨S, a, e, ha⟩ := exists_orthogonal_expansion_primitiveRoot_atEveryPrime hT hμ hf
  set C := (p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1))) with hC
  have key : ∀ i j, ∀ b ∈ cyclotomicLayer₂ T (m + 2), hasBoundedDecomposition γ (m + 2) (C * ‖b‖) (b * μ ^ j * (μ - 1) ^ i) := fun i => by
    induction i with
    | zero =>
      intro j b hb
      rw [pow_zero, mul_one]
      exact hasBoundedDecomposition_mul_rootOfUnity_atEveryPrime hT hγ (j := d + (m + 1) + 1) (by rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]) hb
    | succ i ih =>
      intro j b hb
      have := hasBoundedDecomposition_add (ih (j + 1) b hb) (norm_neg b ▸ ih j _ (neg_mem hb))
      convert this using 1; ring
  suffices hasBoundedDecomposition γ (m + 2) (C ^ 2 * ‖f‖) (∑ i ∈ S, a i * (μ - 1) ^ i) by rwa [← e] at this
  refine Finset.sum_induction _ _ (fun _ _ => hasBoundedDecomposition_add) ⟨0, zero_mem _, by rw [norm_zero]; positivity, (map_zero _).symm⟩ fun i hi => ?_
  obtain ⟨w, h1, h2, h3⟩ := key i 0 _ (ha i hi).1
  refine ⟨w, h1, h2.trans ?_, by simpa using h3⟩
  have h4 := (ha i hi).2.2
  have h5 : 1 ≤ C * ‖μ - 1‖ ^ i := by
    have : (i : ℝ) ≤ p ^ (d + 1) := by exact_mod_cast (ha i hi).2.1.le.trans (Nat.pow_le_pow_right hp.out.pos d.le_succ)
    rw [norm_primitiveRoot_sub_one₂ hμ, ← Real.rpow_mul_natCast p0.le, hC, ← Real.rpow_add p0]
    refine Real.one_le_rpow p1.le (le_of_le_of_eq (div_nonneg (sub_nonneg.2 this) (show 0 ≤ (p : ℝ) ^ (d + (m + 1)) * (p - 1) by positivity)) ?_)
    field_simp; ring
  rw [norm_mul, norm_pow] at h4
  have C0 : 0 ≤ C := by positivity
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _) h5).trans ?_) C0
  rw [mul_assoc, mul_comm _ ‖a i‖]
  exact mul_le_mul_of_nonneg_left h4 C0

end

theorem l1_holds_atEveryPrime : SmallConstantsOnTowerAtEveryPrime := by
  intro p hp T hT
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  obtain ⟨γ, hγ⟩ := exists_cyclotomicChar_eq_one_add_atEveryPrime T hT.2.2.1
  refine ⟨γ, 2 * p ^ 2 / (p - 1), hγ, (eventually_ge_atTop 2).mono fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨fun x hx => (norm_galois_sub_le_of_mem_cyclotomicLayer_atEveryPrime hT hγ (mem_cyclotomicLayer_iff_mem_level.2 hx)).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1.le ?_) (norm_nonneg _)), fun f hf => ?_⟩
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (pow_le_pow_right₀ p1.le (by omega))
  have e : (p : ℝ) ^ (2 * p ^ 2 / (p - 1) / (p : ℝ) ^ (m + 2)) = ((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2 := by
    rw [← Real.rpow_mul_natCast p0.le]
    congr 1
    push_cast; field_simp; ring
  rw [e]
  obtain ⟨w, ⟨h1, h2⟩, h3, h4⟩ := hasBoundedDecomposition_of_approximation (γ := γ) (m + 2) (Lw T) (((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2) (1 / 2) (by positivity) (by positivity) (by norm_num) (fun f hf => by
    by_cases f0 : f = 0
    · exact ⟨0, ⟨0, zero_mem _, by simp [f0], (map_zero _).symm⟩, by simpa using hf, by simp [f0]⟩
    obtain ⟨l, y, hy, hn⟩ := exists_mem_cyclotomicLayer_norm_sub_lt_atEveryPrime hT hf (ε := 1 / 2 * ‖f‖) (by positivity)
    obtain ⟨w, a, b, c⟩ := hasBoundedDecomposition_of_mem_cyclotomicLayer_atEveryPrime hT hγ (m := m) (d := l) (cyclotomicLayer_mono₂ (by omega) hy)
    refine ⟨y, ⟨w, a, b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)), c⟩, mem_cyclotomicKernelFixedField_iff.1 (sub_mem (mem_cyclotomicKernelFixedField_iff.2 hf) (cyclotomicLayer_le_cyclotomicKernelFixedField hy)), hn.le⟩
    have := IsUltrametricDist.norm_add_le_max f (-(f - y))
    rw [norm_neg, max_eq_left (by linarith [norm_nonneg f])] at this
    simpa using this) f hf
  exact ⟨w.1, mem_cyclotomicLayer_iff_mem_level.1 h1, w.2, mem_cyclotomicKernelFixedField_iff.1 h2, h4, (norm_fst_le w).trans h3, (norm_snd_le w).trans h3⟩

end ProPGrothendieck.SurfaceGroupOuterActions.C
