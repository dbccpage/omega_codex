import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open IsLocalRing Filter Topology
namespace FarRegAux

theorem mat_pow_p {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    {I J : Ideal R} (hpJ : (p : R) ∈ J) (hIJ : I ≤ J) (M : Matrix ι ι R) (h : ∀ i j, (M - 1) i j ∈ I) :
    ∀ i j, (M ^ p - 1) i j ∈ I * J := by
  set N := M - 1 with hN
  have hM : M = N + 1 := by rw [hN, sub_add_cancel]
  have hpow : ∀ m : ℕ, ∀ i j, (N ^ (m + 1)) i j ∈ I ^ (m + 1) := by
    intro m
    induction m with
    | zero => intro i j; simpa using h i j
    | succ m ih =>
      intro i j
      rw [pow_succ N (m + 1), Matrix.mul_apply, pow_succ I (m + 1)]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (h l j)
  have hexp : M ^ p - 1 = ∑ m ∈ Finset.range p, (p.choose (m + 1)) • N ^ (m + 1) := by
    rw [hM, (Commute.one_right N).add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun m _ => (nsmul_eq_mul' _ _).symm
  intro i j
  rw [hexp, Matrix.sum_apply]
  refine Ideal.sum_mem _ fun m hm => ?_
  rw [Matrix.smul_apply]
  have hm' : m < p := Finset.mem_range.1 hm
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm') with hlt | heq
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) hlt
    rw [hq, nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_comm I J]
    exact Ideal.mul_mem_mul hpJ (Ideal.mul_mem_left _ _ (Ideal.pow_le_self (Nat.succ_ne_zero m) (hpow m i j)))
  · have h2 : 2 ≤ m + 1 := by have := hp.two_le; rw [← heq] at this; exact this
    have : (N ^ (m + 1)) i j ∈ I * J :=
      ((Ideal.pow_le_pow_right h2).trans (by rw [pow_two]; exact Ideal.mul_mono_right hIJ)) (hpow m i j)
    rw [nsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ this

theorem matrix_pow_prime_pow_sub_one_mem_pow {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (hpm : (p : R) ∈ maximalIdeal R) (M : Matrix ι ι R) (h : ∀ i j, (M - 1) i j ∈ maximalIdeal R) :
    ∀ k : ℕ, ∀ i j, (M ^ p ^ k - 1) i j ∈ maximalIdeal R ^ (k + 1) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p k, pow_mul, pow_succ (maximalIdeal R) (k + 1)]
    exact mat_pow_p hp hpm (Ideal.pow_le_self (Nat.succ_ne_zero k)) _ ih

theorem prod_one_add {A ι : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    (s : Finset ι) (a : ι → A) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (ha : ∀ i ∈ s, ‖a i‖ ≤ η) :
    ‖∏ i ∈ s, (1 + a i) - 1‖ ≤ η := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hP := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hPn : ‖∏ i ∈ s, (1 + a i)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (∏ i ∈ s, (1 + a i) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (hP.trans h1) le_rfl)
    have e : (1 + a j) * ∏ i ∈ s, (1 + a i) - 1 = a j * ∏ i ∈ s, (1 + a i) + (∏ i ∈ s, (1 + a i) - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hP)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hPn).trans (ha j (Finset.mem_insert_self j s)))

theorem isUnit_one_add {A ι : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] (G : Matrix ι ι A) {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) (hG : ∀ i j, ‖G i j‖ ≤ η) :
    IsUnit (1 + G) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have key : ∀ σ : Equiv.Perm ι, ‖(∏ i, (1 + G) (σ i) i) - if σ = 1 then 1 else 0‖ ≤ η := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [if_true, Equiv.Perm.coe_one, id_eq, Matrix.add_apply, Matrix.one_apply_eq]
      exact prod_one_add _ _ h0 h1.le fun i _ => hG i i
    · rw [if_neg hσ, sub_zero]
      obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ i := by
        by_contra hc; exact hσ (Equiv.ext fun i => by_contra fun h => hc ⟨i, h⟩)
      refine (Finset.norm_prod_le _ _).trans ?_
      calc ∏ i, ‖(1 + G) (σ i) i‖ ≤ ∏ i, (if i = i₀ then η else 1) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
            split_ifs with hi
            · subst hi; rw [Matrix.add_apply, Matrix.one_apply_ne hi₀, zero_add]; exact hG _ _
            · rw [Matrix.add_apply]
              by_cases he : σ i = i
              · rw [he, Matrix.one_apply_eq]
                exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le ((hG _ _).trans h1.le))
              · rw [Matrix.one_apply_ne he, zero_add]; exact (hG _ _).trans h1.le
        _ = η := by simp
  have hdet : (1 + G).det - 1 = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ((∏ i, (1 + G) (σ i) i) - if σ = 1 then 1 else 0) := by
    rw [Matrix.det_apply]
    simp only [smul_sub, Finset.sum_sub_distrib]
    congr 1
    simp [smul_ite]
  have hn : ‖1 - (1 + G).det‖ < 1 := by
    rw [norm_sub_rev, hdet]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun σ _ => ?_) h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]; exact key σ
    · rw [hs, Units.neg_smul, one_smul, norm_neg]; exact key σ
  have h := (Units.oneSub _ hn).isUnit
  simpa using h

theorem isUnit_smul_add {A ι : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] (t c : A) (htc : c * t = 1) (F : Matrix ι ι A) {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1)
    (hF : ∀ i j, ‖c * F i j‖ ≤ η) : IsUnit (t • (1 : Matrix ι ι A) + F) := by
  have ht : IsUnit t := ⟨⟨t, c, by rw [mul_comm]; exact htc, htc⟩, rfl⟩
  have e : t • (1 : Matrix ι ι A) + F = t • (1 + c • F) := by
    rw [smul_add, smul_smul, mul_comm t c, htc, one_smul]
  have hu : IsUnit (1 + c • F) := isUnit_one_add (c • F) h0 h1 fun i j => by simpa using hF i j
  rw [e, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (ht.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).1 hu)

theorem mulVec_mem {A ι : Type} [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι A)
    (hQ : IsUnit Q) (v : ι → A) (h : ∀ i, (Q *ᵥ v) i ∈ maximalIdeal A) : ∀ i, v i ∈ maximalIdeal A := by
  intro i
  have hd := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hv : v = Q⁻¹ *ᵥ (Q *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j)

theorem vecMul_mem {A ι : Type} [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι A)
    (hQ : IsUnit Q) (v : ι → A) (h : ∀ i, (v ᵥ* Q) i ∈ maximalIdeal A) : ∀ i, v i ∈ maximalIdeal A := by
  intro i
  have hd := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hv : v = (v ᵥ* Q) ᵥ* Q⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hd, Matrix.vecMul_one]
  rw [hv]
  simp only [Matrix.vecMul, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h j)

theorem ex_far {p : ℕ} [Fact p.Prime] (𝔈 : ArtinSoluble.L.Loc.Curve p) {b : ℚ_[p]} (hb : b ≠ 0) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n : ℕ in atTop, s < ‖ArtinSoluble.L.Vec.ex 𝔈 (b / (p : ℚ_[p]) ^ n) - 1‖ := by
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  by_cases hs0 : s < 0
  · exact .of_forall fun n => hs0.trans_le (norm_nonneg _)
  have hs0' : 0 ≤ s := not_lt.1 hs0
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (inv_pos.2 p0) hs
  filter_upwards [eventually_ge_atTop (b.valuation.toNat + N0 + 1)] with n hn
  set x : ℚ_[p] := b / (p : ℚ_[p]) ^ n with hx
  set J : ℤ := (n : ℤ) - b.valuation with hJ
  have hv := Int.self_le_toNat b.valuation
  have hJ1 : (N0 : ℤ) + 1 ≤ J := by omega
  obtain ⟨m, hm, hmN⟩ : ∃ m : ℕ, J = (m : ℤ) + 1 ∧ N0 ≤ m := ⟨(J - 1).toNat, by omega, by omega⟩
  have hxn : ‖x‖ = (p : ℝ) ^ J := by
    rw [hx, norm_div, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hb, hJ, inv_pow, div_inv_eq_mul,
      ← zpow_natCast, ← zpow_add₀ p0.ne']
    congr 1; ring
  set u := 𝔈.e (Multiplicative.ofAdd x) with hu
  have hpow : ∀ t : ℕ, u ^ p ^ t = 1 ↔ J ≤ t := by
    intro t
    rw [hu, ← map_pow, ← ofAdd_nsmul, 𝔈.ker, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, hxn,
      inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ p0.ne', zpow_le_one_iff_right₀ p1]
    constructor <;> intro <;> omega
  have hord : orderOf u = p ^ (m + 1) :=
    orderOf_eq_prime_pow (by rw [hpow]; omega) (by rw [hpow]; push_cast; omega)
  have hprim : IsPrimitiveRoot (ArtinSoluble.L.Vec.ex 𝔈 x) (p ^ (m + 1)) := by
    have h1 : IsPrimitiveRoot (u : PadicAlgCl p) (p ^ (m + 1)) :=
      IsPrimitiveRoot.coe_units_iff.2 (hord ▸ IsPrimitiveRoot.orderOf u)
    exact h1.map_of_injective (f := UniformSpace.Completion.coeRingHom) (UniformSpace.Completion.coe_injective (PadicAlgCl p))
  have hn1 := ArtinSoluble.L.Blk.StrictBoundaryNorm.norm_root hprim
  by_contra hle
  have hle' : ‖ArtinSoluble.L.Vec.ex 𝔈 x - 1‖ ≤ s := not_lt.1 hle
  have key : (p : ℝ)⁻¹ ≤ s ^ N0 := by
    rw [← hn1]
    calc ‖ArtinSoluble.L.Vec.ex 𝔈 x - 1‖ ^ (p ^ m * (p - 1)) ≤ s ^ (p ^ m * (p - 1)) := pow_le_pow_left₀ (norm_nonneg _) hle' _
      _ ≤ s ^ N0 := pow_le_pow_of_le_one hs0' hs.le (by
          have h1 : m < p ^ m := Nat.lt_pow_self hp.one_lt
          have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
          nlinarith)
  exact absurd hN0 (not_lt.2 key)

end FarRegAux
end ArtinAllFieldsProofs.PowerSeriesAlongArc
