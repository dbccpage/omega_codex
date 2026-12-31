import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FormalExponentialFacts
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
section ring
variable {B : Places} {R : Type} [CommRing R] [Algebra ℂ R]

def dg (μ : B.P →₀ ℕ) : ℕ := μ.sum fun _ k => k

theorem totalDegree_add_finsupp (μ ν : B.P →₀ ℕ) : dg (μ + ν) = dg μ + dg ν :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem dg_eq_zero_iff (μ : B.P →₀ ℕ) : dg μ = 0 ↔ μ = 0 := by
  simp [dg, Finsupp.sum, Finsupp.ext_iff]

theorem totalDegree_single_one (p : B.P) : dg (Finsupp.single p 1) = 1 := by
  simp [dg]

theorem coeff_cs (c : ℂ) (F : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (c • F) = c • MvPowerSeries.coeff μ F := rfl

theorem coeff_formalExp_eq_sum_range (L : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp L) =
      ∑ k ∈ Finset.range (dg μ + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k) := rfl

theorem coeff_pow_zero {L : MvPowerSeries B.P R} (hL : MvPowerSeries.coeff 0 L = 0) :
    ∀ (k : ℕ) (μ : B.P →₀ ℕ), dg μ < k → MvPowerSeries.coeff μ (L ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro μ h; omega
  | succ k ih =>
    intro μ h
    rw [pow_succ', MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hd : dg x.1 + dg x.2 = dg μ := by rw [← totalDegree_add_finsupp, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    by_cases h0 : x.1 = 0
    · rw [h0, hL, zero_mul]
    · have : dg x.1 ≠ 0 := fun e => h0 ((dg_eq_zero_iff _).mp e)
      rw [ih x.2 (by omega), mul_zero]

def E (n : ℕ) (L : MvPowerSeries B.P R) : MvPowerSeries B.P R :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • L ^ k

theorem coeff_E (n : ℕ) (L : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (E n L) = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k) := by
  simp only [E, map_sum, coeff_cs]

theorem coeff_mexp_eq_coeff_E_of_dg_le {L : MvPowerSeries B.P R} (hL : MvPowerSeries.coeff 0 L = 0) (μ : B.P →₀ ℕ) (n : ℕ) (h : dg μ ≤ n) :
    MvPowerSeries.coeff μ (powerSeriesExp L) = MvPowerSeries.coeff μ (E n L) := by
  rw [coeff_E, coeff_formalExp_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_zero hL k μ (by omega), smul_zero]

theorem mexp_add_eq_mul {L L' : MvPowerSeries B.P R} (hL : MvPowerSeries.coeff 0 L = 0) (hL' : MvPowerSeries.coeff 0 L' = 0) :
    powerSeriesExp (L + L') = powerSeriesExp L * powerSeriesExp L' := by
  ext μ
  set n := dg μ
  have h1 : MvPowerSeries.coeff μ (powerSeriesExp L * powerSeriesExp L') = MvPowerSeries.coeff μ (E n L * E n L') := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hd : dg x.1 + dg x.2 = dg μ := by rw [← totalDegree_add_finsupp, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    rw [coeff_mexp_eq_coeff_E_of_dg_le hL x.1 n (by omega), coeff_mexp_eq_coeff_E_of_dg_le hL' x.2 n (by omega)]
  have hz : ∀ i j, n < i + j → MvPowerSeries.coeff μ (L ^ i * L' ^ j) = 0 := by
    intro i j hij
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hd : dg x.1 + dg x.2 = dg μ := by rw [← totalDegree_add_finsupp, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    by_cases h : dg x.1 < i
    · rw [coeff_pow_zero hL i _ h, zero_mul]
    · rw [coeff_pow_zero hL' j _ (by omega), mul_zero]
  rw [h1, coeff_formalExp_eq_sum_range]
  let g : ℕ × ℕ → R := fun x => ((x.1.factorial : ℂ)⁻¹ * (x.2.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ x.1 * L' ^ x.2)
  have h2 : MvPowerSeries.coeff μ (E n L * E n L') = ∑ x ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), g x := by
    rw [E, E, Finset.sum_mul_sum, Finset.sum_product]
    simp only [map_sum, smul_mul_smul_comm, coeff_cs, g]
  have h3 : ∀ k, ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ ((L + L') ^ k) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, g x := by
    intro k
    rw [Commute.add_pow' (Commute.all _ _), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    subst hx
    rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_cs, smul_smul, Nat.cast_choose ℂ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [g]
    congr 1
    have := (x.1 + x.2).factorial_ne_zero
    field_simp
  rw [h2, Finset.sum_congr rfl fun k _ => h3 k, ← Finset.sum_biUnion]
  · refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_product, Finset.mem_range]
      obtain ⟨k, hk, rfl⟩ := hx
      omega
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx'
      have : n < x.1 + x.2 := by
        by_contra hc
        exact hx' ⟨_, by omega, rfl⟩
      simp only [g, hz _ _ this, smul_zero]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hx hx' => hij (by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'; omega)

theorem formalExp_zero : powerSeriesExp (0 : MvPowerSeries B.P R) = 1 := by
  ext μ
  rw [coeff_formalExp_eq_sum_range, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    rw [zero_pow hk, map_zero, smul_zero]

theorem coeff_lin (l : B.P → R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (lin l) = ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0 := rfl

theorem coeff_quad (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (quad : MvPowerSeries B.P R) =
      ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then 1 else 0 := rfl

theorem lin_zero (l : B.P → R) : MvPowerSeries.coeff 0 (lin l) = 0 := by simp [coeff_lin]
theorem quad_zero : MvPowerSeries.coeff 0 (quad : MvPowerSeries B.P R) = 0 := by simp [coeff_quad]

theorem coeff_lin_mul (l : B.P → R) (F : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (lin l * F) = ∑ p ∈ μ.support, l p * MvPowerSeries.coeff (μ - Finsupp.single p 1) F := by
  have hle : ∀ p ∈ μ.support, Finsupp.single p 1 + (μ - Finsupp.single p 1) = μ := by
    intro p hp
    exact add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)))
  have hj : ∀ p : B.P, MvPowerSeries.coeff (Finsupp.single p 1) (lin l) = l p := by
    intro p
    rw [coeff_lin, Finsupp.support_single_ne_zero p one_ne_zero, Finset.sum_singleton, if_pos rfl]
  have hinj : Function.Injective fun p : B.P => (Finsupp.single p 1, μ - Finsupp.single p 1) := fun p q h =>
    Finsupp.single_left_injective one_ne_zero (congrArg Prod.fst h)
  rw [MvPowerSeries.coeff_mul]
  rw [← Finset.sum_subset (s₁ := μ.support.image fun p => (Finsupp.single p 1, μ - Finsupp.single p 1))]
  · rw [Finset.sum_image hinj.injOn]
    simp only [hj]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (hle p hp)
  · intro x hx hx'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_lin, Finset.sum_eq_zero, zero_mul]
    intro p _
    refine if_neg fun e => hx' (Finset.mem_image.mpr ⟨p, ?_, ?_⟩)
    · rw [Finsupp.mem_support_iff, ← hx, e]; simp
    · refine Prod.ext e.symm ?_
      show μ - _ = x.2
      rw [← hx, e, add_tsub_cancel_left]

theorem lin_pow (l : B.P → R) : ∀ (k : ℕ) (μ : B.P →₀ ℕ), MvPowerSeries.coeff μ (lin l ^ k) =
    if dg μ = k then ((k.factorial : ℂ) / (fact μ : ℂ)) • μ.prod (fun p j => l p ^ j) else 0 := by
  intro k
  induction k with
  | zero =>
    intro μ
    rw [pow_zero, MvPowerSeries.coeff_one]
    simp only [dg_eq_zero_iff]
    split_ifs with h
    · subst h; simp [fact]
    · rfl
  | succ k ih =>
    intro μ
    have key : ∀ p ∈ μ.support, dg μ = dg (μ - Finsupp.single p 1) + 1 ∧
        l p * (μ - Finsupp.single p 1).prod (fun q j => l q ^ j) = μ.prod (fun q j => l q ^ j) ∧
        (fact μ : ℂ) = (μ p : ℂ) * (fact (μ - Finsupp.single p 1) : ℂ) := by
      intro p hp
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hν : μ - Finsupp.single p 1 + Finsupp.single p 1 = μ :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [← hν, totalDegree_add_finsupp, totalDegree_single_one]
      · conv_rhs => rw [← hν, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_comm]
      · have e : ∀ ν : B.P →₀ ℕ, (∀ q, q ≠ p → ν q = μ q) → fact ν = (ν p).factorial * fact (μ.erase p) := by
          intro ν hν'
          have he : ν.erase p = μ.erase p := by
            ext q
            rcases eq_or_ne q p with rfl | hq
            · simp
            · simp [Finsupp.erase_ne hq, hν' q hq]
          rw [← he]
          exact (Finsupp.mul_prod_erase' ν p (fun _ j => j.factorial) fun _ => rfl).symm
        rw [e μ fun _ _ => rfl, e (μ - Finsupp.single p 1) fun q hq => by simp [Finsupp.single_eq_of_ne hq]]
        simp [hm, Nat.factorial_succ]
        ring
    rw [pow_succ', coeff_lin_mul]
    split_ifs with h
    · have : ∀ p ∈ μ.support, l p * MvPowerSeries.coeff (μ - Finsupp.single p 1) (lin l ^ k) =
          ((μ p : ℂ) * ((k.factorial : ℂ) / (fact μ : ℂ))) • μ.prod (fun q j => l q ^ j) := by
        intro p hp
        obtain ⟨h1, h2, h3⟩ := key p hp
        rw [ih, if_pos (by omega), mul_smul_comm, h2]
        congr 1
        have : (μ p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
        rw [h3]
        field_simp
      rw [Finset.sum_congr rfl this, ← Finset.sum_smul, ← Finset.sum_mul, ← Nat.cast_sum]
      congr 1
      have h' : ∑ p ∈ μ.support, μ p = k + 1 := h
      rw [h', Nat.factorial_succ]
      push_cast
      ring
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [ih, if_neg (by have := (key p hp).1; omega), mul_zero]

theorem coeff_mexp_lin_eq_inv_fact_smul_prod (l : B.P → R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp (lin l)) = ((fact μ : ℂ)⁻¹) • μ.prod fun p k => l p ^ k := by
  rw [coeff_formalExp_eq_sum_range, Finset.sum_eq_single_of_mem (dg μ) (Finset.mem_range.mpr (by omega))]
  · rw [lin_pow, if_pos rfl, smul_smul]
    congr 1
    have := (dg μ).factorial_ne_zero
    field_simp
  · intro k _ hk
    rw [lin_pow, if_neg (Ne.symm hk), smul_zero]

theorem map_formalExp_algHom {T : Type} [CommRing T] [Algebra ℂ T] (f : R →ₐ[ℂ] T) (L : MvPowerSeries B.P R) :
    MvPowerSeries.map f.toRingHom (powerSeriesExp L) = powerSeriesExp (MvPowerSeries.map f.toRingHom L) := by
  ext μ
  rw [MvPowerSeries.coeff_map, coeff_formalExp_eq_sum_range, coeff_formalExp_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, MvPowerSeries.coeff_map]
  exact map_smul f _ _

theorem quadraticExpSeries_ev (X : Type) (l : B.P → X → ℂ) (μ : B.P →₀ ℕ) (x : X) :
    MvPowerSeries.coeff μ (QuadraticExpSeries l) x = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p x) := by
  let f : (X → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : X => ℂ) x
  have hM : MvPowerSeries.map f.toRingHom (lin l - (1 / 2 : ℂ) • quad) =
      lin (fun p => l p x) - (1 / 2 : ℂ) • quad := by
    ext ν
    rw [MvPowerSeries.coeff_map, map_sub, map_sub, map_sub, coeff_cs, coeff_cs, coeff_lin, coeff_lin, coeff_quad, coeff_quad]
    simp [f, apply_ite (fun g : X → ℂ => g x)]
  have h := congrArg (MvPowerSeries.coeff μ) (map_formalExp_algHom f (lin l - (1 / 2 : ℂ) • quad))
  rw [hM, MvPowerSeries.coeff_map] at h
  exact h

end ring

end ArtinGaloisProofs.FormalExponentialFacts
