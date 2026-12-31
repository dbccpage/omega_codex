module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.RiemannRelationDerivatives
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Shift

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def cyclotomicIntegers (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def EvenSum {M : ℕ} (a b c d : Characteristic g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem exp_mem_cyclotomicIntegers (M : ℕ) : exp (2 * Real.pi * I / M) ∈ cyclotomicIntegers M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem exp_pow_mem_cyclotomicIntegers (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ cyclotomicIntegers M :=
  pow_mem (exp_mem_cyclotomicIntegers M) n

private theorem exp_int_div_mem_cyclotomicIntegers {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ cyclotomicIntegers M := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact exp_pow_mem_cyclotomicIntegers M _

private def riemannSign : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem riemannMatrix_eq (k m : Fin 4) : riemannMatrix k m = 1 / 2 - (riemannSign k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [riemannMatrix, riemannSign]

private theorem sum_riemann_div {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (riemannSign k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (riemannSign k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

theorem exists_riemann_term_eq {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Characteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomicIntegers M) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * riemannCoefficient (fun i j => (a i j : ℝ) / M) β *
            thetaProduct S τ (riemannShift (fun i j => (a i j : ℝ) / M) α)
              (riemannArgument (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, levelMoment (S k) M τ (fun j => ∑ i, (riemannMatrix k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have hH0 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose sa hsa using ha'
  choose sb hsb using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = sa j - ∑ m, riemannSign k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = sb j - ∑ m, riemannSign k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have hred : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : Characteristic g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        thetaMoment s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * levelMoment s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := exists_thetaMoment_eq_levelMoment hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using hred
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have hMc : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast hH0
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH0
  have hshift : ∀ α, riemannShift (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := sum_riemann_div k riemannMatrix riemannMatrix_eq hHr hMr (fun m => (a m j : ℝ)) (sa j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [riemannShift]
    rw [h, ha']
    push_cast
    ring
  have harg : ∀ (z : Fin 4 → Fin g → ℂ) β, riemannArgument (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (riemannMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (riemannMatrix k m : ℂ) = 1 / 2 - (riemannSign k m : ℂ) := fun k m => by
      rw [riemannMatrix_eq]
      push_cast
      ring
    have h := sum_riemann_div k (fun k m => (riemannMatrix k m : ℂ)) ht hHc hMc (fun m => (b m j : ℂ)) (sb j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast hsb j)
    simp only [riemannArgument, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · refine mul_mem ?_ (prod_mem fun k _ => exp_pow_mem_cyclotomicIntegers M _)
    convert exp_int_div_mem_cyclotomicIntegers hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have hprod : ∏ k, thetaMoment (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (riemannMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, levelMoment (S k) M τ (fun j => ∑ i, (riemannMatrix k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, harg]
  simp only [thetaProduct, riemannCoefficient]
  rw [hprod, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem exists_sum_fibre {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ cyclotomicIntegers M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ cyclotomicIntegers M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem exists_riemann_sum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → Characteristic g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → Characteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomicIntegers M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (riemannMatrix k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, levelMoment 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, levelMoment 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, levelMoment ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (riemannMatrix i k : ℂ) *
              ∏ m, levelMoment ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have hev : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := exists_riemann_term_eq hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => hev _ (he j).1) (fun j => hev _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, levelMoment (S i) M τ (z i) (e i) = thetaProduct S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [thetaProduct, levelMoment, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, levelMoment 0 M τ (z i) (e i) = thetaProduct 0 τ _ _ from hP 0 τ z, thetaProduct_eq_sum hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, thetaProduct_single_eq_sum hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (riemannMatrix i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem exists_levelMoment_neg {M : ℕ} (hM : 0 < M) (c : Characteristic g M) :
    ∃ (c' : Characteristic g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        levelMoment S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * levelMoment S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := exists_thetaMoment_eq_levelMoment hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← thetaMoment_neg]
  unfold levelMoment
  congr 1 <;> funext j <;> simp <;> ring

theorem exists_wronskian_eq_sum_gradient {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Characteristic g M}
    (h : EvenSum a b c d) :
    ∃ l : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d *
            (levelMoment 0 M τ z b * levelMoment {j} M τ z a - levelMoment 0 M τ z a * levelMoment {j} M τ z b) =
          ∑ x, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 * levelMoment 0 M τ 0 x.2.2.1 *
            levelMoment {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := exists_riemann_sum hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, hLF₁⟩ := exists_sum_fibre l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, hLF₂⟩ := exists_sum_fibre l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannMatrix k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannMatrix, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      ∀ x, F x = levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 * levelMoment 0 M τ 0 x.2.2.1 *
        levelMoment {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, levelMoment ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, levelMoment ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, riemannMatrix, hF]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hLF₁ F + hLF₂ F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem exists_gradient_eq_sum_wronskian {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : Characteristic g M}
    (h : EvenSum e b c d) :
    ∃ l : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * levelMoment {j} M τ 0 e * levelMoment 0 M τ ((2 : ℂ) • z) b *
            levelMoment 0 M τ 0 c * levelMoment 0 M τ 0 d =
          ∑ x, l x * levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
            (levelMoment 0 M τ z x.2.2.2 * levelMoment {j} M τ z x.2.2.1 -
              levelMoment 0 M τ z x.2.2.1 * levelMoment {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := exists_riemann_sum hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose nc nn hneg using fun x : Characteristic g M => exists_levelMoment_neg hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      cyclotomicIntegers M := fun α β => mul_mem (hl α β)
    (mul_mem (exp_pow_mem_cyclotomicIntegers M _) (exp_pow_mem_cyclotomicIntegers M _))
  obtain ⟨L₁, hL₁, hLF₁⟩ := exists_sum_fibre _ (fun α β => (q α β 1, nc (q α β 3), q α β 0, nc (q α β 2))) hm
  obtain ⟨L₂, hL₂, hLF₂⟩ := exists_sum_fibre _ (fun α β => (q α β 0, nc (q α β 2), q α β 1, nc (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannMatrix k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannMatrix, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      ∀ x, F x = levelMoment 0 M τ z x.1 * levelMoment 0 M τ z x.2.1 *
        (levelMoment 0 M τ z x.2.2.2 * levelMoment {j} M τ z x.2.2.1 -
          levelMoment 0 M τ z x.2.2.1 * levelMoment {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, levelMoment ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, nc (q α β 3), q α β 0, nc (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, nc (q α β 2), q α β 1, nc (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, riemannMatrix, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hLF₁ F + hLF₂ F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem exists_pow_four_eq_sum {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : Characteristic g M) :
    ∃ l : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * levelMoment 0 M τ z c ^ 4 =
          ∑ x, l x * levelMoment 0 M τ ((2 : ℂ) • z) x.1 * levelMoment 0 M τ 0 x.2.1 *
            levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := exists_riemann_sum hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, hLF⟩ := exists_sum_fibre l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannMatrix k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannMatrix, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : Characteristic g M × Characteristic g M × Characteristic g M × Characteristic g M → ℂ,
      ∀ x, F x = levelMoment 0 M τ ((2 : ℂ) • z) x.1 * levelMoment 0 M τ 0 x.2.1 *
        levelMoment 0 M τ 0 x.2.2.1 * levelMoment 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, levelMoment 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → Characteristic g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := hLF F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end AbcNumberFields.ThetaHeights
