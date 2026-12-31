import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Polynomials.HahnSeriesShift

open Polynomial
open scoped Classical
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.PolynomialOrderOfVanishing

noncomputable def io (p : ℂ[X]) : LaurentSeries ℂ := ((p : PowerSeries ℂ) : LaurentSeries ℂ)

theorem polynomialToHahn_mul (p q : ℂ[X]) : io (p * q) = io p * io q := by
  unfold io; rw [Polynomial.coe_mul, PowerSeries.coe_mul]

theorem polynomialToHahn_one : io 1 = 1 := by
  unfold io; rw [Polynomial.coe_one, PowerSeries.coe_one]

theorem polynomialToHahn_sub (p q : ℂ[X]) : io (p - q) = io p - io q := by
  unfold io; rw [Polynomial.coe_sub, PowerSeries.coe_sub]

theorem polynomialToHahn_injective {p q : ℂ[X]} (h : io p = io q) : p = q :=
  Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective h)

theorem polynomialToHahn_X : io X = HahnSeries.single 1 1 := by
  unfold io; rw [Polynomial.coe_X, PowerSeries.coe_X]

theorem polynomialToHahn_C (r : ℂ) : io (C r) = HahnSeries.single 0 r := by
  unfold io; rw [Polynomial.coe_C, PowerSeries.coe_C]; rfl

theorem polynomialToHahn_pow (p : ℂ[X]) (n : ℕ) : io (p ^ n) = io p ^ n := by
  induction n with
  | zero => simp [polynomialToHahn_one]
  | succ n ih => rw [pow_succ, pow_succ, polynomialToHahn_mul, ih]

theorem sg (n : ℕ) (b : ℤ) (r : ℂ) (h : 0 ≤ b + n) : HahnSeries.single (n : ℤ) (1 : ℂ) * HahnSeries.single b r = io (C r * X ^ (b + n).toNat) := by
  rw [polynomialToHahn_mul, polynomialToHahn_pow, polynomialToHahn_X, polynomialToHahn_C, HahnSeries.single_pow, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
  have e : (n : ℤ) + b = 0 + (b + n).toNat • (1 : ℤ) := by
    have := Int.toNat_of_nonneg h
    simp only [nsmul_eq_mul, mul_one, zero_add]
    omega
  rw [e]; simp

theorem prod_gaI_mul_eq_io_prod_X_sub_C (q₀ : ℝ) (α : List ℂ) (h0 : (0 : ℂ) ∉ α) : (α.map (invGammaLaurentSeries q₀)).prod * io (α.map fun z => 1 - C z * X).prod * HahnSeries.single (α.length : ℤ) (1 : ℂ) = io (α.map fun z : ℂ => X - C (((q₀ : ℂ) * z)⁻¹)).prod := by
  induction α with
  | nil => simp [polynomialToHahn_one]
  | cons z α ih =>
    have h0' : (0 : ℂ) ∉ α := fun h => h0 (List.mem_cons_of_mem _ h)
    have hz : z ≠ 0 := fun h => h0 (by simp [h])
    simp only [List.map_cons, List.prod_cons, List.length_cons, polynomialToHahn_mul]
    rw [← ih h0']
    have e1 : io (1 - C z * X) = 1 - HahnSeries.single 1 z := by
      rw [polynomialToHahn_sub, polynomialToHahn_one, polynomialToHahn_mul, polynomialToHahn_C, polynomialToHahn_X, HahnSeries.single_mul_single]; simp
    have hne : (1 : LaurentSeries ℂ) - HahnSeries.single 1 z ≠ 0 := by
      intro h
      have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
      simp at this
    have e2 : io (X - C ((q₀ * z)⁻¹)) = (1 - HahnSeries.single (-1) ((q₀ * z)⁻¹)) * HahnSeries.single 1 (1 : ℂ) := by
      rw [polynomialToHahn_sub, polynomialToHahn_X, polynomialToHahn_C, sub_mul, one_mul, HahnSeries.single_mul_single]; simp
    have e3 : HahnSeries.single (((α.length + 1 : ℕ) : ℤ)) (1 : ℂ) = HahnSeries.single 1 (1 : ℂ) * HahnSeries.single (α.length : ℤ) (1 : ℂ) := by
      rw [HahnSeries.single_mul_single]; congr 1
      · push_cast; ring
      · simp
    rw [e1, e2, e3]
    unfold invGammaLaurentSeries
    field_simp

theorem rootMultiplicity_list_prod₂ (α : List ℂ) (f : ℂ → ℂ[X]) (hf : ∀ z ∈ α, f z ≠ 0) (t : ℂ) : (α.map f).prod ≠ 0 ∧ (α.map f).prod.rootMultiplicity t = (α.map fun z => (f z).rootMultiplicity t).sum := by
  induction α with
  | nil => simp
  | cons z α ih =>
    obtain ⟨h1, h2⟩ := ih fun w hw => hf w (List.mem_cons_of_mem _ hw)
    have hz := hf z (List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hz h1, by rw [rootMultiplicity_mul (mul_ne_zero hz h1), h2]⟩

theorem cnt (α : List ℂ) (g : ℂ → ℕ) (s : ℂ) (h : ∀ z ∈ α, g z = if z = s then 1 else 0) : (α.map g).sum = α.count s := by
  induction α with
  | nil => simp
  | cons z α ih =>
    rw [List.map_cons, List.sum_cons, ih fun w hw => h w (List.mem_cons_of_mem _ hw), h z List.mem_cons_self, List.count_cons]
    simp only [beq_iff_eq]
    ring

theorem rmA (q₀ : ℝ) (hq : 1 < q₀) (z t : ℂ) (hz : z ≠ 0) (ht : t ≠ 0) : (X - C (((q₀ : ℂ) * z)⁻¹) : ℂ[X]).rootMultiplicity t⁻¹ = if z = t / q₀ then 1 else 0 := by
  have hq0 : (q₀ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q₀ ≠ 0)
  rw [rootMultiplicity_X_sub_C]
  congr 1
  rw [inv_inj, eq_iff_iff, eq_div_iff hq0, mul_comm]
  exact eq_comm

theorem rmB (z t : ℂ) (hz : z ≠ 0) (ht : t ≠ 0) : (1 - C z * X : ℂ[X]) ≠ 0 ∧ (1 - C z * X : ℂ[X]).rootMultiplicity t⁻¹ = if z = t then 1 else 0 := by
  have e : (1 - C z * X : ℂ[X]) = C (-z) * (X - C z⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hz]; simp; ring
  have h1 : (C (-z) * (X - C z⁻¹) : ℂ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hz)) (X_sub_C_ne_zero _)
  rw [e]
  refine ⟨h1, ?_⟩
  rw [rootMultiplicity_mul h1, rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C]
  congr 1
  rw [inv_inj, eq_iff_iff]
  exact eq_comm

theorem main : PolynomialQuotientOrderGamma := by
  intro q₀ P Q α G c' C₀ a e₀ e₁ hq hP hQ h0 hC hfin hQG hG
  have hN : ∀ e < -(((-e₀).toNat : ℕ) : ℤ), c' e = 0 := fun e he => hfin e (Or.inl (by have := Int.self_le_toNat (-e₀); omega))
  set N := (-e₀).toNat with hNd
  have hls := GeneralLinearForms.Proofs₂.HahnSeriesShift.shiftL c' N hN
  set φ : PowerSeries ℂ := PowerSeries.mk fun ν : ℕ => c' ((ν : ℤ) - N) with hφ
  set pt : ℂ[X] := PowerSeries.trunc (e₁ + N + 1).toNat φ with hpt
  have hpφ : (pt : PowerSeries ℂ) = φ := by
    ext ν
    rw [Polynomial.coeff_coe, hpt, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · rw [hφ, PowerSeries.coeff_mk]
      exact (hfin _ (Or.inr (by have := Int.self_le_toNat (e₁ + N + 1); omega))).symm
  rw [← hpφ] at hls
  set A : ℂ[X] := (α.map fun z : ℂ => X - C (((q₀ : ℂ) * z)⁻¹)).prod with hA
  set Bp : ℂ[X] := (α.map fun z : ℂ => 1 - C z * X).prod with hB
  have hga := prod_gaI_mul_eq_io_prod_X_sub_C q₀ α h0
  have hk : 0 ≤ (a + -(N : ℤ)) + ((N + a.natAbs : ℕ) : ℤ) := by have := neg_abs_le a; push_cast; omega
  have s1 := sg (N + a.natAbs) (a + -(N : ℤ)) C₀ hk
  have s2 := sg α.length ((N + a.natAbs : ℕ) : ℤ) 1 (by positivity)
  have s3 : HahnSeries.single a C₀ * HahnSeries.single (-(N : ℤ)) (1 : ℂ) = HahnSeries.single (a + -(N : ℤ)) C₀ := by
    rw [HahnSeries.single_mul_single, mul_one]
  have E : Q * (C C₀ * X ^ ((a + -(N : ℤ)) + ((N + a.natAbs : ℕ) : ℤ)).toNat) * A * pt = P * Bp * (C 1 * X ^ (((N + a.natAbs : ℕ) : ℤ) + α.length).toNat) := by
    apply polynomialToHahn_injective
    simp only [polynomialToHahn_mul (_ * _), polynomialToHahn_mul Q, polynomialToHahn_mul P]
    rw [← s1, ← s2, ← s3, ← hga]
    have hP' : io P = io Q * (HahnSeries.single a C₀ * (α.map (invGammaLaurentSeries q₀)).prod * (HahnSeries.single (-(N : ℤ)) (1 : ℂ) * io pt)) := by
      unfold io at *
      rw [← hQG, hG, hls]
    rw [hP']
    ring
  have hαz : ∀ z ∈ α, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hAl := fun t => rootMultiplicity_list_prod₂ α (fun z : ℂ => X - C (((q₀ : ℂ) * z)⁻¹)) (fun z _ => X_sub_C_ne_zero _) t
  have hBl := fun t => rootMultiplicity_list_prod₂ α (fun z : ℂ => 1 - C z * X) (fun z hz => (rmB z 1 (hαz z hz) one_ne_zero).1) t
  have hXn : ∀ (r : ℂ) (i : ℕ), r ≠ 0 → (C r * X ^ i : ℂ[X]) ≠ 0 := fun r i hr => mul_ne_zero (C_ne_zero.mpr hr) (pow_ne_zero _ X_ne_zero)
  have hR : P * Bp * (C 1 * X ^ (((N + a.natAbs : ℕ) : ℤ) + α.length).toNat) ≠ 0 := mul_ne_zero (mul_ne_zero hP (hBl 0).1) (hXn 1 _ one_ne_zero)
  have hpt0 : pt ≠ 0 := by
    intro h; rw [h, mul_zero] at E; exact hR E.symm
  refine ⟨(pt.roots.filter (· ≠ 0)).map (·⁻¹), ?_, fun t ht => ?_⟩
  · intro h
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.mp h
    exact (Multiset.mem_filter.mp hz).2 (inv_eq_zero.mp hz0)
  · have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
    have hX0 : ∀ (r : ℂ) (i : ℕ), r ≠ 0 → (C r * X ^ i : ℂ[X]).rootMultiplicity t⁻¹ = 0 := fun r i hr =>
      rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_mul, eval_C, eval_pow, eval_X]; exact mul_ne_zero hr (pow_ne_zero _ hti))
    have hm := congrArg (rootMultiplicity t⁻¹) E
    rw [rootMultiplicity_mul (by rw [E]; exact hR), rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hQ (hXn _ _ hC)) (hAl 0).1), rootMultiplicity_mul (mul_ne_zero hQ (hXn _ _ hC)), hX0 _ _ hC,
      rootMultiplicity_mul hR, rootMultiplicity_mul (mul_ne_zero hP (hBl 0).1), hX0 _ _ one_ne_zero, (hAl _).2, (hBl _).2,
      cnt α _ (t / q₀) (fun z hz => rmA q₀ hq z t (hαz z hz) ht), cnt α _ t (fun z hz => (rmB z t (hαz z hz) ht).2)] at hm
    have hc : ((pt.roots.filter (· ≠ 0)).map (·⁻¹)).count t = pt.rootMultiplicity t⁻¹ := by
      have := Multiset.count_map_eq_count' (fun z : ℂ => z⁻¹) (pt.roots.filter (· ≠ 0)) inv_injective t⁻¹
      simp only [inv_inv] at this
      rw [this, Multiset.count_filter, if_pos hti, count_roots]
    rw [hc]
    omega

end GeneralLinearForms.Proofs₂.PolynomialOrderOfVanishing
