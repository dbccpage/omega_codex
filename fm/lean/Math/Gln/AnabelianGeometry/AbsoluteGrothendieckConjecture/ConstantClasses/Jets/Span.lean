import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Jets
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {k : ℕ}

theorem planeCoeff_add (f g : IteratedPowerSeries K) (i j : ℕ) : co (f + g) i j = co f i j + co g i j := by simp [co]
theorem planeCoeff_sub (f g : IteratedPowerSeries K) (i j : ℕ) : co (f - g) i j = co f i j - co g i j := by simp [co]
theorem smul_eq_planeConst_mul (c : K) (f : IteratedPowerSeries K) : c • f = kC c * f := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]; rfl
theorem planeCoeff_smul (c : K) (f : IteratedPowerSeries K) (i j : ℕ) : co (c • f) i j = c * co f i j := by simp [co]

theorem degreeVanishing_add_of_degreeVanishing {f g : IteratedPowerSeries K} (hf : Deg k f) (hg : Deg k g) : Deg k (f + g) := fun i j h => by
  rw [planeCoeff_add, hf i j h, hg i j h, add_zero]
theorem degreeVanishing_of_zero : Deg k (0 : IteratedPowerSeries K) := fun i j _ => by simp [co]
theorem degreeVanishing_mul_of_right (f : IteratedPowerSeries K) {g : IteratedPowerSeries K} (hg : Deg k g) : Deg k (f * g) := fun i j h => by
  rw [co_mul]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  rw [hg _ _ (by omega), mul_zero]
theorem degreeVanishing_sum {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries K} (hf : ∀ i ∈ s, Deg k (f i)) : Deg k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Deg k) (fun _ _ => degreeVanishing_add_of_degreeVanishing) degreeVanishing_of_zero hf

theorem planeCoeff_monomial (a b i j : ℕ) :
    co ((X : IteratedPowerSeries K) ^ a * C (X : PowerSeries K) ^ b) i j = if i = a ∧ j = b then 1 else 0 := by
  rw [co, ← map_pow, coeff_mul_C, coeff_X_pow]
  by_cases h : i = a
  · simp [h, coeff_X_pow]
  · simp [h]

theorem deg_C_X_pow {b : ℕ} (hb : k < b) : Deg k ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ b) := fun i j h => by
  have := planeCoeff_monomial (K := K) 0 b i j
  rw [pow_zero, one_mul] at this
  rw [this, if_neg (by omega)]

theorem mem_subalgebra_of_X_pow_mem (S : Subalgebra K (IteratedPowerSeries K)) (hD : ∀ f, Deg k f → f ∈ S) (hy : (C (X : PowerSeries K) : IteratedPowerSeries K) ∈ S)
    (f : IteratedPowerSeries K) (hf : ∀ i j, co f i j ≠ 0 → (X : IteratedPowerSeries K) ^ i ∈ S) : f ∈ S := by
  have h1 : Deg k (f - ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      co f a b • ((X : IteratedPowerSeries K) ^ a * C (X : PowerSeries K) ^ b)) := fun i j h => by
    have : ∀ (s : Finset ℕ) (g : ℕ → IteratedPowerSeries K), co (∑ a ∈ s, g a) i j = ∑ a ∈ s, co (g a) i j := fun s g => by simp [co]
    simp only [planeCoeff_sub, this, planeCoeff_smul, planeCoeff_monomial]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · intro b _ hb; simp [hb.symm]
    · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
  rw [← sub_add_cancel f (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      co f a b • ((X : IteratedPowerSeries K) ^ a * C (X : PowerSeries K) ^ b))]
  refine S.add_mem (hD _ h1) (S.sum_mem fun a _ => S.sum_mem fun b _ => ?_)
  by_cases h : co f a b = 0
  · rw [h, zero_smul]; exact S.zero_mem
  · exact S.smul_mem (S.mul_mem (hf a b h) (S.pow_mem hy b)) _

theorem mem_subalgebra_of_planeExp_mem (S : Subalgebra K (IteratedPowerSeries K)) (hD : ∀ f, Deg k f → f ∈ S) (hy : (C (X : PowerSeries K) : IteratedPowerSeries K) ∈ S)
    {b c : K} (hb : b ≠ 0) (he : ex b c ∈ S) (f : IteratedPowerSeries K) : f ∈ S := by
  have h0 : ex 0 (-c) ∈ S := mem_subalgebra_of_X_pow_mem S hD hy _ fun i j h => by
    rcases i with _ | i
    · rw [pow_zero]; exact S.one_mem
    · exact absurd (by rw [co_ex]; simp) h
  have h1 : ex b 0 - 1 ∈ S := by
    have := S.mul_mem he h0
    rw [← ex_add, add_zero, add_neg_cancel] at this
    exact S.sub_mem this S.one_mem
  obtain ⟨g, hg⟩ : (X : IteratedPowerSeries K) ^ 2 ∣ ex b 0 - 1 - kC b * X := X_pow_dvd_iff.mpr fun m hm => by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [ex, expSeries_zero₅, kC, coeff_one]
  have h2 : ex b 0 - 1 = X * (kC b + X * g) := by linear_combination hg
  have h3 : ∀ n i : ℕ, k + 1 ≤ i + n → (X : IteratedPowerSeries K) ^ i ∈ S := by
    intro n
    induction n with
    | zero =>
      intro i hi
      refine hD _ fun a b h => ?_
      have := planeCoeff_monomial (K := K) i 0 a b
      rw [pow_zero, mul_one] at this
      rw [this, if_neg (by omega)]
    | succ n ih =>
      intro i hi
      obtain ⟨g', hg'⟩ := sub_dvd_pow_sub_pow (kC b + X * g : IteratedPowerSeries K) (kC b) i
      have h4 : (ex b 0 - 1) ^ i - kC b ^ i * X ^ i = X ^ (i + 1) * (g * g') := by
        rw [h2, mul_pow]; linear_combination X ^ i * hg'
      have h5 : (X ^ (i + 1) * (g * g') : IteratedPowerSeries K) ∈ S := mem_subalgebra_of_X_pow_mem S hD hy _ fun a j h => ih a (by
        by_contra hlt
        exact h (by rw [co, X_pow_dvd_iff.mp (dvd_mul_right _ _) a (by omega), map_zero]))
      have h6 : (X : IteratedPowerSeries K) ^ i = (b ^ i)⁻¹ • ((ex b 0 - 1) ^ i - X ^ (i + 1) * (g * g')) := by
        rw [← h4, sub_sub_cancel, smul_eq_planeConst_mul, ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero i hb),
          map_one, one_mul]
      rw [h6]
      exact S.smul_mem (S.sub_mem (S.pow_mem h1 i) h5) _
  exact mem_subalgebra_of_X_pow_mem S hD hy f fun i _ _ => h3 (k + 1) i (by omega)

theorem exists_degreeVanishing_sub_sum_pow_mul {A : Type} [CommRing A] {R N : ℕ} (j : A →+* IteratedPowerSeries K) (v : Fin N → Fin R → A)
    (hv : ∀ u : Fin R → A, ∃ a : Fin N → K, ∀ r, Deg k (j (u r) - ∑ l, kC (a l) * j (v l r)))
    {b c : K} (hb : b ≠ 0) (g0 : A) (he : j g0 = ex b c) (u : Fin R → IteratedPowerSeries K) :
    ∃ a : Fin (k + 1) × Fin N → K, ∀ r,
      Deg k (u r - ∑ l, kC (a l) * (C (X : PowerSeries K) ^ (l.1 : ℕ) * j (v l.2 r))) := by
  let W : Submodule K (Fin R → IteratedPowerSeries K) :=
    { carrier := {u | ∃ a : Fin (k + 1) × Fin N → K, ∀ r,
        Deg k (u r - ∑ l, kC (a l) * (C (X : PowerSeries K) ^ (l.1 : ℕ) * j (v l.2 r)))}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, fun r => ?_⟩
        convert degreeVanishing_add_of_degreeVanishing (ha r) (hb r) using 1
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
      zero_mem' := ⟨0, fun r => by simpa using degreeVanishing_of_zero⟩
      smul_mem' := by
        rintro t x ⟨a, ha⟩
        refine ⟨t • a, fun r => ?_⟩
        convert degreeVanishing_mul_of_right (kC t) (ha r) using 1
        simp only [Pi.smul_apply, smul_eq_planeConst_mul, smul_eq_mul, map_mul, mul_sub, Finset.mul_sum, mul_assoc] }
  have hWD : ∀ x : Fin R → IteratedPowerSeries K, (∀ r, Deg k (x r)) → x ∈ W := fun x hx => ⟨0, fun r => by simpa using hx r⟩
  have hgen : ∀ (n : ℕ) (x : Fin R → A), (fun r => (C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j (x r)) ∈ W := by
    intro n x
    by_cases hn : k < n
    · exact hWD _ fun r => by rw [mul_comm]; exact degreeVanishing_mul_of_right _ (deg_C_X_pow hn)
    · obtain ⟨a, ha⟩ := hv x
      refine ⟨fun l => if l.1 = ⟨n, by omega⟩ then a l.2 else 0, fun r => ?_⟩
      convert degreeVanishing_mul_of_right (C (X : PowerSeries K) ^ n) (ha r) using 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨n, by omega⟩ : Fin (k + 1))]
      · simp only [if_true, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      · intro b _ hb; simp [hb]
      · simp
  have hst : ∀ (n : ℕ) (g : A), ∀ x ∈ W, ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j g) • x ∈ W := by
    rintro n g x ⟨a, ha⟩
    have : ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j g) • x = (fun r => (C (X : PowerSeries K) ^ n * j g) *
        (x r - ∑ l, kC (a l) * (C (X : PowerSeries K) ^ (l.1 : ℕ) * j (v l.2 r)))) +
        ∑ l, a l • fun r => (C (X : PowerSeries K) : IteratedPowerSeries K) ^ (n + l.1) * j (g * v l.2 r) := by
      funext r
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_planeConst_mul, smul_eq_mul, mul_sub, Finset.mul_sum,
        map_mul, pow_add]
      rw [sub_add, eq_comm, sub_eq_self, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact W.add_mem (hWD _ fun r => degreeVanishing_mul_of_right _ (ha r)) (W.sum_mem fun l _ => W.smul_mem _ (hgen _ _))
  let S : Subalgebra K (IteratedPowerSeries K) :=
    { carrier := {f | ∀ x ∈ W, f • x ∈ W}
      mul_mem' := fun ha hb x hx => by rw [mul_smul]; exact ha _ (hb x hx)
      add_mem' := fun ha hb x hx => by rw [add_smul]; exact W.add_mem (ha x hx) (hb x hx)
      algebraMap_mem' := fun t x hx => by rw [algebraMap_smul]; exact W.smul_mem t hx }
  have hS : ∀ f, f ∈ S := mem_subalgebra_of_planeExp_mem (k := k) S
    (fun f hf x _ => hWD _ fun r => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact degreeVanishing_mul_of_right _ hf)
    (fun x hx => by simpa using hst 1 1 x hx) hb (fun x hx => by simpa [he] using hst 0 g0 x hx)
  have hu : u = ∑ r, u r • fun r' => (C (X : PowerSeries K) : IteratedPowerSeries K) ^ 0 * j ((Pi.single r 1 : Fin R → A) r') := by
    funext r'
    simp [Pi.single_apply, apply_ite j]
  show u ∈ W
  rw [hu]
  exact W.sum_mem fun r _ => hS _ _ (hgen 0 _)

end
end AbsoluteGrothendieck.ConstantClassPlane.Jets
