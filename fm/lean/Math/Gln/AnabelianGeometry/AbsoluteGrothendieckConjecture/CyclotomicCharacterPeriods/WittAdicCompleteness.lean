import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Defs

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.SenDataFromTilt.T1
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem witt_eq_zero_of_prime_mul_eq_zero (w : wittTiltIntegers p) (h : (p : wittTiltIntegers p) * w = 0) : w = 0 :=
  WittVector.eq_zero_of_p_mul_eq_zero w (by rw [mul_comm]; exact h)

theorem mem_span_prime_pow_smul_top_iff_dvd (w : wittTiltIntegers p) (n : ℕ) :
    w ∈ (Ideal.span {(p : wittTiltIntegers p)} ^ n • (⊤ : Submodule (wittTiltIntegers p) (wittTiltIntegers p))) ↔
      (p : wittTiltIntegers p) ^ n ∣ w := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem wittTilt_eq_zero_of_forall_prime_pow_dvd (w : wittTiltIntegers p) (h : ∀ n : ℕ, (p : wittTiltIntegers p) ^ n ∣ w) : w = 0 :=
  IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := Ideal.span {(p : wittTiltIntegers p)})) w
    (fun n => by rw [SModEq.zero, mem_span_prime_pow_smul_top_iff_dvd]; exact h n)

theorem wittTilt_exists_padic_limit (g : ℕ → wittTiltIntegers p) (h : ∀ n : ℕ, (p : wittTiltIntegers p) ^ n ∣ g (n + 1) - g n) :
    ∃ L : wittTiltIntegers p, ∀ n : ℕ, (p : wittTiltIntegers p) ^ n ∣ L - g n := by
  have hc : ∀ m n : ℕ, m ≤ n → (p : wittTiltIntegers p) ^ m ∣ g n - g m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have e : g (n + 1) - g m = (g (n + 1) - g n) + (g n - g m) := by ring
      rw [e]; exact dvd_add ((pow_dvd_pow _ hmn).trans (h n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (IsAdicComplete.toIsPrecomplete (I := Ideal.span {(p : wittTiltIntegers p)})) (f := g)
    (fun {m n} hmn => by rw [SModEq.sub_mem, mem_span_prime_pow_smul_top_iff_dvd]; exact dvd_sub_comm.mp (hc m n hmn))
  exact ⟨L, fun n => dvd_sub_comm.mp ((mem_span_prime_pow_smul_top_iff_dvd _ n).mp (SModEq.sub_mem.mp (hL n)))⟩

variable {ι M : Type} [Fintype ι] [AddCommGroup M] [Module (wittTiltIntegers p) M]

theorem wittTilt_free_eq_zero_of_prime_smul_eq_zero (b : Module.Basis ι (wittTiltIntegers p) M) (x : M) (h : (p : wittTiltIntegers p) • x = 0) :
    x = 0 := by
  apply b.equivFun.injective
  funext i
  have e := congrFun (congrArg b.equivFun h) i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at e
  rw [witt_eq_zero_of_prime_mul_eq_zero _ e, map_zero, Pi.zero_apply]

theorem wittTilt_free_eq_zero_of_forall_prime_pow_smul (b : Module.Basis ι (wittTiltIntegers p) M) (x : M)
    (h : ∀ n : ℕ, ∃ y : M, x = (p : wittTiltIntegers p) ^ n • y) : x = 0 := by
  apply b.equivFun.injective
  funext i
  rw [map_zero, Pi.zero_apply]
  refine wittTilt_eq_zero_of_forall_prime_pow_dvd _ (fun n => ?_)
  obtain ⟨y, hy⟩ := h n
  exact ⟨b.equivFun y i, by rw [hy, map_smul, Pi.smul_apply, smul_eq_mul]⟩

theorem wittTilt_free_exists_padic_limit (b : Module.Basis ι (wittTiltIntegers p) M) (g : ℕ → M)
    (h : ∀ n : ℕ, ∃ y : M, g (n + 1) - g n = (p : wittTiltIntegers p) ^ n • y) :
    ∃ L : M, ∀ n : ℕ, ∃ y : M, L - g n = (p : wittTiltIntegers p) ^ n • y := by
  have hi : ∀ i : ι, ∃ L : wittTiltIntegers p, ∀ n : ℕ, ∃ c : wittTiltIntegers p,
      L - b.equivFun (g n) i = (p : wittTiltIntegers p) ^ n * c := fun i =>
    wittTilt_exists_padic_limit _ (fun n => by
      obtain ⟨y, hy⟩ := h n
      exact ⟨b.equivFun y i, by
        rw [← Pi.sub_apply, ← map_sub, hy, map_smul, Pi.smul_apply, smul_eq_mul]⟩)
  choose L hL using hi
  choose c hc using hL
  refine ⟨b.equivFun.symm L, fun n => ⟨b.equivFun.symm (fun i => c i n), ?_⟩⟩
  apply b.equivFun.injective
  funext i
  rw [map_sub, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  exact hc i n

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
