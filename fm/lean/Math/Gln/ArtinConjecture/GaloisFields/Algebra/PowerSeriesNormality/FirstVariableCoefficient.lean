import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ChangeOfVariables
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.TensorReducedPrincipalKernel
open MvPowerSeries

theorem weighted_sum_bound (B : ℕ) : ∀ (n : ℕ) (a : Fin (n+1) → ℕ), (∀ j, a j < B) →
    ∑ j, a j * B ^ (n - (j : ℕ)) < B ^ (n+1)
  | 0, a, ha => by simpa using ha 0
  | n+1, a, ha => by
    rw [Fin.sum_univ_succ]
    have e : ∀ j : Fin (n+1), n + 1 - ((Fin.succ j : Fin (n+2)) : ℕ) = n - (j : ℕ) := by
      intro j; simp [Fin.val_succ]
    simp only [e, Fin.val_zero, Nat.sub_zero]
    have h1 := weighted_sum_bound B n (fun j => a j.succ) (fun j => ha _)
    have h2 : (a 0 + 1) * B ^ (n+1) ≤ B * B ^ (n+1) := Nat.mul_le_mul_right _ (ha 0)
    calc a 0 * B ^ (n+1) + ∑ j : Fin (n+1), a j.succ * B ^ (n - (j : ℕ))
        < a 0 * B ^ (n+1) + B ^ (n+1) := by omega
      _ = (a 0 + 1) * B ^ (n+1) := by ring
      _ ≤ B ^ (n+1+1) := by rw [pow_succ' B (n+1)]; exact h2

theorem wlt (B : ℕ) : ∀ (n : ℕ) (a b : Fin (n+1) → ℕ), (∀ j, a j < B) → ∀ i : Fin (n+1),
    (∀ j < i, a j = b j) → a i < b i →
    ∑ j, a j * B ^ (n - (j : ℕ)) < ∑ j, b j * B ^ (n - (j : ℕ))
  | 0, a, b, _, i, _, h2 => by
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this; simpa using h2
  | n+1, a, b, ha, i, h1, h2 => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => b j * B ^ (n + 1 - (j : ℕ)))]
    have e : ∀ j : Fin (n+1), n + 1 - ((Fin.succ j : Fin (n+2)) : ℕ) = n - (j : ℕ) := by
      intro j; simp [Fin.val_succ]
    simp only [e, Fin.val_zero, Nat.sub_zero]
    refine Fin.cases ?_ (fun i' => ?_) i h1 h2
    · intro _ h2
      have t := weighted_sum_bound B n (fun j => a j.succ) (fun j => ha _)
      have h3 : (a 0 + 1) * B ^ (n+1) ≤ b 0 * B ^ (n+1) := Nat.mul_le_mul_right _ h2
      have h4 : 0 ≤ ∑ j : Fin (n+1), b j.succ * B ^ (n - (j : ℕ)) := Nat.zero_le _
      nlinarith
    · intro h1 h2
      have h0 : a 0 = b 0 := h1 0 (Fin.succ_pos _)
      have := wlt B n (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) i'
        (fun j hj => h1 j.succ (Fin.succ_lt_succ_iff.2 hj)) h2
      rw [h0]; omega

variable (S : Type) [CommRing S] (n M : ℕ)

def rho : MvPowerSeries (Fin (n+1)) S →+* PowerSeries S :=
  (PowerSeries.map (constantCoeff : MvPowerSeries (Fin n) S →+* S)).comp (finSuccEquiv S n).toRingHom

theorem rho_coeff (p : MvPowerSeries (Fin (n+1)) S) (m : ℕ) :
    PowerSeries.coeff m (rho S n p) = coeff (Finsupp.single 0 m) p := by
  simp only [rho, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe]
  rw [coeff_coeff_finSuccEquiv]
  have e : (Finsupp.cons m 0 : Fin (n+1) →₀ ℕ) = Finsupp.single 0 m := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Finsupp.single_apply, Fin.succ_ne_zero]
  rw [e]

theorem rho_av_eq_X_pow (j : Fin (n+1)) : rho S n (av S n M j) = PowerSeries.X ^ ((M+1) ^ (n - (j : ℕ))) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [rho, av, finSuccEquiv_X_zero]
  · simp [rho, av, finSuccEquiv_X_succ, finSuccEquiv_X_zero]

def ExponentWeight₂ (d : Fin (n+1) →₀ ℕ) : ℕ := d.sum fun j e => (M+1) ^ (n - (j : ℕ)) * e

theorem Wt_eq (d : Fin (n+1) →₀ ℕ) : ExponentWeight₂ n M d = ∑ j, d j * (M+1) ^ (n - (j : ℕ)) := by
  rw [ExponentWeight₂, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeff_sig (h : MvPowerSeries (Fin (n+1)) S) (m : ℕ) :
    coeff (Finsupp.single 0 m) (sig S n M h) = ∑ᶠ d, coeff d h * (if m = ExponentWeight₂ n M d then 1 else 0) := by
  rw [sig_apply, coeff_subst (ha S n M)]
  congr 1; funext d
  rw [smul_eq_mul, ← rho_coeff, map_finsuppProd]
  simp only [map_pow, rho_av_eq_X_pow]
  simp only [Finsupp.prod, ExponentWeight₂, Finsupp.sum, ← pow_mul, Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]

theorem key (h : MvPowerSeries (Fin (n+1)) S) (hh : h ≠ 0) :
    ∃ M m, coeff (Finsupp.single 0 m) (sig S n M h) ≠ 0 := by
  obtain ⟨d0, hd0⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hh
  refine ⟨∑ j, d0 j, ExponentWeight₂ n (∑ j, d0 j) d0, ?_⟩
  rw [coeff_sig, finsum_eq_single _ d0]
  · simpa using coeff_ne_zero_of_lexOrder hd0.symm
  · intro d hd
    by_cases hc : coeff d h = 0
    · simp [hc]
    have hle := lexOrder_le_of_coeff_ne_zero hc
    rw [hd0] at hle
    have hlt : toLex d0 < toLex d :=
      lt_of_le_of_ne (WithTop.coe_le_coe.1 hle) (fun e => hd (toLex.injective e).symm)
    obtain ⟨i, h1, h2⟩ := Finsupp.Lex.lt_iff.1 hlt
    have := wlt (∑ j, d0 j + 1) n d0 d
      (fun j => Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
      i (fun j hj => h1 j hj) h2
    rw [if_neg, mul_zero]
    rw [Wt_eq, Wt_eq]; omega

end ArtinGaloisProofs.TensorReducedPrincipalKernel
