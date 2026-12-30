import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.InducingExponents
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Statements
section
open Filter Complex
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open BaseChangeAndInduction
theorem ev_half (u : ℂ) : ∀ᶠ s in codiscrete ℂ, ∀ t : ℤ, 2 * (s + u) ≠ t := by
  have d : Differentiable ℂ fun s : ℂ => Complex.sin (Real.pi * (2 * (s + u))) := by fun_prop
  have n : (fun s : ℂ => Complex.sin (Real.pi * (2 * (s + u)))) ≠ 0 := fun e => by
    have := congrFun e (1 / 4 - u)
    simp only [Pi.zero_apply] at this
    rw [show (Real.pi : ℂ) * (2 * (1 / 4 - u + u)) = (Real.pi / 2 : ℝ) by push_cast; ring, ← Complex.ofReal_sin,
      Real.sin_pi_div_two] at this
    simp at this
  filter_upwards [TotallyRealFunctoriality.InductionCentralCharacter.nz_ev d n] with s h t e
  apply h
  rw [e, mul_comm, Complex.sin_eq_zero_iff.2 ⟨t, rfl⟩]
theorem sin_ne {a : ℂ} (h : ∀ t : ℤ, a ≠ t) : Complex.sin (Real.pi * a) ≠ 0 := fun e => by
  obtain ⟨t, ht⟩ := Complex.sin_eq_zero_iff.1 e
  exact h t (mul_right_cancel₀ (show (Real.pi : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) (by rw [mul_comm, ht]))
theorem gammaComplex_mul_gammaComplex_one_sub (a : ℂ) : Gammaℂ a * Gammaℂ (1 - a) = 2 / Complex.sin (Real.pi * a) := by
  have p : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have q : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : (2 * Real.pi : ℂ) ^ (-a) * (2 * Real.pi : ℂ) ^ (-(1 - a)) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ p, show -a + -(1 - a) = -1 by ring, Complex.cpow_neg_one]
  rw [Gammaℂ_def, Gammaℂ_def]
  calc _ = 4 * ((2 * Real.pi : ℂ) ^ (-a) * (2 * Real.pi : ℂ) ^ (-(1 - a))) * (Complex.Gamma a * Complex.Gamma (1 - a)) := by ring
    _ = _ := by
      rw [e, Complex.Gamma_mul_Gamma_one_sub]
      field_simp
      ring
theorem gammaComplex_ne_zero_of_ne_intCast {a : ℂ} (h : ∀ t : ℤ, a ≠ t) : Gammaℂ a ≠ 0 := fun e => by
  have := gammaComplex_mul_gammaComplex_one_sub a
  rw [e, zero_mul] at this
  exact div_ne_zero two_ne_zero (sin_ne h) this.symm
theorem iC0 (x : ℂ) : RankinSelbergTheory.iC 0 x = (Gammaℂ x)⁻¹ := by simp [RankinSelbergTheory.iC]
def hC (p q s : ℂ) : ℂ := RankinSelbergTheory.iC 0 (s + p) / RankinSelbergTheory.iC 0 (1 - s - q)
theorem complexTateFactor_natCast (k : ℕ) (u s : ℂ) : gC k u s = I ^ k * hC (u + (k : ℂ) / 2) (u - (k : ℂ) / 2) s := by
  simp only [hC, iC0]
  simp only [gC, RankinSelbergTheory.iC, Int.natAbs_natCast, mul_div_assoc]
  congr 3 <;> ring_nf
theorem complexTateFactor_neg_natCast (k : ℕ) (u s : ℂ) (h : ∀ t : ℤ, 2 * (s + u) ≠ t) :
    gC (-(k : ℤ)) u s = I ^ (-(k : ℤ)) * hC (u - (k : ℂ) / 2) (u + (k : ℂ) / 2) s := by
  set a := s + u - (k : ℂ) / 2 with ha
  have an : ∀ t : ℤ, a ≠ t := fun t e => h (2 * t + k) (by
    have : s + u = t + (k : ℂ) / 2 := by rw [← e, ha]; ring
    rw [this]; push_cast; ring)
  have an' : ∀ t : ℤ, a + k ≠ t := fun t e => an (t - k) (by push_cast; rw [← e]; ring)
  have ar : ∀ t : ℤ, 1 - a ≠ t := fun t e => an (1 - t) (by push_cast; rw [← e]; ring)
  have ar' : ∀ t : ℤ, 1 - (a + k) ≠ t := fun t e => an' (1 - t) (by push_cast; rw [← e]; ring)
  have r1 := gammaComplex_mul_gammaComplex_one_sub a
  have r2 := gammaComplex_mul_gammaComplex_one_sub (a + k)
  rw [show (Real.pi : ℂ) * (a + k) = Real.pi * a + k * Real.pi by ring, Complex.sin_antiperiodic.add_nat_mul_eq k] at r2
  have s0 := sin_ne an
  have n1 := gammaComplex_ne_zero_of_ne_intCast an
  have n2 := gammaComplex_ne_zero_of_ne_intCast an'
  have n3 := gammaComplex_ne_zero_of_ne_intCast ar
  have n4 := gammaComplex_ne_zero_of_ne_intCast ar'
  have i0 : I ^ (-(k : ℤ)) * (-1) ^ k = I ^ k := by
    have e : (-1 : ℂ) ^ k = I ^ k * I ^ k := by rw [← mul_pow]; simp
    have n : I ^ k ≠ 0 := pow_ne_zero _ I_ne_zero
    rw [zpow_neg, zpow_natCast, e]
    field_simp
  simp only [hC, iC0]
  simp only [gC, RankinSelbergTheory.iC, Int.natAbs_neg, Int.natAbs_natCast]
  rw [show s + u + (k : ℂ) / 2 = a + k by rw [ha]; ring, show 1 - s - u + (k : ℂ) / 2 = 1 - a by rw [ha]; ring,
    show s + (u - (k : ℂ) / 2) = a by rw [ha]; ring, show 1 - s - (u + (k : ℂ) / 2) = 1 - a - k by rw [ha]; ring]
  rw [show 1 - a - k = 1 - (a + k) by ring]
  have hc : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have c0 : (-1 : ℂ) ^ k ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have ci : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := inv_eq_of_mul_eq_one_left hc
  have r3 : Gammaℂ (a + k) * Gammaℂ (1 - (a + k)) = (-1) ^ k * (Gammaℂ a * Gammaℂ (1 - a)) := by
    have : 2 / ((-1 : ℂ) ^ k * Complex.sin (Real.pi * a)) = ((-1 : ℂ) ^ k)⁻¹ * (2 / Complex.sin (Real.pi * a)) := by
      field_simp
    rw [r2, r1, this, ci]
  rw [← i0]
  generalize I ^ (-(k : ℤ)) = J at *
  generalize (-1 : ℂ) ^ k = c at *
  rw [div_inv_eq_mul, div_inv_eq_mul]
  field_simp
  linear_combination -J * r3
theorem complexTateFactor_eq_exponents (l : ℤ) (u s : ℂ) (h : ∀ t : ℤ, 2 * (s + u) ≠ t) :
    gC l u s = I ^ l * hC (u + (l : ℂ) / 2) (u - (l : ℂ) / 2) s := by
  obtain ⟨k, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [complexTateFactor_natCast k u s, zpow_natCast]; simp
  · rw [complexTateFactor_neg_natCast k u s h]
    push_cast
    congr 2 <;> ring
theorem prod_map_eq {ι : Type} [Fintype ι] {a b : ι → ℂ} (h : Finset.univ.val.map a = Finset.univ.val.map b) (f : ℂ → ℂ) :
    ∏ i, f (a i) = ∏ i, f (b i) := by
  have := congrArg (fun M => (M.map f).prod) h
  simpa only [Multiset.map_map, Function.comp, Finset.prod_eq_multiset_prod] using this
theorem sum_map_eq {ι : Type} [Fintype ι] {a b : ι → ℂ} (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∑ i, a i = ∑ i, b i := by
  have := congrArg Multiset.sum h
  simpa only [Finset.sum_eq_multiset_sum] using this
theorem prod_complexTateFactor_of_exponents_eq {ι : Type} [Fintype ι] (l : ℤ) (z : ℂ) {l₁ l₂ : ι → ℤ} {z₁ z₂ : ι → ℂ}
    (hp : Finset.univ.val.map (fun j => z₁ j + (l₁ j : ℂ) / 2) = Finset.univ.val.map fun j => z₂ j + (l₂ j : ℂ) / 2)
    (hq : Finset.univ.val.map (fun j => z₁ j - (l₁ j : ℂ) / 2) = Finset.univ.val.map fun j => z₂ j - (l₂ j : ℂ) / 2) :
    MeromorphicEq (fun s => ∏ j, gC (l + l₁ j) (z + z₁ j) s) fun s => ∏ j, gC (l + l₂ j) (z + z₂ j) s := by
  have e1 : ∀ᶠ s in codiscrete ℂ, ∀ j, ∀ t : ℤ, 2 * (s + (z + z₁ j)) ≠ t := eventually_all.2 fun j => ev_half _
  have e2 : ∀ᶠ s in codiscrete ℂ, ∀ j, ∀ t : ℤ, 2 * (s + (z + z₂ j)) ≠ t := eventually_all.2 fun j => ev_half _
  have sl : ∑ j, l₁ j = ∑ j, l₂ j := by
    have a := sum_map_eq hp
    have b := sum_map_eq hq
    have : ((∑ j, l₁ j : ℤ) : ℂ) = (∑ j, l₂ j : ℤ) := by
      have d : ∀ (z' : ι → ℂ) (l' : ι → ℤ), ∑ j, (z' j + (l' j : ℂ) / 2) - ∑ j, (z' j - (l' j : ℂ) / 2) = ∑ j, (l' j : ℂ) :=
        fun z' l' => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      push_cast
      rw [← d z₁ l₁, ← d z₂ l₂, a, b]
    exact_mod_cast this
  have key : ∀ (l' : ι → ℤ) (z' : ι → ℂ) (s : ℂ), (∀ j, ∀ t : ℤ, 2 * (s + (z + z' j)) ≠ t) →
      ∏ j, gC (l + l' j) (z + z' j) s = (∏ j, I ^ (l + l' j)) *
      ((∏ j, RankinSelbergTheory.iC 0 (s + (z + (l : ℂ) / 2) + (z' j + (l' j : ℂ) / 2))) /
        ∏ j, RankinSelbergTheory.iC 0 (1 - s - (z - (l : ℂ) / 2) - (z' j - (l' j : ℂ) / 2))) := fun l' z' s h => by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [complexTateFactor_eq_exponents _ _ _ (h j), hC]
    push_cast
    congr 3 <;> ring
  filter_upwards [e1, e2] with s h1 h2
  rw [key _ _ s h1, key _ _ s h2,
    prod_map_eq hp fun x => RankinSelbergTheory.iC 0 (s + (z + (l : ℂ) / 2) + x),
    prod_map_eq hq fun x => RankinSelbergTheory.iC 0 (1 - s - (z - (l : ℂ) / 2) - x)]
  congr 1
  have n : I ≠ 0 := I_ne_zero
  have zs : ∀ (t : Finset ι) (f : ι → ℤ), ∏ x ∈ t, I ^ f x = I ^ ∑ x ∈ t, f x := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ n, ih]
  rw [zs, zs, Finset.sum_add_distrib, Finset.sum_add_distrib, sl]
end UnitaryWhittaker.ArchimedeanExponentAgreement
end
end
section
open Filter Complex
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open BaseChangeAndInduction
theorem realTateFactor_succ (e : ℕ) (v s : ℂ) (h : s + v ≠ 0) :
    gR (e + 1) (v + 1) s = gR e v s * (2 * Real.pi * I / (s + v)) := by
  have p : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h0
  · have h1 : (e + 1) % 2 = 1 := by omega
    simp only [gR, RankinSelbergTheory.iR, h0, h1, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, add_zero, one_mul]
    rw [show s + (v + 1) + 1 = s + v + 2 by ring, Gammaℝ_add_two h, show 1 - s - (v + 1) + 1 = 1 - s - v by ring]
    rw [div_inv_eq_mul, div_inv_eq_mul]
    simp only [mul_inv, div_eq_mul_inv, inv_inv]
    field_simp
  · have h1 : (e + 1) % 2 = 0 := by omega
    have h' : -(s + v) ≠ 0 := neg_ne_zero.2 h
    simp only [gR, RankinSelbergTheory.iR, h0, h1, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, add_zero, one_mul]
    rw [show 1 - s - v + 1 = -(s + v) + 2 by ring, Gammaℝ_add_two h', show s + (v + 1) = s + v + 1 by ring,
      show 1 - s - (v + 1) = -(s + v) by ring]
    rw [mul_div_assoc, div_inv_eq_mul, div_inv_eq_mul]
    field_simp
    rw [I_sq]
    ring
theorem complexTateFactor_succ (k : ℕ) (u s : ℂ) (h : s + (u + (k : ℂ) / 2) ≠ 0) :
    gC ((k + 1 : ℕ) : ℤ) (u + 1 / 2) s = I * (2 * Real.pi / (s + (u + (k : ℂ) / 2))) * gC (k : ℤ) u s := by
  have p : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [gC, RankinSelbergTheory.iC, Int.natAbs_natCast]
  rw [show s + (u + 1 / 2) + ((k + 1 : ℕ) : ℂ) / 2 = s + (u + (k : ℂ) / 2) + 1 by push_cast; ring,
    Gammaℂ_add_one h, show 1 - s - (u + 1 / 2) + ((k + 1 : ℕ) : ℂ) / 2 = 1 - s - u + (k : ℂ) / 2 by push_cast; ring,
    show s + u + (k : ℂ) / 2 = s + (u + (k : ℂ) / 2) by ring, pow_succ]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp
theorem pairC (k e : ℕ) (u s : ℂ) (h : ∀ t : ℤ, 2 * (s + u) ≠ t) :
    gR (k + 1 + e) (u + (k : ℂ) / 2) s * gR e (u - (k : ℂ) / 2) s = I * gC (k : ℤ) u s := by
  induction k generalizing u with
  | zero =>
    have := TotallyRealFunctoriality.InductionCentralCharacter.realGamma_mul_succ_eq_I_mul_complexGamma e u s
    simp only [Nat.cast_zero, zero_div, add_zero, sub_zero, zero_add]
    rw [mul_comm, add_comm 1 e]
    simpa using this
  | succ k ih =>
    obtain ⟨u, rfl⟩ : ∃ u' : ℂ, u = u' + 1 / 2 := ⟨u - 1 / 2, by ring⟩
    have h' : ∀ t : ℤ, 2 * (s + u) ≠ t := fun t e => h (t + 1) (by push_cast; rw [← e]; ring)
    have y : s + (u + (k : ℂ) / 2) ≠ 0 := fun e => h' (-k) (by
      push_cast
      linear_combination 2 * e)
    rw [show u + 1 / 2 + ((k + 1 : ℕ) : ℂ) / 2 = u + (k : ℂ) / 2 + 1 by push_cast; ring,
      show u + 1 / 2 - ((k + 1 : ℕ) : ℂ) / 2 = u - (k : ℂ) / 2 by push_cast; ring,
      show k + 1 + 1 + e = k + 1 + e + 1 by ring, realTateFactor_succ _ _ _ y, complexTateFactor_succ k u s y]
    have := ih u h'
    calc _ = (2 * Real.pi * I / (s + (u + (k : ℂ) / 2))) * (gR (k + 1 + e) (u + (k : ℂ) / 2) s * gR e (u - (k : ℂ) / 2) s) := by ring
      _ = _ := by rw [this]; ring
theorem complexTateFactor_natAbs (l : ℤ) (u s : ℂ) : gC l u s = gC (l.natAbs : ℤ) u s := by
  simp only [gC, RankinSelbergTheory.iC, Int.natAbs_natCast]
theorem realTateFactor_pair_eq_complexTateFactor (l : ℤ) (e : ℕ) (u s : ℂ) (h : ∀ t : ℤ, 2 * (s + u) ≠ t) :
    gR (l.natAbs + 1 + e) (u + (l.natAbs : ℂ) / 2) s * gR e (u - (l.natAbs : ℂ) / 2) s = I * gC l u s := by
  rw [complexTateFactor_natAbs]; exact pairC _ _ _ _ h
end UnitaryWhittaker.ArchimedeanExponentAgreement
end
end
section
open NumberField Matrix Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {m n : ℕ}
theorem sum_rho (m : ℕ) : ∑ a : Fin m, rhoB m a = 0 := by
  have e : ∑ a : Fin m, rhoB m a = ∑ a : Fin m, rhoB m (Fin.revPerm a) := (Equiv.sum_comp Fin.revPerm _).symm
  have n : ∀ a : Fin m, rhoB m (Fin.revPerm a) = -rhoB m a := fun a => by
    have h : ((Fin.rev a : ℕ) : ℂ) = (m : ℂ) - (a : ℕ) - 1 := by
      rw [Fin.val_rev]
      have := a.2
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    simp only [rhoB, Fin.revPerm_apply, h]
    ring
  rw [sum_congr rfl fun a _ => n a, sum_neg_distrib] at e
  exact self_eq_neg.1 e
theorem cB_scalar_eq_prod {𝕜 : Type} [RCLike 𝕜] (χ : Fin m → 𝕜 → ℂ) (x : 𝕜ˣ) :
    cB χ (GeneralLinearGroup.scalar (Fin m) x) = ∏ a, χ a x := by
  have d : ∀ a, (GeneralLinearGroup.scalar (Fin m) x).val a a = x := fun a => by
    simp [GeneralLinearGroup.scalar]
  have r : (‖(x : 𝕜)‖ : ℂ) ≠ 0 := by simp
  simp only [cB, d, prod_mul_distrib]
  have : ∏ a : Fin m, (‖(x : 𝕜)‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB m a) = 1 := by
    simp only [Complex.cpow_def_of_ne_zero r]
    rw [← Complex.exp_sum, ← mul_sum, ← mul_sum, sum_rho]
    simp
  rw [this, mul_one]
theorem prod_realCharacter (e : Fin m → ℕ) (u : Fin m → ℂ) {x : ℝ} (h : x ≠ 0) : ∏ a, chR (e a) (u a) x = chR (∑ a, e a) (∑ a, u a) x := by
  have : ∀ t : Finset (Fin m), ∏ a ∈ t, chR (e a) (u a) x = chR (∑ a ∈ t, e a) (∑ a ∈ t, u a) x := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [chR]
    | insert a t ha ih => rw [prod_insert ha, sum_insert ha, sum_insert ha, ih, chR_mul _ _ _ _ h]
  exact this _
theorem prod_complexCharacter₂ (k : Fin m → ℤ) (u : Fin m → ℂ) {x : ℂ} (h : x ≠ 0) : ∏ a, chC (k a) (u a) x = chC (∑ a, k a) (∑ a, u a) x := by
  have : ∀ t : Finset (Fin m), ∏ a ∈ t, chC (k a) (u a) x = chC (∑ a ∈ t, k a) (∑ a ∈ t, u a) x := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [chC]
    | insert a t ha ih => rw [prod_insert ha, sum_insert ha, sum_insert ha, ih, chC_mul _ _ _ _ h]
  exact this _
variable {K : Type} [Field K] [NumberField K]
theorem hecke_inf (ω : Hecke K) (a : (RP K → ℝˣ) × (CP K → ℂˣ)) :
    ω.χ (a, 1) = (∏ w, ω.re w (a.1 w)) * ∏ w, ω.co w (a.2 w) := by
  have e1 : ∏ w, ω.re w (a.1 w) = ω.χ ((a.1, 1), 1) := by
    simp only [Hecke.re, MonoidHom.comp_apply]
    rw [← map_prod, ← map_prod, ← map_prod, show ∏ x, (MonoidHom.mulSingle (fun _ => ℝˣ) x) (a.1 x) = a.1 from Finset.univ_prod_mulSingle a.1]
    rfl
  have e2 : ∏ w, ω.co w (a.2 w) = ω.χ ((1, a.2), 1) := by
    simp only [Hecke.co, MonoidHom.comp_apply]
    rw [← map_prod, ← map_prod, ← map_prod, show ∏ x, (MonoidHom.mulSingle (fun _ => ℂˣ) x) (a.2 x) = a.2 from Finset.univ_prod_mulSingle a.2]
    rfl
  rw [e1, e2, ← map_mul]
  congr 1
  simp
theorem cZ_eq_prod_chR_mul_prod_chC (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) (z : IdeleGroup₃ K) :
    cZ e l μ z = (∏ w, chR (∑ a, e w a) (∑ a, μ.1 w a) (z.1.1 w : ℝ)) * ∏ w, chC (∑ a, l w a) (∑ a, μ.2 w a) (z.1.2 w : ℂ) := by
  simp only [cZ, cBI]
  congr 1
  · refine prod_congr rfl fun w _ => ?_
    exact (cB_scalar_eq_prod _ _).trans (prod_realCharacter _ _ (z.1.1 w).ne_zero)
  · refine prod_congr rfl fun w _ => ?_
    exact (cB_scalar_eq_prod _ _).trans (prod_complexCharacter₂ _ _ (z.1.2 w).ne_zero)
theorem cen_of (ω : Hecke K) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m)
    (hr : ∀ w (x : ℝˣ), (ω.re w x : ℂ) = chR (∑ a, e w a) (∑ a, μ.1 w a) x)
    (hc : ∀ w (x : ℂˣ), (ω.co w x : ℂ) = chC (∑ a, l w a) (∑ a, μ.2 w a) x) (z : IdeleGroup₃ K) :
    (ω.χ (z.1, 1) : ℂ) = cZ e l μ z := by
  rw [cZ_eq_prod_chR_mul_prod_chC, hecke_inf, Units.val_mul, Units.coe_prod, Units.coe_prod]
  congr 1
  · exact prod_congr rfl fun w _ => hr w _
  · exact prod_congr rfl fun w _ => hc w _
theorem ind_u {π : Cusp K (Fin n)} {e e' u u' l l' z z'} (h : Ind π e u l z) (h' : Ind π e' u' l' z') (w : RP K) :
    univ.val.map (u w) = univ.val.map (u' w) := by
  obtain ⟨P, lP, g, m⟩ := h.1 w
  obtain ⟨P', lP', g', m'⟩ := h'.1 w
  obtain ⟨M, t, -, k⟩ := LocalHarmonicAnalysis.Lr.exists_irrGK_maps_iff_real_place π w
  rw [span_principalSeriesKFinite] at lP lP'
  exact map_u t lP lP' g g' ((k P g).1 m) ((k P' g').1 m')
theorem inducing_exponent_multisets_eq {π : Cusp K (Fin n)} {e e' u u' l l' z z'} (h : Ind π e u l z) (h' : Ind π e' u' l' z') (w : CP K) :
    univ.val.map (fun i => z w i + (l w i : ℂ) / 2) = univ.val.map (fun i => z' w i + (l' w i : ℂ) / 2) ∧
    univ.val.map (fun i => z w i - (l w i : ℂ) / 2) = univ.val.map (fun i => z' w i - (l' w i : ℂ) / 2) := by
  obtain ⟨P, lP, g, m⟩ := h.2 w
  obtain ⟨P', lP', g', m'⟩ := h'.2 w
  obtain ⟨M, t, -, k⟩ := LocalHarmonicAnalysis.Lr.coreC π w
  rw [span_principalSeriesKFinite] at lP lP'
  exact multiset_map_exponents_eq t lP lP' g g' ((k P g).1 m) ((k P' g').1 m')
end UnitaryWhittaker.ArchimedeanExponentAgreement
end
end
section
open NumberField Matrix Finset Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R BaseChangeAndInduction
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} (hm : n + 1 = 2 * m)
def hf (i : Fin (n + 1)) : Fin m := ⟨i.val / 2, by omega⟩
def ev (h : Fin m) : Fin (n + 1) := ⟨2 * h.val, by omega⟩
def od (h : Fin m) : Fin (n + 1) := ⟨2 * h.val + 1, by omega⟩
@[to_additive]
theorem prod_pairs {M : Type} [CommMonoid M] (F : Fin (n + 1) → M) : ∏ i, F i = ∏ h, F (ev hm h) * F (od hm h) := by
  let E : Fin m × Fin 2 ≃ Fin (n + 1) := finProdFinEquiv.trans (finCongr (by omega))
  rw [← E.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun h _ => ?_
  rw [Fin.prod_univ_two]
  congr 2 <;> exact Fin.ext (by simp [E, finProdFinEquiv, ev, od] <;> omega)
def kv (a : Fin m → ℕ) (i : Fin (n + 1)) : ℕ := if i.val % 2 = 0 then a (hf hm i) else 0
theorem hf_ev (h : Fin m) : hf hm (ev hm h) = h := Fin.ext (by simp [hf, ev])
theorem halfIndex_oddIndex (h : Fin m) : hf hm (od hm h) = h := Fin.ext (by simp [hf, od]; omega)
theorem kv_even_index (a : Fin m → ℕ) (h : Fin m) : kv hm a (ev hm h) = a h := by
  rw [kv, if_pos (by simp [ev]), hf_ev]
theorem kv_odd_index_eq_zero (a : Fin m → ℕ) (h : Fin m) : kv hm a (od hm h) = 0 := by simp [kv, od]
theorem even_index_of_kv_pos {a : Fin m → ℕ} {i : Fin (n + 1)} (h : 0 < kv hm a i) : i.val % 2 = 0 := by
  by_contra c; simp [kv, c] at h
theorem st_cases (a : Fin m → ℕ) (i : Fin (n + 1)) : st (kv hm a) i = i ∨
    ∃ j : Fin (n + 1), j.val + 1 = i.val ∧ 0 < kv hm a j ∧ st (kv hm a) i = j := by
  unfold st
  split_ifs with h
  · exact .inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact .inl rfl
theorem hf_st (a : Fin m → ℕ) (i : Fin (n + 1)) : hf hm (st (kv hm a) i) = hf hm i := by
  rcases st_cases hm a i with e | ⟨j, h1, h2, e⟩
  · rw [e]
  · have := even_index_of_kv_pos hm h2
    rw [e]
    exact Fin.ext (by simp only [hf]; omega)
theorem st_ev (a : Fin m → ℕ) (h : Fin m) : st (kv hm a) (ev hm h) = ev hm h := by
  rcases st_cases hm a (ev hm h) with e | ⟨j, h1, h2, e⟩
  · exact e
  · have := even_index_of_kv_pos hm h2
    simp only [ev] at h1
    omega
theorem off_ev (a : Fin m → ℕ) (h : Fin m) : off (kv hm a) (ev hm h) = (a h : ℂ) / 2 := by
  rw [off, if_pos (st_ev hm a h), kv_even_index]
theorem offset_oddIndex (a : Fin m → ℕ) (h : Fin m) : off (kv hm a) (od hm h) = -(a h : ℂ) / 2 := by
  rcases st_cases hm a (od hm h) with e | ⟨j, h1, h2, e⟩
  · rw [off, if_pos e, kv_odd_index_eq_zero]
    by_cases c : a h = 0
    · simp [c]
    · exfalso
      have : st (kv hm a) (od hm h) = ev hm h := by
        unfold st
        have ex : ∃ j : Fin (n + 1), j.val + 1 = (od hm h).val ∧ 0 < kv hm a j :=
          ⟨ev hm h, by simp [ev, od], by rw [kv_even_index]; omega⟩
        rw [dif_pos ex]
        exact Fin.ext (by have := ex.choose_spec.1; simp only [ev, od] at *; omega)
      rw [e] at this
      have := congrArg Fin.val this
      simp [ev, od] at this
  · have jv : j = ev hm h := Fin.ext (by simp only [ev, od] at *; omega)
    subst jv
    have ne : ev hm h ≠ od hm h := fun q => by
      have := congrArg Fin.val q
      simp [ev, od] at this
    rw [off, if_neg (by rw [e]; exact ne), e, kv_even_index]
def eB (l : RP K → Fin m → ℤ) (w : RP K) (i : Fin (n + 1)) : ℕ := if i.val % 2 = 0 then (l w (hf hm i)).natAbs + 1 else 0
def kB (l : RP K → Fin m → ℤ) (w : RP K) : Fin (n + 1) → ℕ := kv hm fun h => (l w h).natAbs
def realPlaceHalfIndexParameter (z : RP K → Fin m → ℂ) : Par K (n + 1) := (fun w i => z w (hf hm i), 0)
theorem eB_even_index_eq_natAbs_add_one (l : RP K → Fin m → ℤ) (w) (h : Fin m) : eB hm l w (ev hm h) = (l w h).natAbs + 1 := by
  rw [eB, if_pos (by simp [ev]), hf_ev]
theorem eB_odd_index_eq_zero (l : RP K → Fin m → ℤ) (w) (h : Fin m) : eB hm l w (od hm h) = 0 := by
  simp [eB, od]
theorem blockCenter_eq_apply_halfIndex (l : RP K → Fin m → ℤ) (z : RP K → Fin m → ℂ) (w) (i : Fin (n + 1)) :
    (cn (kB hm l) (realPlaceHalfIndexParameter hm z)).1 w i = z w (hf hm i) := by
  show z w (hf hm (st (kB hm l w) i)) = _
  rw [kB, hf_st]
theorem blockParameter_evenIndex (l : RP K → Fin m → ℤ) (z : RP K → Fin m → ℂ) (w) (h : Fin m) :
    (bp (kB hm l) (realPlaceHalfIndexParameter hm z)).1 w (ev hm h) = z w h + ((l w h).natAbs : ℂ) / 2 := by
  show z w (hf hm (st (kB hm l w) (ev hm h))) + off (kB hm l w) (ev hm h) = _
  rw [kB, hf_st, hf_ev, off_ev]
theorem bp_odd_index_eq_sub_half_natAbs (l : RP K → Fin m → ℤ) (z : RP K → Fin m → ℂ) (w) (h : Fin m) :
    (bp (kB hm l) (realPlaceHalfIndexParameter hm z)).1 w (od hm h) = z w h - ((l w h).natAbs : ℂ) / 2 := by
  show z w (hf hm (st (kB hm l w) (od hm h))) + off (kB hm l w) (od hm h) = _
  rw [kB, hf_st, halfIndex_oddIndex, offset_oddIndex]
  ring
theorem blockData_blockWeight (l : RP K → Fin m → ℤ) : IsDiscreteSeriesBlockData (kB hm l) := fun w i hi => by
  have e := even_index_of_kv_pos hm hi
  have := i.2
  refine ⟨⟨i.val + 1, by omega⟩, rfl, ?_⟩
  simp [kB, kv]
  omega
theorem parity_blockWeight (l : RP K → Fin m → ℤ) (w) (i j : Fin (n + 1)) (hi : 0 < kB hm l w i) (hj : j.val = i.val + 1) :
    (eB hm l w i + eB hm l w j + kB hm l w i + 1) % 2 = 0 := by
  have e := even_index_of_kv_pos hm hi
  have o : ¬ j.val % 2 = 0 := by omega
  simp only [eB, kB, kv, if_pos e, if_neg o]
  omega
theorem sum_blockSign (l : RP K → Fin m → ℤ) (w) : ∑ i, eB hm l w i = ∑ h, ((l w h).natAbs + 1) := by
  rw [sum_pairs hm]
  exact sum_congr rfl fun h _ => by rw [eB_even_index_eq_natAbs_add_one, eB_odd_index_eq_zero, add_zero]
theorem sum_blockParameter (l : RP K → Fin m → ℤ) (z : RP K → Fin m → ℂ) (w) :
    ∑ i, (bp (kB hm l) (realPlaceHalfIndexParameter hm z)).1 w i = 2 * ∑ h, z w h := by
  rw [sum_pairs hm, mul_sum]
  exact sum_congr rfl fun h _ => by rw [blockParameter_evenIndex, bp_odd_index_eq_sub_half_natAbs]; ring
theorem gammaFactor_real_blocks_eq_prod_complexTateFactor [IsEmpty (CP K)] (l : RP K → Fin m → ℤ) (z : RP K → Fin m → ℂ) (l₀ : CP K → Fin (n + 1) → ℤ)
    {r : ℕ} (e₂ : RP K → Fin r → ℕ) (u₂ : RP K → Fin r → ℂ) (l₂ : CP K → Fin r → ℤ) (z₂ : CP K → Fin r → ℂ) :
    MeromorphicEq (TateGammaProduct (eB hm l) l₀ (bp (kB hm l) (realPlaceHalfIndexParameter hm z)) e₂ l₂ (u₂, z₂)) fun s =>
      (∏ _w : RP K, ∏ _h : Fin m, ∏ _j : Fin r, Complex.I) * ∏ w, ∏ h, ∏ j, gC (l w h) (z w h + u₂ w j) s := by
  have ev' : ∀ᶠ s in codiscrete ℂ, ∀ w h j, ∀ t : ℤ, 2 * (s + (z w h + u₂ w j)) ≠ t :=
    eventually_all.2 fun w => eventually_all.2 fun h => eventually_all.2 fun j => ev_half _
  filter_upwards [ev'] with s hs
  simp only [TateGammaProduct, Finset.univ_eq_empty, prod_empty, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  rw [prod_pairs hm]
  refine prod_congr rfl fun h _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [eB_even_index_eq_natAbs_add_one, eB_odd_index_eq_zero, blockParameter_evenIndex, bp_odd_index_eq_sub_half_natAbs, zero_add, ← realTateFactor_pair_eq_complexTateFactor (l w h) (e₂ w j) (z w h + u₂ w j) s (hs w h j)]
  congr 2 <;> ring
end UnitaryWhittaker.ArchimedeanExponentAgreement
end
end
section
open NumberField Matrix Finset Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R BaseChangeAndInduction
theorem archR (B : UnitaryWhittaker.A.ArchB2) : UnitaryWhittaker.A.ArchR2 := by
  intro k _ _ m n l z α ω hn hm uω hz hα hω
  have hE : IsEmpty (CP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  obtain ⟨𝒲, hW, H⟩ := B k n (eB hm l) 0 (kB hm l) (realPlaceHalfIndexParameter hm z) α ω hn uω (blockData_blockWeight hm l) (parity_blockWeight hm l)
    (fun i => ⟨fun w => by rw [blockCenter_eq_apply_halfIndex]; exact hz w _, fun w => isEmptyElim w⟩) hα
    (cen_of ω _ _ _ (fun w x => by rw [hω w x, sum_blockSign, sum_blockParameter]) fun w => isEmptyElim w)
  refine ⟨𝒲, ∏ _w : RP k, ∏ _h : Fin m, ∏ _j : Fin n, Complex.I, prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ =>
    prod_ne_zero_iff.2 fun _ _ => Complex.I_ne_zero, hW, fun ρ e' u' l' z' uρ tρ hI => ?_⟩
  obtain ⟨e₂, u₂, l₂, z₂, g, hI₂, hg, hF, hC⟩ := H ρ uρ tρ
  refine ⟨g, hF, hC, hg.trans ((gammaFactor_real_blocks_eq_prod_complexTateFactor hm l z 0 e₂ u₂ l₂ z₂).trans (MeromorphicEq.of_eq fun s => ?_))⟩
  congr 1
  refine prod_congr rfl fun w _ => prod_congr rfl fun h _ => ?_
  exact prod_map_eq (ind_u hI₂ hI w) fun x => gC (l w h) (z w h + x) s
theorem archC (B : UnitaryWhittaker.A.ArchB2) : UnitaryWhittaker.A.ArchC2 := by
  intro k _ _ n l z α ω hn uω hz hα hω
  have hE : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨𝒲, hW, H⟩ := B k n 0 l 0 (0, z) α ω hn uω (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun i => ⟨fun w => isEmptyElim w, fun w => hz w i⟩) hα
    (cen_of ω _ _ _ (fun w => isEmptyElim w) fun w x => hω w x)
  refine ⟨𝒲, 1, one_ne_zero, hW, fun ρ e' u' l' z' uρ tρ hI => ?_⟩
  obtain ⟨e₂, u₂, l₂, z₂, g, hI₂, hg, hF, hC⟩ := H ρ uρ tρ
  refine ⟨g, hF, hC, hg.trans ?_⟩
  have e : MeromorphicEq (TateGammaProduct 0 l (bp 0 (0, z)) e₂ l₂ (u₂, z₂)) fun s => ∏ w, ∏ i, ∏ j, gC (l w i + l₂ w j) (z w i + z₂ w j) s :=
    MeromorphicEq.of_eq fun s => by simp [TateGammaProduct, bp]
  refine e.trans ?_
  have P := MeromorphicEq.prod univ fun w (_ : w ∈ univ) => MeromorphicEq.prod univ fun i (_ : i ∈ univ) =>
    prod_complexTateFactor_of_exponents_eq (l w i) (z w i) (inducing_exponent_multisets_eq hI₂ hI w).1 (inducing_exponent_multisets_eq hI₂ hI w).2
  refine P.trans (MeromorphicEq.of_eq fun s => ?_)
  simp
end UnitaryWhittaker.ArchimedeanExponentAgreement
namespace UnitaryWhittaker
theorem archimedean_real_and_complex : UnitaryWhittaker.A.ArchB2 → RankinSelbergTheory.GodementJacquetGammaFactor → UnitaryWhittaker.A.ArchR2 ∧ UnitaryWhittaker.A.ArchC2 := fun B _ => ⟨ArchimedeanExponentAgreement.archR B, ArchimedeanExponentAgreement.archC B⟩
end UnitaryWhittaker
end
end
