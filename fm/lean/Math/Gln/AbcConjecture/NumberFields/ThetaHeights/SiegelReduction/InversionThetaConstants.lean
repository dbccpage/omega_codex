module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.InversionSeries
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Shift
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def inversionPerm (M : ℕ) [NeZero M] : Equiv.Perm (Characteristic (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma natCast_val_neg_modEq {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma fin_eq_of_modEq {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma fin_two_neg (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma mod_half_of_modEq_neg {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h4' : 4 * m / 4 = m := by omega
  rw [h2, h4'] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma mod_two_of_modEq_neg {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem inQuarterClass_inversionPerm {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : Characteristic (g + 1) M}
    {s : Characteristic (g + 1) 2} (h : InQuarterClass c s) : InQuarterClass (inversionPerm M c) (inversionPerm 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [inversionPerm, Equiv.coe_fn_mk, Function.update_self, fin_two_neg]
      exact mod_half_of_modEq_neg (NeZero.pos M) h4 (s.2 0).isLt (natCast_val_neg_modEq _) (h 0).2
    · simpa [inversionPerm] using (h 0).1
  · simpa [inversionPerm, Function.update_of_ne hj] using h j

theorem sameParity_inversionPerm {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : Characteristic (g + 1) M}
    (h : SameParity c c') : SameParity (inversionPerm M c) (inversionPerm M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [inversionPerm, Equiv.coe_fn_mk, Function.update_self]
      rw [mod_two_of_modEq_neg h2 (natCast_val_neg_modEq _), mod_two_of_modEq_neg h2 (natCast_val_neg_modEq _)]
      exact (h 0).2
    · simpa [inversionPerm] using (h 0).1
  · simpa [inversionPerm, Function.update_of_ne hj] using h j

private lemma levelRoot_pow_eq (M a b k : ℕ) [NeZero M] :
    levelRoot M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [levelRoot, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma inversionVector_smul (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    inversionVector τ (t • v) = t • inversionVector τ v := by
  funext i
  simp only [inversionVector, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def inversionNumA {M : ℕ} (c : Characteristic (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def inversionNumB {M : ℕ} (c : Characteristic (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma thetaMoment_characteristic_partialInversion {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) (c : Characteristic (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    thetaMoment 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      inversionFactor τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        thetaMoment 0 (partialInversion τ) (fun j => (inversionNumA c j : ℝ) / M)
          (fun j => inversionVector τ ζ j + (inversionNumB c j : ℂ) / M) := by
  have h := thetaMoment_zero_partialInversion hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (inversionNumA c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [inversionNumA, neg_div]
    · simp [inversionNumA, Function.update_of_ne hj]
  have e3 : (fun j => inversionVector τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => inversionVector τ ζ j + (inversionNumB c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [inversionNumB]
    · simp [inversionNumB, Function.update_of_ne hj]
  rw [e1, h, e2, e3]

private lemma eq_inversionPerm_of_modEq {M : ℕ} [NeZero M] (c : Characteristic (g + 1) M)
    (c' : Characteristic (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ inversionNumA c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ inversionNumB c j [ZMOD M]) :
    c' = inversionPerm M c := by
  refine Prod.ext (funext fun j => fin_eq_of_modEq ?_) (funext fun j => fin_eq_of_modEq ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [inversionNumA, inversionPerm] using (natCast_val_neg_modEq (c.2 0)).symm
    · simp [inversionNumA, inversionPerm, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [inversionNumB, inversionPerm]
    · simp [inversionNumB, inversionPerm, Function.update_of_ne hj]

private lemma siegel_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    Siegel (partialInversion τ) := by
  have hτ0 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← mobius_inversionMatrix hτ0]
  exact siegel_mobius inversionMatrix_mem hτ

private lemma hasDerivAt_gaussian_line (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem exists_levelMoment_partialInversion {M : ℕ} [NeZero M] :
    ∃ e : Characteristic (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel τ → ∀ c,
      levelMoment 0 M τ 0 c =
        levelRoot M ^ e c * inversionFactor τ * levelMoment 0 M (partialInversion τ) 0 (inversionPerm M c) ∧
      ∀ j, levelMoment {j} M τ 0 c = levelRoot M ^ e c * inversionFactor τ *
        ∑ k, inversionVector τ (Pi.single j 1) k * levelMoment {k} M (partialInversion τ) 0 (inversionPerm M c) := by
  have hx := fun c : Characteristic (g + 1) M =>
    exists_thetaMoment_eq_levelMoment (NeZero.pos M) (inversionNumA c) (inversionNumB c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = inversionPerm M c := fun c => eq_inversionPerm_of_modEq c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := thetaMoment_characteristic_partialInversion hτ c 0
    have hv : inversionVector τ 0 = 0 := by
      funext i
      simp [inversionVector]
    rw [hv, heq c 0 (partialInversion τ) 0, hc'] at h
    rw [levelMoment, h, levelRoot_pow_eq, levelMoment]
    simp
    ring
  · have hτ' := siegel_partialInversion hτ
    have hf := hasDerivAt_thetaMoment_line 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := hasDerivAt_thetaMoment_line 0 hτ' (fun i => (inversionNumA c i : ℝ) / M)
      (fun i => (inversionNumB c i : ℂ) / M) (inversionVector τ (Pi.single j 1)) 0
    have hh := ((hasDerivAt_gaussian_line τ (Pi.single j 1)).mul hH).const_mul (inversionFactor τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have hfun : (fun t : ℂ => thetaMoment 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => inversionFactor τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            thetaMoment 0 (partialInversion τ) (fun i => (inversionNumA c i : ℝ) / M)
              ((fun i => (inversionNumB c i : ℂ) / M) + t • inversionVector τ (Pi.single j 1))) := by
      funext t
      have h := thetaMoment_characteristic_partialInversion hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (inversionNumB c i : ℂ) / M) + t • inversionVector τ (Pi.single j 1) =
          fun i => inversionVector τ (t • Pi.single j 1) i + (inversionNumB c i : ℂ) / M := by
        funext i
        rw [inversionVector_smul]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [hfun] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, thetaMoment {x} (partialInversion τ) (fun i => (inversionNumA c i : ℝ) / M)
        (fun i => (inversionNumB c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * levelMoment {x} M (partialInversion τ) 0 (inversionPerm M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : levelMoment {j} M τ 0 c = thetaMoment {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [levelMoment]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [levelRoot_pow_eq]
    push_cast
    ring

end AbcNumberFields.ThetaHeights
