import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.SectionSums

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

noncomputable def integerVectorSign (l : Fin (g + g) → ℤ) : ℂ := (-1 : ℂ) ^ (fs l ⬝ᵥ sn l)

noncomputable def signedTranslation (l : Fin (g + g) → ℤ) (F : (Fin (g + g) → ℝ) → ℂ) :
    (Fin (g + g) → ℝ) → ℂ := integerVectorSign l • tr (zr l) F

def finVectorToInt {n m : ℕ} (l : Fin n → Fin m) : Fin n → ℤ := fun i => ((l i : ℕ) : ℤ)

theorem firstHalf_add (a b : Fin (g + g) → ℤ) : fs (a + b) = fs a + fs b := rfl
theorem secondHalf_add (a b : Fin (g + g) → ℤ) : sn (a + b) = sn a + sn b := rfl
theorem firstHalf_nsmul (m : ℕ) (a : Fin (g + g) → ℤ) : fs (m • a) = m • fs a := rfl
theorem secondHalf_nsmul (m : ℕ) (a : Fin (g + g) → ℤ) : sn (m • a) = m • sn a := rfl

theorem integerVectorSign_add (a b : Fin (g + g) → ℤ) :
    integerVectorSign (a + b) = integerVectorSign a * integerVectorSign b * (-1 : ℂ) ^ (fs a ⬝ᵥ sn b + fs b ⬝ᵥ sn a) := by
  unfold integerVectorSign
  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), firstHalf_add, secondHalf_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add]; ring

theorem integerVectorSign_mul_self (l : Fin (g + g) → ℤ) : integerVectorSign l * integerVectorSign l = 1 := neg_one_zpow_mul_self₃ _

theorem norm_integerVectorSign (l : Fin (g + g) → ℤ) : ‖integerVectorSign l‖ = 1 := norm_neg_one_zpow_complex _

theorem integerVectorSign_zero : integerVectorSign (0 : Fin (g + g) → ℤ) = 1 := by
  simp [integerVectorSign, fs, sn, dotProduct]

theorem integerVectorSign_even_smul {m : ℕ} (hm : Even m) (k : Fin (g + g) → ℤ) : integerVectorSign (m • k) = 1 := by
  unfold integerVectorSign
  have hm' : Even (m : ℤ) := (Int.even_coe_nat m).mpr hm
  rw [neg_one_zpow_eq_of_even_sub (k' := 0), zpow_zero]
  rw [firstHalf_nsmul, secondHalf_nsmul, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    sub_zero]
  exact hm'.mul_right _

theorem integerVectorSign_add_even_smul {m : ℕ} (hm : Even m) (v k : Fin (g + g) → ℤ) :
    integerVectorSign (v + m • k) = integerVectorSign v := by
  have hm' : Even (m : ℤ) := (Int.even_coe_nat m).mpr hm
  rw [integerVectorSign_add, integerVectorSign_even_smul hm, mul_one, neg_one_zpow_eq_of_even_sub (k' := 0), zpow_zero, mul_one]
  rw [firstHalf_nsmul, secondHalf_nsmul, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    sub_zero]
  exact (hm'.mul_right _).add (hm'.mul_right _)

theorem intCastVector_add (a b : Fin (g + g) → ℤ) : zr (a + b) = zr a + zr b := by
  funext i; simp [zr]

theorem intCastVector_zero : zr (0 : Fin (g + g) → ℤ) = 0 := by
  funext i; simp [zr]

theorem signedTranslation_signedTranslation (a b : Fin (g + g) → ℤ) (F : (Fin (g + g) → ℝ) → ℂ) :
    signedTranslation a (signedTranslation b F) = signedTranslation (a + b) F := by
  unfold signedTranslation
  rw [translate_smul₂, tr_tr, smul_smul, smul_smul, ← intCastVector_add]
  congr 1
  rw [integerVectorSign_add, symplecticForm_intCast, ← neg_one_zpow_eq_expTwoPiI_half]
  unfold integerVectorSign
  rw [neg_one_zpow_eq_of_even_sub (k := fs b ⬝ᵥ sn a - sn b ⬝ᵥ fs a)
    (k' := fs a ⬝ᵥ sn b + fs b ⬝ᵥ sn a) ⟨- (fs a ⬝ᵥ sn b), by rw [dotProduct_comm (sn b)]; ring⟩]

theorem signedTranslation_zero (F : (Fin (g + g) → ℝ) → ℂ) : signedTranslation 0 F = F := by
  unfold signedTranslation; rw [integerVectorSign_zero, intCastVector_zero, translate_zero₂, one_smul]

theorem translate_eq_sign_smul_signedTranslation (l : Fin (g + g) → ℤ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr (zr l) F = integerVectorSign l • signedTranslation l F := by
  unfold signedTranslation; rw [smul_smul, integerVectorSign_mul_self, one_smul]

theorem signedTranslation_sum {ι : Type} (s : Finset ι) (l : Fin (g + g) → ℤ)
    (F : ι → (Fin (g + g) → ℝ) → ℂ) : signedTranslation l (∑ i ∈ s, F i) = ∑ i ∈ s, signedTranslation l (F i) := by
  unfold signedTranslation; rw [translate_sum, Finset.smul_sum]

theorem signedTranslation_smul (l : Fin (g + g) → ℤ) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) :
    signedTranslation l (c • F) = c • signedTranslation l F := by
  unfold signedTranslation; rw [translate_smul₂, smul_comm]

theorem signedTranslation_zero_function (l : Fin (g + g) → ℤ) :
    signedTranslation l (0 : (Fin (g + g) → ℝ) → ℂ) = 0 := by
  unfold signedTranslation; rw [translate_zero_function, smul_zero]

theorem signedTranslation_add_even_smul {m : ℕ} (hm : Even m) {H : (Fin (g + g) → ℝ) → ℂ}
    (hper : ∀ k, tr (zr (m • k)) H = H) (l k : Fin (g + g) → ℤ) :
    signedTranslation (l + m • k) H = signedTranslation l H := by
  rw [← signedTranslation_signedTranslation]
  congr 1
  unfold signedTranslation; rw [hper, integerVectorSign_even_smul hm, one_smul]

theorem translate_rationalPoint_periodic {m : ℕ} (hm : m ≠ 0) {F : (Fin (g + g) → ℝ) → ℂ}
    (hp : ∀ l, tr (zr (m • l)) F = F) (s k : Fin (g + g) → ℤ) :
    tr (zr (m • k)) (tr (rr m s) F) = tr (rr m s) F := by
  rw [translate_comm_of_symplecticForm_int (-(fs s ⬝ᵥ sn k - sn s ⬝ᵥ fs k)) ?_ F, hp]
  rw [symplecticForm_antisymm₃, symplecticForm_rationalPoint_smul hm]; push_cast; ring

theorem sum_shift_of_periodic₂ {X : Type} [AddCommMonoid X] {n m : ℕ} (hm : m ≠ 0)
    (f : (Fin n → ℤ) → X) (hf : ∀ l k, f (l + m • k) = f l) (j : Fin n → ℤ) :
    ∑ l : Fin n → Fin m, f (j + finVectorToInt l) = ∑ l : Fin n → Fin m, f (finVectorToInt l) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let red : (Fin n → ℤ) → (Fin n → Fin m) := fun v i =>
    ⟨((v i) % m).toNat, by
      have h1 := Int.emod_nonneg (v i) (ne_of_gt hm0)
      have h2 := Int.emod_lt_of_pos (v i) hm0
      omega⟩
  have hL : ∀ v, finVectorToInt (red v) = fun i => v i % m := by
    intro v; funext i
    simp only [finVectorToInt, red]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm0))
  have hv : ∀ v, v = finVectorToInt (red v) + m • (fun i => v i / m) := by
    intro v; rw [hL]; funext i
    show v i = v i % m + m • (v i / m)
    rw [nsmul_eq_mul, Int.emod_def]; ring
  have hinj : Function.Injective (fun l : Fin n → Fin m => red (j + finVectorToInt l)) := by
    intro l1 l2 h
    funext i
    have h' := congrArg (fun l => finVectorToInt l i) h
    simp only [hL] at h'
    have e1 : (l1 i : ℤ) < m := by exact_mod_cast (l1 i).isLt
    have e2 : (l2 i : ℤ) < m := by exact_mod_cast (l2 i).isLt
    have hmod : ((l1 i : ℕ) : ℤ) % m = ((l2 i : ℕ) : ℤ) % m := by
      simp only [Pi.add_apply, finVectorToInt] at h'
      exact Int.ModEq.add_left_cancel' (j i) h'
    rw [Int.emod_eq_of_lt (by positivity) e1, Int.emod_eq_of_lt (by positivity) e2] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ ?_
  intro l
  conv_lhs => rw [hv (j + finVectorToInt l)]
  exact hf _ _

end MumfordTateTateForms
