import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem expTwoPiI_add₂ (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem expTwoPiI_intCast₂ (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

theorem expTwoPiI_congr {x y : ℝ} (k : ℤ) (h : x = y + k) : ee x = ee y := by
  rw [h, expTwoPiI_add₂, expTwoPiI_intCast₂, mul_one]

theorem norm_expTwoPiI₂ (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have : (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem neg_one_zpow_eq_expTwoPiI_half (k : ℤ) : (-1 : ℂ) ^ k = ee (k / 2) := by
  unfold ee
  have : (2 * Real.pi * I * ((k / 2 : ℝ) : ℂ)) = k * (Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem neg_one_zpow_mul_self₃ (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, _root_.zpow_mul]; norm_num

theorem neg_one_zpow_eq_of_even_sub {k k' : ℤ} (h : Even (k - k')) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k' := by
  obtain ⟨t, ht⟩ := h
  have : k = k' + 2 * t := by omega
  rw [this, zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num

theorem norm_neg_one_zpow_complex (k : ℤ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_zpow]; simp

theorem finSumFinEquiv_symm_addNat (i : Fin g) :
    finSumFinEquiv.symm (Fin.addNat i g) = (Sum.inr i : Fin g ⊕ Fin g) := by
  rw [← Fin.natAdd_eq_addNat]; exact finSumFinEquiv_symm_apply_natAdd i

theorem dotProduct_standardSymplectic_mulVec {R : Type} [CommRing R] (x y : Fin (g + g) → R) :
    x ⬝ᵥ (StandardAlternatingMatrix₂ R g *ᵥ y) = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := by
  simp [StandardAlternatingMatrix₂, dotProduct, mulVec, Fin.sum_univ_add, fs, sn, Matrix.one_apply, Finset.mul_sum,
    Finset.sum_sub_distrib, sub_eq_add_neg, finSumFinEquiv_symm_addNat]

theorem symplecticForm_eq_dotProduct_sub (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := dotProduct_standardSymplectic_mulVec x y

theorem symplecticForm_antisymm₃ (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = - RealAlternatingForm y x := by
  rw [symplecticForm_eq_dotProduct_sub, symplecticForm_eq_dotProduct_sub, dotProduct_comm (fs y), dotProduct_comm (sn y)]; ring

theorem symplecticForm_add_left₂ (x y z : Fin (g + g) → ℝ) : RealAlternatingForm (x + y) z = RealAlternatingForm x z + RealAlternatingForm y z := by
  simp [RealAlternatingForm, add_dotProduct]

theorem symplecticForm_neg_right (x y : Fin (g + g) → ℝ) : RealAlternatingForm x (-y) = - RealAlternatingForm x y := by
  simp [RealAlternatingForm, mulVec_neg, dotProduct_neg]

theorem symplecticForm_self₄ (x : Fin (g + g) → ℝ) : RealAlternatingForm x x = 0 := by
  have := symplecticForm_antisymm₃ x x; linarith

theorem symplecticForm_zero_right (x : Fin (g + g) → ℝ) : RealAlternatingForm x 0 = 0 := by simp [RealAlternatingForm]

theorem symplecticForm_intCast (a b : Fin (g + g) → ℤ) :
    RealAlternatingForm (zr a) (zr b) = ((fs a ⬝ᵥ sn b - sn a ⬝ᵥ fs b : ℤ) : ℝ) := by
  rw [symplecticForm_eq_dotProduct_sub]; simp [dotProduct, fs, sn, zr]

theorem symplecticForm_rationalPoint_smul {m : ℕ} (hm : m ≠ 0) (s k : Fin (g + g) → ℤ) :
    RealAlternatingForm (rr m s) (zr (m • k)) = ((fs s ⬝ᵥ sn k - sn s ⬝ᵥ fs k : ℤ) : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [symplecticForm_eq_dotProduct_sub]; simp only [dotProduct, fs, sn, zr, rr, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> field_simp

theorem expTwoPiI_zero : ee 0 = 1 := by simpa using expTwoPiI_intCast₂ 0

theorem translate_zero₂ (F : (Fin (g + g) → ℝ) → ℂ) : tr 0 F = F := by
  funext x; simp [tr, RealAlternatingForm, expTwoPiI_zero]

theorem translate_smul₂ (b : Fin (g + g) → ℝ) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr b (c • F) = c • tr b F := by
  funext x; simp only [tr, Pi.smul_apply, smul_eq_mul]; ring

theorem translate_sum {ι : Type} (s : Finset ι) (b : Fin (g + g) → ℝ)
    (F : ι → (Fin (g + g) → ℝ) → ℂ) : tr b (∑ i ∈ s, F i) = ∑ i ∈ s, tr b (F i) := by
  funext x; simp [tr, Finset.sum_apply, Finset.mul_sum]

theorem translate_zero_function (b : Fin (g + g) → ℝ) : tr b (0 : (Fin (g + g) → ℝ) → ℂ) = 0 := by
  funext x; simp [tr]

theorem norm_translate_apply (b : Fin (g + g) → ℝ) (F : (Fin (g + g) → ℝ) → ℂ) (x : Fin (g + g) → ℝ) :
    ‖tr b F x‖ = ‖F (x + b)‖ := by
  simp [tr, norm_expTwoPiI₂]

theorem translate_comm_of_symplecticForm_int {a b : Fin (g + g) → ℝ} (k : ℤ) (h : RealAlternatingForm a b = k)
    (F : (Fin (g + g) → ℝ) → ℂ) : tr a (tr b F) = tr b (tr a F) := by
  rw [tr_tr, tr_tr, add_comm b a]
  congr 1
  apply expTwoPiI_congr (-k)
  rw [symplecticForm_antisymm₃ b a, h]; push_cast; ring

theorem expTwoPiI_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee; push_cast; rw [Finset.mul_sum, Complex.exp_sum]

theorem expTwoPiI_natCast_mul (a : ℕ) (x : ℝ) : ee (a * x) = ee x ^ a := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem isSection_zero (Ω : Mat ℂ g) : IsSec Ω 0 :=
  ⟨0, differentiable_const 0, fun x => by simp⟩

theorem isSection_add₂ {Ω : Mat ℂ g} {F G : (Fin (g + g) → ℝ) → ℂ} (hF : IsSec Ω F)
    (hG : IsSec Ω G) : IsSec Ω (F + G) := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨h, hh, hG⟩ := hG
  exact ⟨f + h, hf.add hh, fun x => by simp [hF, hG, mul_add]⟩

theorem isSection_smul₂ {Ω : Mat ℂ g} {F : (Fin (g + g) → ℝ) → ℂ} (c : ℂ) (hF : IsSec Ω F) :
    IsSec Ω (c • F) := by
  obtain ⟨f, hf, hF⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun x => by simp [hF]; ring⟩

theorem isSection_sum {Ω : Mat ℂ g} {ι : Type} (s : Finset ι) (F : ι → (Fin (g + g) → ℝ) → ℂ)
    (h : ∀ i ∈ s, IsSec Ω (F i)) : IsSec Ω (∑ i ∈ s, F i) :=
  Finset.sum_induction F (IsSec Ω) (fun _ _ => isSection_add₂) (isSection_zero Ω) h

end MumfordTateTateForms
