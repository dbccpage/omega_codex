import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.EntireFamilies

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison GeneralLinearForms.Proofs₂.UniformVerticalStripBound

theorem differentiable_multiset_map_prod₂ {ι : Type} (M : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ i, Differentiable ℂ (g i)) : Differentiable ℂ fun w => (M.map fun i => g i w).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (h a).mul ih

theorem exists_exp_bound_multiset_prod {ι : Type} (M : Multiset ι) (g : ι → ℂ → ℂ) (a b : ℝ) (h : ∀ i, ∃ C c : ℝ, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖g i w‖ ≤ C * Real.exp (c * |w.im|)) :
    ∃ C c : ℝ, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖(M.map fun i => g i w).prod‖ ≤ C * Real.exp (c * |w.im|) := by
  induction M using Multiset.induction with
  | empty => exact ⟨1, 0, fun w _ _ => by simp⟩
  | cons i M ih =>
    obtain ⟨C₁, c₁, H₁⟩ := ih
    obtain ⟨C₂, c₂, H₂⟩ := h i
    refine ⟨C₂ * C₁, c₂ + c₁, fun w h1 h2 => ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    calc _ ≤ (C₂ * Real.exp (c₂ * |w.im|)) * (C₁ * Real.exp (c₁ * |w.im|)) := mul_le_mul (H₂ w h1 h2) (H₁ w h1 h2) (norm_nonneg _) (le_trans (norm_nonneg _) (H₂ w h1 h2))
      _ = _ := by rw [add_mul, Real.exp_add]; ring

def ΘEL (X : List CharacterEntry) (w : ℂ) (x : ℤ × ℂ) : ℂ := ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) w).prod
def ΘER (X : List CharacterEntry) (w : ℂ) (x : ℤ × ℂ) : ℂ := ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductRight ℝ (entrySums (pr x) {y}) w).prod
def Θrg (p : Multiset (ℤ × ℂ)) (w : ℂ) (x : ℤ × ℂ) : ℂ := rg (p.map fun q => ((|(x + q).1| : ℤ) : ℂ) / 2 + (x + q).2) w
def Θrd (p : Multiset (ℤ × ℂ)) (w : ℂ) (x : ℤ × ℂ) : ℂ := rg (p.map fun q => ((|(-(x + q).1)| : ℤ) : ℂ) / 2 + -(x + q).2) (1 - w)

theorem EL_tensor_eq_prod₂ (X : List CharacterEntry) (M : List (ℤ × ℂ)) (w : ℂ) : GaussianGammaProductLeft ℝ (entrySums (bL M) X) w = (M.map (ΘEL X w)).prod := ELp M X w
theorem ER_tensor_eq_prod₂ (X : List CharacterEntry) (M : List (ℤ × ℂ)) (w : ℂ) : GaussianGammaProductRight ℝ (entrySums (bL M) X) w = (M.map (ΘER X w)).prod := ERp M X w
theorem rg_tensor_eq_prod (p : Multiset (ℤ × ℂ)) (M : List (ℤ × ℂ)) (w : ℂ) : rg (lR (tR M p)) w = (M.map (Θrg p w)).prod := by
  have : rg (lR (tR M p)) w = ((tR (M : Multiset (ℤ × ℂ)) p).map fun x => (Gammaℂ (w + (((|x.1| : ℤ) : ℂ) / 2 + x.2)))⁻¹).prod := by
    simp only [rg, lR, Multiset.map_map]; rfl
  rw [this, rgp]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Θrg, rg, Multiset.map_map]; rfl
theorem rg_dualParameter_eq_prod (p : Multiset (ℤ × ℂ)) (M : List (ℤ × ℂ)) (w : ℂ) : rg (lR (dualParameter (tR M p))) (1 - w) = (M.map (Θrd p w)).prod := by
  have : rg (lR (dualParameter (tR M p))) (1 - w) = ((tR (M : Multiset (ℤ × ℂ)) p).map fun x => (Gammaℂ (1 - w + (((|(-x.1)| : ℤ) : ℂ) / 2 + -x.2)))⁻¹).prod := by
    simp only [rg, lR, dualParameter, Multiset.map_map]; rfl
  rw [this, rgp]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Θrd, rg, Multiset.map_map]; rfl

theorem hsh (h : ℂ → CharacterEntry → ℂ) (hh : ∀ (w c : ℂ) (j : ℤ) (ξ : ℂ), h w (j, ξ + c) = h (w + c) (j, ξ)) (w c : ℂ) (i : ℤ) (ζ : ℂ) (y : CharacterEntry) :
    h w (p1 (i, ζ + c) + y) * h w (p2 (i, ζ + c) + y) = h (w + c) (p1 (i, ζ) + y) * h (w + c) (p2 (i, ζ) + y) := by
  have e1 : p1 (i, ζ + c) + y = ((p1 (i, ζ) + y).1, (p1 (i, ζ) + y).2 + c) := by ext <;> simp [p1]; ring
  have e2 : p2 (i, ζ + c) + y = ((p2 (i, ζ) + y).1, (p2 (i, ζ) + y).2 + c) := by ext <;> simp [p2]; ring
  rw [e1, e2, hh, hh]

theorem hLs (w c : ℂ) (j : ℤ) (ξ : ℂ) : hL w (j, ξ + c) = hL (w + c) (j, ξ) := by
  have e : w + (ξ + c) = w + c + ξ := by ring
  simp only [hL, e]
theorem hRs (w c : ℂ) (j : ℤ) (ξ : ℂ) : hR w (j, ξ + c) = hR (w + c) (j, ξ) := by
  have e : w + (ξ + c) = w + c + ξ := by ring
  simp only [hR, e]

theorem ne1 (x : ℤ × ℂ) (y : CharacterEntry) : entrySums ((pr x : List CharacterEntry) : Multiset CharacterEntry) {y} ≠ 0 := by
  intro h0
  have := congrArg Multiset.card h0
  simp [entrySums, pr] at this

theorem family_leftFactor (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (X : List CharacterEntry) : Fam (ΘEL X) where
  sh := fun w i ζ c => by
    unfold ΘEL
    refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    have e : ∀ x w, GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) w = hL w (p1 x + y) * hL w (p2 x + y) := fun x w => one (hL w) x y
    rw [e, e]; exact hsh hL hLs w c i ζ y
  df := fun x => differentiable_multiset_map_prod₂ _ _ fun y => (heb ℝ _).1
  bd := fun x a b => exists_exp_bound_multiset_prod _ _ a b fun y => by
    obtain ⟨C, hC⟩ := (heb ℝ _).2.2 (ne1 x y) a b
    refine ⟨|C|, 0, fun w h1 h2 => le_trans (hC w h1 h2).1 ?_⟩
    have : Real.exp (-w.im ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w.im])
    simp only [zero_mul, Real.exp_zero, mul_one]
    calc C * Real.exp (-w.im ^ 2 / 2) ≤ |C| * Real.exp (-w.im ^ 2 / 2) := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _

theorem family_rightFactor (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (X : List CharacterEntry) : Fam (ΘER X) where
  sh := fun w i ζ c => by
    unfold ΘER
    refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    have e : ∀ x w, GaussianGammaProductRight ℝ (entrySums (pr x) {y}) w = hR w (p1 x + y) * hR w (p2 x + y) := fun x w => one (hR w) x y
    rw [e, e]; exact hsh hR hRs w c i ζ y
  df := fun x => differentiable_multiset_map_prod₂ _ _ fun y => (heb ℝ _).2.1
  bd := fun x a b => exists_exp_bound_multiset_prod _ _ a b fun y => by
    obtain ⟨C, hC⟩ := (heb ℝ _).2.2 (ne1 x y) a b
    refine ⟨|C|, 0, fun w h1 h2 => le_trans (hC w h1 h2).2 ?_⟩
    have : Real.exp (-w.im ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w.im])
    simp only [zero_mul, Real.exp_zero, mul_one]
    calc C * Real.exp (-w.im ^ 2 / 2) ≤ |C| * Real.exp (-w.im ^ 2 / 2) := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _

theorem family_reciprocalGamma (hrgb : ReciprocalGammaGrowthInStrips) (p : Multiset (ℤ × ℂ)) : Fam (Θrg p) where
  sh := fun w i ζ c => by
    simp only [Θrg, rg, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    simp only [Function.comp, Prod.fst_add, Prod.snd_add]
    congr 2; ring
  df := fun x => drg _
  bd := fun x a b => by
    obtain ⟨R, hR⟩ := msb (p.map fun q => ((|(x + q).1| : ℤ) : ℂ) / 2 + (x + q).2)
    obtain ⟨C, c, h⟩ := hrgb _ R a b
    exact ⟨C, c, fun w h1 h2 => h _ w rfl hR h1 h2⟩

theorem family_dualReciprocalGamma (hrgb : ReciprocalGammaGrowthInStrips) (p : Multiset (ℤ × ℂ)) : Fam (Θrd p) where
  sh := fun w i ζ c => by
    simp only [Θrd, rg, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    simp only [Function.comp, Prod.fst_add, Prod.snd_add]
    congr 2; ring
  df := fun x => (drg _).comp ((differentiable_const _).sub differentiable_id)
  bd := fun x a b => by
    obtain ⟨R, hR⟩ := msb (p.map fun q => ((|(-(x + q).1)| : ℤ) : ℂ) / 2 + -(x + q).2)
    obtain ⟨C, c, h⟩ := hrgb _ R (1 - b) (1 - a)
    refine ⟨C, c, fun w h1 h2 => ?_⟩
    have := h _ (1 - w) rfl hR (by simp; linarith) (by simp; linarith)
    have him : |(1 - w).im| = |w.im| := by simp
    rwa [him] at this

end GeneralLinearForms.Proofs₂.UniformStripBound
