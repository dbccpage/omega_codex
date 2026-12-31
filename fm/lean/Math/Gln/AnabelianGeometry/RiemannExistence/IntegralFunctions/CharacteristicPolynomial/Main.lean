import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.CharacteristicPolynomial.CramerIdentity

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial
open scoped Matrix

theorem charpoly_cramer {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hh : h ≠ 0) (d : ℕ) (hd : ∀ x, Nat.card (p ⁻¹' {x}) = d) (f b : Y → ℂ)
    (hf : f ∈ IntegralContinuousFunctions h p) (hb : b ∈ IntegralContinuousFunctions h p) :
    (∀ k : ℕ, (fun w : NonvanishingLocus₃ h => ((hfin w).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod.coeff k) ∈ LocalizationAwayFunctions h) ∧
    ∃ a : Fin d → NonvanishingLocus₃ h → ℂ, (∀ j, a j ∈ LocalizationAwayFunctions h) ∧ ∀ y, (((hfin (p y)).toFinset.val.map (fun y' => Polynomial.X - Polynomial.C (f y'))).prod.discr) * b y =
      ∑ j : Fin d, a j (p y) * f y ^ (j : ℕ) := by
  obtain ⟨t, ht, hinj, himg⟩ := exists_fibre_enumeration hfin d hd
  have hfi : ∀ j, IsIntegral (localisedFunctionSubalgebra h) (fun w => f (t j w)) :=
    fun j => isIntegral_comp_section h p f hf.2 (t j) (ht j)
  have hbi : ∀ j, IsIntegral (localisedFunctionSubalgebra h) (fun w => b (t j w)) :=
    fun j => isIntegral_comp_section h p b hb.2 (t j) (ht j)
  have hprod : ∀ w : NonvanishingLocus₃ h, ((hfin w).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod =
      ∏ y ∈ (hfin w).toFinset, (Polynomial.X - Polynomial.C (f y)) :=
    fun w => (Finset.prod_eq_multiset_prod _ _).symm
  refine ⟨fun k => ?_, ?_⟩
  · simp only [hprod]
    exact coeff_fibre_prod_mem_localizationAwayFunctions h hh hp hfin t hinj himg f hf.1 hfi k
  have htr : ∀ m e : ℕ, (fun w : NonvanishingLocus₃ h => ∑ y ∈ (hfin w).toFinset, f y ^ m * b y ^ e) ∈ LocalizationAwayFunctions h :=
    fun m e => sum_fibre_mem_localizationAwayFunctions h hh hp hfin t hinj himg _ ((hf.1.pow m).mul (hb.1.pow e))
      (fun j => ((hfi j).pow m).mul ((hbi j).pow e))
  let GA : Matrix (Fin d) (Fin d) (localisedFunctionSubalgebra h) := fun j k => ⟨_, (mem_localisedFunctionSubalgebra h _).2 (htr ((j : ℕ) + k) 0)⟩
  let βA : Fin d → localisedFunctionSubalgebra h := fun k => ⟨_, (mem_localisedFunctionSubalgebra h _).2 (htr k 1)⟩
  obtain ⟨V, hV⟩ : ∃ V : NonvanishingLocus₃ h → Matrix (Fin d) (Fin d) ℂ,
      V = fun w => Matrix.vandermonde (fun i => f (t i w)) := ⟨_, rfl⟩
  have hVe : ∀ w i j, V w i j = f (t i w) ^ (j : ℕ) := by
    intro w i j; rw [hV]; rfl
  let ev : NonvanishingLocus₃ h → (localisedFunctionSubalgebra h →+* ℂ) := fun w =>
    (Pi.evalRingHom (fun _ : NonvanishingLocus₃ h => ℂ) w).comp (localisedFunctionSubalgebra h).val.toRingHom
  have hG : ∀ w, GA.map (ev w) = (V w).transpose * V w := by
    intro w; ext j k
    rw [Matrix.map_apply, Matrix.mul_apply]
    change (∑ y ∈ (hfin w).toFinset, f y ^ ((j : ℕ) + k) * b y ^ 0) = _
    rw [himg w, Finset.sum_image (fun i _ l _ hil => hinj w hil)]
    simp only [Matrix.transpose_apply, hVe, pow_zero, mul_one, pow_add]
  have hβ : ∀ w, (ev w) ∘ βA = (V w).transpose *ᵥ (fun i => b (t i w)) := by
    intro w; funext k
    change (∑ y ∈ (hfin w).toFinset, f y ^ (k : ℕ) * b y ^ 1) = _
    rw [himg w, Finset.sum_image (fun i _ l _ hil => hinj w hil)]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hVe, pow_one]
  have key : ∀ w (i : Fin d), (V w).det ^ 2 * b (t i w) =
      ∑ j, (((GA.adjugate *ᵥ βA) j : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ) w * f (t i w) ^ (j : ℕ) := by
    intro w i
    obtain ⟨a', ha'⟩ : ∃ a' : Fin d → ℂ,
        a' = fun j => (((GA.adjugate *ᵥ βA) j : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ) w := ⟨_, rfl⟩
    have ha : a' = ((V w).transpose * V w).adjugate *ᵥ ((V w).transpose *ᵥ (fun i => b (t i w))) := by
      rw [ha']; funext j
      change ev w ((GA.adjugate *ᵥ βA) j) = _
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
        RingHom.mapMatrix_apply, hG, hβ]
    have hm := congrFun (cramer_transpose_mul_adjugate_mulVec (V w) (fun i => b (t i w))) i
    rw [← ha] at hm
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hVe] at hm
    rw [← hm, ha']
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨fun j => (((GA.adjugate *ᵥ βA) j : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ),
    fun j => (mem_localisedFunctionSubalgebra h _).1 ((GA.adjugate *ᵥ βA) j).2, fun y => ?_⟩
  have hy : y ∈ (hfin (p y)).toFinset := (Set.Finite.mem_toFinset _).2 rfl
  rw [himg (p y), Finset.mem_image] at hy
  obtain ⟨i, -, hi⟩ := hy
  have hd0 : 0 < d := Fin.pos i
  have hdisc : ((hfin (p y)).toFinset.val.map (fun y' => Polynomial.X - Polynomial.C (f y'))).prod.discr =
      (V (p y)).det ^ 2 := by
    rw [hprod, himg (p y), Finset.prod_image (fun i _ l _ hil => hinj _ hil), hV]
    exact discr_prod_X_sub_C_eq_det_vandermonde_sq hd0 _
  have := key (p y) i
  rw [hi] at this
  rw [hdisc]
  exact this

end NonPolarizableAndCovers

end
