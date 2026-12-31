import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.HyperplaneSectionStatement

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime] {n : ℕ}
variable {Ω Ω' Ω'' : Type} [Field Ω] [Field Ω'] [Field Ω''] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] [Algebra ℂ_[p] Ω'']

def sameClosureAndDimension (y : Fin n → Ω) (y' : Fin n → Ω') : Prop :=
  Spec p y y' ∧ Spec p y' y ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = Algebra.trdeg ℂ_[p] (L0.Rat p y')

variable {p}

theorem point_spec_trans {y : Fin n → Ω} {y' : Fin n → Ω'} {y'' : Fin n → Ω''} (h : Spec p y y')
    (h' : Spec p y' y'') : Spec p y y'' := fun k f hf h0 => h' k f hf (h k f hf h0)

theorem sameClosureAndDimension_symm {y : Fin n → Ω} {y' : Fin n → Ω'} (h : sameClosureAndDimension p y y') : sameClosureAndDimension p y' y :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem sameClosureAndDimension_trans {y : Fin n → Ω} {y' : Fin n → Ω'} {y'' : Fin n → Ω''} (h : sameClosureAndDimension p y y')
    (h' : sameClosureAndDimension p y' y'') : sameClosureAndDimension p y y'' :=
  ⟨point_spec_trans h.1 h'.1, point_spec_trans h'.2.1 h.2.1, h.2.2.trans h'.2.2⟩

theorem sameClosureAndDimension_algHom (φ : Ω →ₐ[ℂ_[p]] Ω') (y : Fin n → Ω) : sameClosureAndDimension p y fun i => φ (y i) := by
  have he : ∀ f : MvPolynomial (Fin n) ℂ_[p], aeval (fun i => φ (y i)) f = φ (aeval y f) := fun f => by
    rw [← MvPolynomial.comp_aeval]; rfl
  refine ⟨fun k f _ h => by rw [he, h, map_zero], fun k f _ h => ?_, ?_⟩
  · rw [he] at h; exact (map_eq_zero_iff φ φ.toRingHom.injective).mp h
  · have hm : (L0.Rat p y).map φ = L0.Rat p fun i => φ (y i) := by
      unfold L0.Rat
      rw [IntermediateField.adjoin_map]
      congr 1
      ext r
      constructor
      · rintro ⟨_, ⟨j, k, rfl⟩, rfl⟩; exact ⟨j, k, map_div₀ φ _ _⟩
      · rintro ⟨j, k, rfl⟩; exact ⟨_, ⟨j, k, rfl⟩, map_div₀ φ _ _⟩
    rw [← hm]
    exact ((L0.Rat p y).equivMap φ).trdeg_eq

theorem aeval_smul_of_isHomogeneous₂ {f : MvPolynomial (Fin n) ℂ_[p]} {k : ℕ} (hf : f.IsHomogeneous k) (la : Ω)
    (y : Fin n → Ω) : aeval (la • y) f = la ^ k * aeval y f := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i, m i = k := by
    have h1 := hf (mem_support_iff.mp hm)
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem point_spec_smul (la : Ω) (y : Fin n → Ω) : Spec p y (la • y) := fun k f hf h => by
  rw [aeval_smul_of_isHomogeneous₂ hf, h, mul_zero]

theorem sameClosureAndDimension_smul {la : Ω} (hla : la ≠ 0) (y : Fin n → Ω) : sameClosureAndDimension p y (la • y) := by
  refine ⟨point_spec_smul la y, fun k f hf h => ?_, ?_⟩
  · rw [aeval_smul_of_isHomogeneous₂ hf] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hla)
  · have : L0.Rat p (la • y) = L0.Rat p y := by
      unfold L0.Rat
      simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hla]
    rw [this]

theorem exists_transcendental_div_of_trdeg_eq_one (y : Fin n → Ω) (h : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    ∃ j k, Transcendental ℂ_[p] (y j / y k) := by
  by_contra hc
  have : Algebra.IsAlgebraic ℂ_[p] (L0.Rat p y) := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    rintro _ ⟨j, k, rfl⟩
    have : IsAlgebraic ℂ_[p] (y j / y k) := by
      by_contra h1; exact hc ⟨j, k, h1⟩
    exact this.isIntegral
  rw [trdeg_eq_zero] at h
  exact zero_ne_one h

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
