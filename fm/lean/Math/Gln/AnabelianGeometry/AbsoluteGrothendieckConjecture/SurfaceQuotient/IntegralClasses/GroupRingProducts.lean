import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] {V : Subgroup Φ}

theorem left_invariant_of_right_invariant_of_normal [hV : V.Normal] {f : Φ → ℤ_[p]} (hf : ∀ q : Φ, ∀ v ∈ V, f (q * v) = f q) (v : Φ)
    (hv : v ∈ V) (q : Φ) : f (v * q) = f q := by
  have h1 : q⁻¹ * v * q ∈ V := by simpa using hV.conj_mem v hv q⁻¹
  have h2 : v * q = q * (q⁻¹ * v * q) := by group
  rw [h2, hf q _ h1]

theorem lm_out_mul (f : Φ → ℤ_[p]) (hf : ∀ q : Φ, ∀ v ∈ V, f (q * v) = f q) (a : Φ) :
    f ((a : Φ ⧸ V).out) = f a := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul V a
  rw [hw, hf a w w.2]

variable [Fintype (Φ ⧸ V)]

theorem cosetConvolution_eq_sum (f g : Φ → ℤ_[p]) (q : Φ) :
    cosetConvolution p V f g q = ∑ t : Φ ⧸ V, f t.out * g ((t.out)⁻¹ * q) :=
  finsum_eq_sum_of_fintype _

theorem groupRingProduct_right_invariant {g : Φ → ℤ_[p]} (hg : ∀ q : Φ, ∀ v ∈ V, g (q * v) = g q) (f : Φ → ℤ_[p]) :
    ∀ q : Φ, ∀ v ∈ V, cosetConvolution p V f g (q * v) = cosetConvolution p V f g q := by
  intro q v hv
  simp only [cosetConvolution_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, hg _ v hv]

theorem groupRingProduct_add_left (f₁ f₂ g : Φ → ℤ_[p]) (q : Φ) :
    cosetConvolution p V (fun y : Φ => f₁ y + f₂ y) g q = cosetConvolution p V f₁ g q + cosetConvolution p V f₂ g q := by
  simp only [cosetConvolution_eq_sum, add_mul, Finset.sum_add_distrib]

theorem groupRingProduct_sub_right (f g₁ g₂ : Φ → ℤ_[p]) (q : Φ) :
    cosetConvolution p V f (fun y : Φ => g₁ y - g₂ y) q = cosetConvolution p V f g₁ q - cosetConvolution p V f g₂ q := by
  simp only [cosetConvolution_eq_sum, mul_sub, Finset.sum_sub_distrib]

theorem groupRingProduct_sum_right {ι : Type} [Fintype ι] (f : Φ → ℤ_[p]) (g : ι → Φ → ℤ_[p]) (q : Φ) :
    cosetConvolution p V f (fun y : Φ => ∑ j : ι, g j y) q = ∑ j : ι, cosetConvolution p V f (g j) q := by
  simp only [cosetConvolution_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
