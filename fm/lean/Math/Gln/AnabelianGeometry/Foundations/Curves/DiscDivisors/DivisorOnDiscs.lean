import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.ExpansionOnDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

def DiscFactorDivisor (X : ModelInDiscsAtInfinity M τ C) {N : ℕ} (zs : Fin (r + 1) → Fin N → Ω) (ν : Fin (r + 1) → ℤ) : HDiv Ω F :=
  ∑ j, ((ν j + N) • Finsupp.single (X.Q j 0) 1 - ∑ i, Finsupp.single (X.Q j (zs j i)) 1)

theorem single_discPlace_apply (X : ModelInDiscsAtInfinity M τ C) {j j₀ : Fin (r + 1)} {z z₀ : Ω} (hz : ‖b.j z‖ < 1) (hz₀ : ‖b.j z₀‖ < 1) :
    (Finsupp.single (X.Q j z) (1 : ℤ)) (X.Q j₀ z₀) = if j = j₀ ∧ z = z₀ then 1 else 0 := by
  rw [Finsupp.single_apply]
  by_cases h : X.Q j z = X.Q j₀ z₀
  · rw [if_pos h, if_pos (discPlace_injective X hz hz₀ h)]
  · rw [if_neg h, if_neg]
    rintro ⟨rfl, rfl⟩; exact h rfl

theorem discFactorDivisor_apply_discPlace (X : ModelInDiscsAtInfinity M τ C) {N : ℕ} (zs : Fin (r + 1) → Fin N → Ω) (hzs : ∀ j i, ‖b.j (zs j i)‖ < 1) (ν : Fin (r + 1) → ℤ)
    (j₀ : Fin (r + 1)) {z₀ : Ω} (hz₀ : ‖b.j z₀‖ < 1) :
    DiscFactorDivisor X zs ν (X.Q j₀ z₀) = (if z₀ = 0 then ν j₀ else 0) - ∑ i, ((if zs j₀ i = z₀ then 1 else 0) - (if z₀ = 0 then 1 else 0)) := by
  have h0 : ‖b.j 0‖ < 1 := by simp
  have hj : ∀ j, (((ν j + N) • Finsupp.single (X.Q j 0) (1 : ℤ) - ∑ i, Finsupp.single (X.Q j (zs j i)) 1 : HDiv Ω F)) (X.Q j₀ z₀) =
      if j = j₀ then (ν j + N) * (if z₀ = 0 then 1 else 0) - ∑ i, (if zs j i = z₀ then 1 else 0) else 0 := by
    intro j
    rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, single_discPlace_apply X h0 hz₀]
    simp_rw [single_discPlace_apply X (hzs j _) hz₀]
    by_cases h : j = j₀
    · subst h; simp [eq_comm]
    · simp [h]
  unfold DiscFactorDivisor
  rw [Finsupp.finsetSum_apply]
  simp_rw [hj]
  rw [Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ _), Finset.sum_sub_distrib]
  split_ifs <;> simp <;> ring

theorem discFactorDivisor_apply_off_discs (X : ModelInDiscsAtInfinity M τ C) {N : ℕ} (zs : Fin (r + 1) → Fin N → Ω) (hzs : ∀ j i, ‖b.j (zs j i)‖ < 1) (ν : Fin (r + 1) → ℤ)
    (Q : HPlace Ω F) (hQ : ¬ IsPlaceInDisc X Q) : DiscFactorDivisor X zs ν Q = 0 := by
  have hs : ∀ j z, ‖b.j z‖ < 1 → (Finsupp.single (X.Q j z) (1 : ℤ)) Q = 0 := fun j z hz => by
    rw [Finsupp.single_apply, if_neg]; intro h; exact hQ ⟨j, z, hz, h.symm⟩
  unfold DiscFactorDivisor
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, hs j 0 (by simp)]
  simp [hs j _ (hzs j _)]

end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem centreDivisor_apply_discPlace (X : ModelInDiscsAtInfinity M τ S'.C) (j₀ : Fin (r' + 1)) {z₀ : Ω} (hz₀ : ‖b.j z₀‖ < 1) :
    D0 X (X.Q j₀ z₀) = if z₀ = 0 then 1 else 0 := by
  unfold D0
  rw [Finsupp.finsetSum_apply]
  simp_rw [single_discPlace_apply X (by simp : ‖b.j 0‖ < 1) hz₀]
  by_cases h : z₀ = 0
  · subst h; simp
  · simp [Ne.symm h, h]

end
end PadicSections.G.LocalCurveModels.Q.DeL
