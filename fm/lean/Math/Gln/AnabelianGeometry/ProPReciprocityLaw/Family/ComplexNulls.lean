import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dimension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Relations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial MumfordTateTateForms MumfordTateTateForms.LG

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isNondegenerate_thetaSeries (hΩ : IsPeriodMatrix Ω) : IsNondegenerate (thetaSeries 16 Ω 0) := by
  rw [isNondegenerate_iff_quarter, ← null_eq_quarterMatrix hΩ, null, ← thetaCoordinate_eq_coord]
  exact (PeriodBoundSiegelFamilies.sup g Ω hΩ 0).1

namespace Series

def toQuarter {A : Type} [CommRing A] [Algebra ℂ A] (θ : Level g 16 → A) (β : Quarter g) : A :=
  ∑ a, quarterMatrix g β a • θ a

theorem aeval_toQuarter {A : Type} [CommRing A] [Algebra ℂ A] (θ : Level g 16 → A)
    (F : MvPolynomial (Quarter g) ℂ) : aeval θ (bind₁ (toQuarter X) F) = aeval (toQuarter θ) F := by
  simp only [aeval_bind₁, toQuarter, map_sum, map_smul, aeval_X]
  rfl

theorem aeval_toQuarter_thetaSeries {F} (hF : F ∈ LevelRing.IX g) (hΩ : IsPeriodMatrix Ω) (c : ℂ) :
    aeval (toQuarter (c • thetaSeries 16 Ω 0)) F = 0 := by
  obtain ⟨⟨e, he⟩, h⟩ := hF
  change aeval (quarterMatrix g *ᵥ _) F = 0
  rw [mulVec_smul, ← null_eq_quarterMatrix hΩ, ← thetaNull_eq_null, ← mul_zero (c ^ e), ← h Ω hΩ]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [← he.degree_eq_sum_deg_support hm, mul_left_comm]

variable (g) in
def thetaCone : Set (Level g 16 → ℂ) := {θ | ∃ Ω, ∃ c : ℂ, IsPeriodMatrix Ω ∧ θ = c • thetaSeries 16 Ω 0}

theorem hasDimLE_image_thetaCone : HasDimLE (toQuarter '' thetaCone g) (siegelDim g + 1) := by
  intro I
  obtain ⟨Q, h0, hQ⟩ := PeriodBoundSiegelFamilies.dep g I
  refine ⟨Q.map (algebraMap Qb ℂ),
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap Qb ℂ).injective)).2 h0, ?_⟩
  rintro _ ⟨_, ⟨Ω, c, hΩ, rfl⟩, rfl⟩
  rw [eval_map, ← aeval_def, ← aeval_rename]
  exact aeval_toQuarter_thetaSeries hQ hΩ c

theorem hasDimLE_thetaCone : HasDimLE (thetaCone g) (siegelDim g + 1) := by
  have key (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] (θ : Level g 16 → A)
      (hθ : Function.Surjective (aeval (R := ℂ) θ))
      (h : ∀ f ∈ vanishingIdeal ℂ (thetaCone g), aeval θ f = 0) :
      Algebra.trdeg ℂ A ≤ (siegelDim g + 1 : ℕ) := by
    have hinv (a) : ∑ β, levelMatrix g a β • toQuarter θ β = θ a := by
      simp only [toQuarter, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp [← Finset.sum_smul, ← Matrix.mul_apply, levelMatrix_mul_quarterMatrix, Matrix.one_apply]
    have hle : (aeval θ).range ≤ Algebra.adjoin ℂ (Set.range (toQuarter θ)) := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact Algebra.adjoin_le (Set.range_subset_iff.2 fun a => hinv a ▸
        Subalgebra.sum_mem _ fun β _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self β)) _)
    have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (toQuarter θ))) A :=
      ⟨fun a => isAlgebraic_algebraMap (R := Algebra.adjoin ℂ (Set.range (toQuarter θ))) ⟨a, hle (hθ a)⟩⟩
    refine hasDimLE_image_thetaCone.trdeg_le (x := toQuarter θ) fun f hf => ?_
    rw [← aeval_toQuarter]
    exact h _ fun x hx => (aeval_toQuarter x f).trans (hf _ ⟨x, hx, rfl⟩)
  exact hasDimLE_iff_trdeg_le.2 fun P _ hP => key _ (Dimension.genericPoint P)
    (fun a => by simpa using Ideal.Quotient.mk_surjective a)
    fun f hf => by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hP hf)

end Series

open Series

theorem complexNulls : ComplexNulls := by
  refine fun g θ => ⟨fun ⟨h, hθ⟩ => ?_, ?_⟩
  · rw [isNondegenerate_iff_quarter] at hθ
    obtain ⟨Ω, c, hΩ, hc⟩ := PeriodBoundSiegelFamilies.mod g (quarterMatrix g *ᵥ θ) (fun e F he hF => by
      have := h.aeval_complex (f := bind₁ (toQuarter X) (F.map (algebraMap Qb ℂ))) (by simp)
      simp only [aeval_toQuarter, aeval_map_algebraMap] at this
      exact this fun Ω c hΩ => aeval_toQuarter_thetaSeries ⟨⟨e, he⟩, hF⟩ hΩ c) hθ
    refine ⟨Ω, c, hΩ, fun h0 => by simp [hc, h0] at hθ, quarterMatrix_injective ?_⟩
    rw [hc, mulVec_smul, thetaNull_eq_null, null_eq_quarterMatrix hΩ]
  · rintro ⟨Ω, c, hΩ, hc, rfl⟩
    exact ⟨(isNull_thetaSeries hΩ).smul c, (isNondegenerate_thetaSeries hΩ).smul hc.isUnit⟩

theorem exists_null_relation (I : Fin (siegelDim g + 1 + 1) → Level g 16) (R : Type) [CommRing R]
    [Nontrivial R] : ∃ P, rename I P ∈ nullIdeal g 16 ∧ P.map (algebraMap ℤ R) ≠ 0 :=
  let ⟨_, h0, hf⟩ := hasDimLE_thetaCone I
  exists_primitive_relation (by simp) I h0 (fun Ω c hΩ => hf _ ⟨Ω, c, hΩ, rfl⟩) R

theorem nullDimension : NullDimension := by
  intro g k _ I
  obtain ⟨P, hP, h0⟩ := exists_null_relation I k
  refine ⟨_, h0, fun θ hθ => ?_⟩
  rw [eval_map, ← aeval_def, ← aeval_rename]
  exact isNull_iff.1 hθ _ hP

end MainClauses.AnabelianReciprocity.ProP.Family
