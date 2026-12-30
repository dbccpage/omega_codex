import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace ExpansionCoefficientLinear

open PadicSections.B ExpansionUnderAutomorphism

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {V : C.CurvePlace₂} {t : C.F}

theorem laurentCoeff_zero_of_valuation_le_iff
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0)) (j : ℤ) : C.cf V t j 0 = 0 :=
  (hN 0 (j - 1)).1 (by simp) j (by omega)

theorem laurentCoeff_algebraMap_mul
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0)) (j : ℤ) (c : Ω) (f : C.F) :
    C.cf V t j (algebraMap Ω C.F c * f) = c * C.cf V t j f := by
  have := hL j c f 0
  rw [add_zero, laurentCoeff_zero_of_valuation_le_iff C hN, add_zero, Algebra.smul_def] at this
  exact this

theorem laurentCoeff_add₅
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (j : ℤ) (f f' : C.F) : C.cf V t j (f + f') = C.cf V t j f + C.cf V t j f' := by
  have := hL j 1 f f'
  rwa [one_smul, one_mul] at this

theorem laurentCoeff_sub₄
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (j : ℤ) (f f' : C.F) : C.cf V t j (f - f') = C.cf V t j f - C.cf V t j f' := by
  have := hL j (-1) f' f
  rwa [neg_smul, one_smul, neg_add_eq_sub, neg_one_mul, neg_add_eq_sub] at this

theorem mono (ht : IsUnif V t) (hE : ∀ f : C.F, ∃! a : ℤ → Ω, C.IsExp V t f a) (n : ℤ) :
    C.cf V t n (t ^ (-n)) = 1 := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have hx : C.IsExp V t (t ^ (-n)) (fun i => if i = n then 1 else 0) := by
    refine ⟨n, fun i hi => if_neg (ne_of_gt hi), fun N => ?_⟩
    by_cases hN : -(N : ℤ) ≤ n
    · rw [Finset.sum_eq_single n (fun i _ hi => by simp [hi])
        (fun h => absurd (Finset.mem_Icc.2 ⟨hN, le_rfl⟩) h)]
      simp
    · rw [Finset.Icc_eq_empty hN, Finset.sum_empty, sub_zero, map_zpow₀]
      exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by omega)
  rw [laurentCoeff_eq_of_isExp₂ C (hE _) hx n]; simp

end ExpansionCoefficientLinear
end PadicSections.G.ThetaVarieties
