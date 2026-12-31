import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.SpanDimension
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.QuadraticBasis
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.LaurentPolynomials

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem isIntegralWhereUnit_map (σ : Y →+* Y) (hK : ∀ c : K, σ (algebraMap K Y c) = algebraMap K Y c)
    {z f : Y} (hz : σ z = z) (hf : IsIntegralWhereUnit K z f) : IsIntegralWhereUnit K z (σ f) := by
  intro V h1 h2
  by_cases hW : V.1.comap σ = ⊤
  · have : f ∈ V.1.comap σ := by rw [hW]; exact ValuationSubring.mem_top _
    exact this
  · let P : HPlace K Y := ⟨V.1.comap σ, fun c => by
      show σ (algebraMap K Y c) ∈ V.1
      rw [hK]; exact V.2.1 c, hW⟩
    have hz1 : z ∈ P.1 := by show σ z ∈ V.1; rw [hz]; exact h1
    have hz2 : z⁻¹ ∈ P.1 := by show σ z⁻¹ ∈ V.1; rw [map_inv₀, hz]; exact h2
    exact hf P hz1 hz2

theorem integralWhereUnit_of_mem_riemannRoch (hF : IsFunField K Y) [IsAlgClosed K] {z y : Y} {P0 Pi : HPlace K Y}
    (hd : IsKloostermanPolePair K z y P0 Pi) (m : ℤ) {f : Y} (hf : InL (KloostermanPoleDivisor P0 Pi m) f) :
    IsIntegralWhereUnit K z f := by
  obtain ⟨hne, hzPi, -, hzi0, -, -, -⟩ := hd
  intro V h1 h2
  have hVi : V ≠ Pi := by rintro rfl; exact hzPi h1
  have hV0 : V ≠ P0 := by rintro rfl; exact hzi0 h2
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base K Y hF).2.1 V
  have hD : KloostermanPoleDivisor P0 Pi m V = 0 := by
    simp [KloostermanPoleDivisor, Finsupp.single_apply, Ne.symm hVi, Ne.symm hV0]
  have := hf V t ht
  rw [hD, neg_zero, zpow_zero] at this
  exact (V.1.valuation_le_one_iff _).1 this

theorem laurent_decomp_of_integralWhereUnit [IsAlgClosed K] [CharP K 2] {a : K} {z y : Y} (hz : Transcendental K z)
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (hrk : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2)
    {f : Y} (hf : IsIntegralWhereUnit K z f) :
    ∃ (N : ℕ) (r s : K[X]), z ^ N * f = aeval z r + aeval z s * y := by
  have hF := isFunField_of_kloosterman_equation hz hy hgen
  obtain ⟨σ, hσ⟩ := exists_algHom_map_eq_add_one_over_adjoin hy hgen hrk
  obtain ⟨u, v, huv⟩ := exists_eq_add_mul_over_adjoin hy hgen f
  have hσF : ∀ w : IntermediateField.adjoin K ({z} : Set Y), σ (w : Y) = w := fun w => σ.commutes w
  have hσK : ∀ c : K, σ (algebraMap K Y c) = algebraMap K Y c := by
    intro c
    have := hσF (algebraMap K _ c)
    simpa using this
  have hσz : σ z = z := hσF (IntermediateField.AdjoinSimple.gen K z)
  have hsf := isIntegralWhereUnit_map σ.toRingHom hσK hσz hf
  have hv : σ f - f = v := by
    rw [huv, map_add, map_mul, hσF, hσF, hσ]; ring
  have hRv : IsIntegralWhereUnit K z (v : Y) := by
    rw [← hv]; intro V h1 h2; exact V.1.sub_mem (hsf V h1 h2) (hf V h1 h2)
  have hRu : IsIntegralWhereUnit K z (u : Y) := by
    have : (u : Y) = f - v * y := by rw [huv]; ring
    rw [this]; intro V h1 h2
    exact V.1.sub_mem (hf V h1 h2) (V.1.mul_mem _ _ (hRv V h1 h2) (kloosterman_root_mem_place_of_mem_of_inv_mem hy V h1 h2))
  obtain ⟨N1, r1, h1⟩ := laurent_of_integralWhereUnit hF hz hRu u.2
  obtain ⟨N2, r2, h2⟩ := laurent_of_integralWhereUnit hF hz hRv v.2
  refine ⟨N1 + N2, X ^ N2 * r1, X ^ N1 * r2, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, aeval_X, ← h1, ← h2, huv]
  ring

end G
end PadicSections
