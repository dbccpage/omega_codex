import Gln.ForMathlib.NumberTheory.SphericalFunctions.Spherical

open Finset Matrix
open scoped ValuativeRel

namespace Science.SphericalFunctions

theorem macdonald_formula_localField {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [MeasurableSpace (GL (Fin n) 𝒪[F])]
    [BorelSpace (GL (Fin n) 𝒪[F])] (μ : MeasureTheory.Measure (GL (Fin n) 𝒪[F]))
    [MeasureTheory.IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ϖ : Fˣ}
    (hϖ : IsUniformizer 𝒪[F] ϖ) {z : Fin n → ℂˣ} (hz : Function.Injective z)
    {l : Fin n → ℤ} (hl : Antitone l) {q : ℂ} (hq : q = Nat.card 𝓀[F]) :
    ∫ k, sphericalVector 𝒪[F] ϖ z (GeneralLinearGroup.map (algebraMap 𝒪[F] F) k * torus ϖ l) ∂μ =
      sqrtCard 𝒪[F] ^ (-twoRho l) * (qFactorial q⁻¹ n)⁻¹ *
      ∑ w : Equiv.Perm (Fin n), (∏ i, (z (w i) : ℂ) ^ l i) *
        ∏ i, ∏ j ∈ Ioi i, (1 - q⁻¹ * (z (w j) / z (w i))) / (1 - z (w j) / z (w i)) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace F
  have _ := isUniformAddGroup_of_addCommGroup (G := F)
  rw [← sphericalFunction_eq_integral (fun N => IsLocalRing.isOpen_maximalIdeal_pow _ N) μ hϖ,
    macdonald_formula hϖ hz hl hq]

end Science.SphericalFunctions
