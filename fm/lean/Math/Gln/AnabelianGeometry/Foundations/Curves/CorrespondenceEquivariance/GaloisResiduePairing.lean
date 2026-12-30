import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.GaloisConjugateDerivation

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

section
variable (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
  {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω)
include hDe2 hCa0 hAc hp hU hC

theorem residue_galois_equivariant (V : C.CurvePlace₂) (y : C.F) :
    Δ.rs (C.gp σ V) ((C.lift σ).σ y) = σ (Δ.rs V y) := by
  have hc := fun W x => ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 W x).2
  have hτ := isUnif_chosen_uniformizer hC.1 V
  have hA := ((hAc p K k Ω hp hU C hC).2.2 σ).2.1 V (un C V) 1 (y / Δ.dr (un C V)) hτ
  rw [hc V y _ hτ, hc _ _ _ hA.1, derivation_lift_comm₂ hDe2 hp hU hC Δ σ, ← map_div₀, hA.2]

theorem adelePairing_galois_equivariant (ξ : C.CurvePlace₂ →₀ C.F) (hξ : IsRationalRepartition k C ξ) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (y : C.F) : Δ.pr ξ ((C.lift σ).σ y) = σ (Δ.pr ξ y) := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hne : ξ V ≠ 0 := Finsupp.mem_support_iff.1 hV
  have hpt := (hξ V).2 hne
  have hgp : C.gp σ V = V := ((hAc p K k Ω hp hU C hC).2.2 σ).2.2 (k0 K k Ω) V hpt hσ
  have hfix : (C.lift σ).σ (ξ V) = ξ V := lift_fixes_base_functions hC σ hσ _ (hξ V).1
  have := residue_galois_equivariant hDe2 hCa0 hAc hp hU hC Δ σ V (ξ V * y)
  rw [hgp, map_mul, hfix] at this
  exact this

end

end PadicSections.G.Mv
