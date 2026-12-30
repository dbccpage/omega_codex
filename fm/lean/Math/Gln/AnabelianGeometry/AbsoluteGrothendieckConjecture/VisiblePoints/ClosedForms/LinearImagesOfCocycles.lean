import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.W80.Clo
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_endomorphism_apply_eq_sum_single {h : ℕ} (e : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (a : Fin h → ℤ_[p]) (i : Fin h) :
    e a i = ∑ i', a i' * e (Pi.single i' 1) i := by
  have h1 : a = ∑ i', a i' • (Pi.single i' (1 : ℤ_[p]) : Fin h → ℤ_[p]) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  simp [map_sum, map_smul, Finset.sum_apply]

theorem linear_image_factorsThroughFiniteQuotient {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC} (A : GaussFieldAbelConverse.GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) {h : ℕ}
    (ρ : GaussFieldAbelConverse.Rep A.U h) (P : isometricAutFixing A.H → Fin h → ℤ_[p]) (hco : GaussFieldAbelConverse.Coc A res ρ P)
    (e : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (i : Fin h) (k : ℕ) :
    factorsThroughFiniteQuotient A.H (fun σ => PadicInt.toZModPow k (e (P σ) i)) := by
  classical
  choose T hT e1 using fun i' => hco.2 i' k
  refine ⟨Finset.univ.biUnion T, fun s hs => ?_, fun σ τ hst => ?_⟩
  · obtain ⟨i', -, hs'⟩ := Finset.mem_biUnion.mp hs
    exact hT i' s hs'
  · show PadicInt.toZModPow k (e (P σ) i) = PadicInt.toZModPow k (e (P τ) i)
    rw [padicInt_endomorphism_apply_eq_sum_single e (P σ) i, padicInt_endomorphism_apply_eq_sum_single e (P τ) i, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have e2 : PadicInt.toZModPow k (P σ i') = PadicInt.toZModPow k (P τ i') :=
      e1 i' σ τ fun s hs => hst s (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hs⟩)
    rw [map_mul, map_mul, e2]

theorem cocycle_map_of_equivariant {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC} (A : GaussFieldAbelConverse.GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) {h : ℕ}
    (ρ : GaussFieldAbelConverse.Rep A.U h) (P : isometricAutFixing A.H → Fin h → ℤ_[p]) (hco : GaussFieldAbelConverse.Coc A res ρ P)
    (e : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
    (hc : ∀ (σ : isometricAutFixing A.H) (b : Fin h → ℤ_[p]), e (ρ (res σ) b) = ρ (res σ) (e b)) :
    GaussFieldAbelConverse.Coc A res ρ (fun σ => e (P σ)) :=
  ⟨fun σ τ => by simp only [hco.1 σ τ, map_add, hc], fun i k => linear_image_factorsThroughFiniteQuotient A res ρ P hco e i k⟩

end
end AbsoluteGrothendieck.W80.Clo
