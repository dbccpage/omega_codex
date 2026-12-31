import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

structure discreteValuedGaloisData (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] where
  norm_p : ‖(p : Cp)‖ = (p : ℝ)⁻¹
  isom : ∀ (σ : G) (x : Cp), ‖σ • x‖ = ‖x‖
  G_compact : CompactSpace G
  orbit_cont : ∀ x : Cp, Continuous fun σ : G => σ • x
  ιq : ℚ_[p] →+* Cp
  ιq_norm : ∀ a : ℚ_[p], ‖ιq a‖ = ‖a‖
  ιq_fix : ∀ (σ : G) (a : ℚ_[p]), σ • ιq a = ιq a
  chi : G →* ℤ_[p]ˣ
  chi_cont : Continuous fun σ : G => ((chi σ : ℤ_[p]ˣ) : ℤ_[p])
  chi_cyc : ∀ (n : ℕ) (ζ : Cp), ζ ^ (p ^ n) = 1 → ∀ σ : G,
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (chi σ : ℤ_[p])).val)
  chi_triv : ∀ σ : G, (∀ x : Cp, σ • x = x) → chi σ = 1
  K' : Subfield Cp
  K'_closed : IsClosed (K' : Set Cp)
  K'_fix : ∀ σ : G, ∀ x ∈ K', σ • x = x
  K'_discrete : ∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
  K'_res : ∀ P : Polynomial K', P.Monic → 0 < P.natDegree → (∀ i, ‖(P.coeff i : Cp)‖ ≤ 1) →
    ∃ x ∈ K', ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField K' Cp, FiniteDimensional K' E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ K', ‖π‖ = ‖vp‖ ^ Module.finrank K' E) ∧
      (∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K' E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank K' E) → Cp, (∀ i, a i ∈ K') ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  K'_dense : ∀ x : Cp, ∀ ε : ℝ, 0 < ε → ∃ y : Cp, IsAlgebraic K' y ∧ ‖x - y‖ < ε
  galK : ∀ (L : IntermediateField K' Cp), FiniteDimensional K' L → IsGalois K' L →
    ∀ e : L ≃ₐ[K'] L, ∃ σ : G, ∀ y : L, σ • (y : Cp) = (e y : Cp)

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
