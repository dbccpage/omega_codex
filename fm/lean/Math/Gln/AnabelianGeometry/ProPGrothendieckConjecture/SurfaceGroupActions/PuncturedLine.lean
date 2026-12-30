import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
def A0 (T : ℕ → ℕ → Prop → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (n : ℕ) (x : Fin (n + 1) → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q),
    p ≠ 2 → 3 ≤ n → Cv F D → IsProPPuncturedSphereGroup p x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → (∀ i, Continuous (u i) ∧ u i (.ofAdd 1) = x i ∧
      ∀ e, ∃ q, e * j (x i) * e⁻¹ = j (q * u i (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
    T p n (∀ i ≠ .last n, ∃ (e : E) (t : Fin (n + 1) → Q) (a : ℤ_[p]), π e ∈ Ge F ∧ a ≠ 0 ∧ ∀ c, e * j (x c) * e⁻¹ = j (t c * x c * (t c)⁻¹) ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l →
        (l (t c)).toAdd = if c = i then a * (l (x (.last n))).toAdd else if c = .last n then a * (l (x i)).toAdd else 0)
      (IsHyperbolicCurveArithmeticGroup p {p} (insert {1} {H | ∃ i q, H = Set.range fun s => q * u i s * q⁻¹}) j π)
def GenusZeroDenseImageCriterion : Prop := A0 fun _ _ s c => s → c
def PuncturedLineExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 3 ≤ r → ¬ A0 fun p n s _ => p = q → n = r → ¬ s
end ProPGrothendieck.SurfaceActionLimitTower
