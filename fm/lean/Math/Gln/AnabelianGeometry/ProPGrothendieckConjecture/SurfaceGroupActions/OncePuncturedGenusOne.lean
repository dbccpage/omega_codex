import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
def F2 (p : ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] (a b : Fin 1 → Q) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin 1 → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β
def ForAllOncePuncturedGenusOne (T : ℕ → Prop → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (a b : Fin 1 → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (u : Multiplicative ℤ_[p] →* Q),
    p ≠ 2 → Cv F D → F2 p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → Continuous u → u (.ofAdd 1) = rel a b →
    (∀ e, ∃ q, e * j (rel a b) * e⁻¹ = j (q * u (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
    T p (HasOpenSymplecticImage p j π a b) (IsHyperbolicCurveArithmeticGroup p {p} (insert {1} {H | ∃ q, H = Set.range fun t => q * u t * q⁻¹}) j π)
def FLe : Prop := ForAllOncePuncturedGenusOne fun _ s c => s → c
def OncePuncturedGenusOneExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllOncePuncturedGenusOne fun p s _ => p = q → ¬ s
end ProPGrothendieck.SurfaceActionLimitTower
