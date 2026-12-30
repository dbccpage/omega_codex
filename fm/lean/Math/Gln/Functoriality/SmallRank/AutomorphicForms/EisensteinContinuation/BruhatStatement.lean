import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def BruhatConstantTerm (l : LeviMeasureData F S0 n) : Prop := ∀ (j : ℕ), 1 ≤ j → j ≤ n → ∀ Rp, IsRepsP Rp →
  ∀ (ν : Measure (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j))) E, IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) ν E →
  ∀ T : Sp n F → adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j) → ℂ, (∀ γ, Continuous (T γ)) →
  (∀ a b γ, T (mS a * nS b * γ) = T γ) →
  (∀ γ η (u u' : adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)), u'.1 = ιG S0 η * u.1 → η ∈ unipotentRadicalSp (maximalParabolicWeight n j) F → T (γ * η) u = T γ u') →
  ∫⁻ u in E, ∑' γ : Rp, ‖T γ.1 u‖ₑ ∂ν ≠ ⊤ →
  (∀ γ u, ∃ c ∈ C2L l, ∀ (v : adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) (a : NormOneAdelicGL F S0 n), ∀ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n),
    ιG S0 γ * v.1 * (ιG S0 γ)⁻¹ = mA a.1 * u' → T γ (v * u) = c a) →
  (j < n → ∫ u in E, ∑' γ : Rp, T γ.1 u ∂ν = 0) ∧
  (j = n → ∫ u in E, ∑' γ : Rp, T γ.1 u ∂ν = T 1 1 + ∫ u, T (mS (Jn n F) * wSp n F)⁻¹ u ∂ν)
end EisensteinContinuation.C
