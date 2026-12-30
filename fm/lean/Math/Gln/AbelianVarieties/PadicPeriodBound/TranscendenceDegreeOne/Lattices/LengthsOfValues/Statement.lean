import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
variable {K : Type} [Field K] [NumberField K] {A : Arith}
abbrev P2 (K : Type) [Field K] := MvPolynomial Bool (𝓞 K)
def Crv (f : P2 K) (δ : ℕ) : Prop := Prime (f.map (algebraMap _ K)) ∧ 0 < δ ∧ (f - .X true ^ δ).degreeOf true < δ
section
variable {R Ω : Type} [CommRing R] [Fintype Ω] [DecidableEq Ω] (ψ : P2 K →+* Matrix Ω Ω R)
def OnF (f : P2 K) (ρ : 𝓞 K →+* R) (x : R) : Prop := ψ f = 0 ∧ ψ (.X false) = x • 1 ∧ ∀ a, ψ (.C a) = ρ a • 1
def evJ (κ : Type) (n δ : ℕ) : Matrix (κ × Ω) ((κ × Fin n × Fin δ) × Ω) R := fun y z =>
  if y.1 = z.1.1 then ψ (.X false ^ (z.1.2.1 : ℕ) * .X true ^ (z.1.2.2 : ℕ)) y.2 z.2 else 0
def valueOnModule {M : FiniteLengthSystem.{0} R} {κ : Type} [Fintype κ] {n δ : ℕ} (y : M.Sub (κ × Fin n × Fin δ)) : M.Sub (κ × Ω) :=
  (PP.Sub.pi fun _ : Ω => y).map (evJ ψ κ n δ)
end
structure Idx (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K)) {O : Type} [CommRing O] (ρ : 𝓞 K →+* O) {M : FiniteLengthSystem.{0} O}
    (r : ∀ (ι : Type) [Fintype ι], mo.M.Sub ι →o M.Sub ι) : Prop where
  fin : Finite O
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 K)) x, (r ι x).map (θ.map ρ) ≤ r κ (x.map (up θ))
  idx : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix κ ι O) (u : Matrix (ι × B K) (ι × B K) ℤ) (x : mo.M.Sub ι), A.Word (mo.ε ι x) →
    (∀ c : ι × B K → ℤ, c ∈ Set.range u.mulVec ↔ ∀ k, ∑ z, c z • (a k z.1 * ρ (RingOfIntegers.basis K z.2)) = 0) →
    A.tau u ((mo.ε ι x).comap (intCastMatrix₂ ℚ u) : A.M.Sub _) ≤ Real.log (Nat.card O) * lg ((r ι x).map a : M.Sub κ)
def FreePointLengthStatement : Prop := ∀ (A : Arith) (dg : Degree A) (K : Type) [Field K] [NumberField K] (f : P2 K) (δ : ℕ), Crv f δ → ∃ C : ℕ,
  ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (r : ℕ → ℕ) (o : Pw io r) (j : ℕ) (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K)) (M : FiniteLengthSystem.{0} (o.O j))
    (rd : ∀ (ι : Type) [Fintype ι], mo.M.Sub ι →o M.Sub ι) (x : PadicFieldIntegerSubring (o.k j)) (Ω κ : Type) [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (ψ : P2 K →+* Matrix Ω Ω (o.O j)) (n t s ρ₀ : ℕ) (h ε : ℝ) (y : mo.M.Sub (κ × Fin n × Fin δ)), Idx mo (o.ρ₀ j) rd →
    OnF ψ f (o.ρ₀ j) (o.π j x) → MumfordTateTateForms.LG.Free x.1 s ρ₀ → A.Word (mo.ε _ y) →
    HeightForForm dg (mo.ε _ y) (EmbeddingNormSqForm K _) ≤ h * card ((κ × Fin n × Fin δ) × B K) → 0 ≤ h → C * (n + t + 1) ≤ s → (ρ₀ + C * n * t : ℝ) ≤ ε * r j →
    C * (h + 1 + Real.log (1 + card κ * card Ω * Real.log (Nat.card (o.O j)))) ≤ ε * t →
    card Ω * (lg y / (n * δ) - 4 * ε * card κ) ≤ lg (valueOnModule ψ (rd _ y))
def GeneralPointLengthStatement : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : P2 K) (δ : ℕ), Crv f δ → ∀ (M : FiniteLengthSystem.{0} K) (κ : Type) [Fintype κ] (n m : ℕ)
  (y : M.Sub (κ × Fin n × Fin δ)), ∀ ε > (0 : ℝ), ∃ E : Finset K, ∀ a ∉ E, ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (ψ : P2 K →+* Matrix Ω Ω K),
    card Ω ≤ m → OnF ψ f (algebraMap _ K) a → card Ω * (lg y / (n * δ) - ε) ≤ lg (valueOnModule ψ y)

end TranscendenceDegreeOne.E
