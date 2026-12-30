import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.WedgeKernel
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
section
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]
def ProjectionOrDualFactor (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) (w : ℤ)
    (a : H → Tor l (ι → ℤ_[l]) → Matrix (J g) (J g) (Kb l)) (v v' : H → Tor l (ι → ℤ_[l]) → Kb l) : Prop :=
  IsStableCosetProjection D H r φ ψ ∧ Function.Injective φ ∧ IsMatrixCocycle₃ r (fun γ s => (v γ s)⁻¹ • k2 (a γ s)) ∧
  (∀ γ s, v γ s ≠ 0 ∧ a γ s *ᵥ ct (pb φ ψ (Kal.tw (r γ) s)) = v γ s • ct (pb φ ψ s) ∧ dd (pb φ ψ s) ᵥ* a γ s = v' γ s • dd (pb φ ψ (Kal.tw (r γ) s))) ∧
  (∀ γ : H, D.π γ = 1 → ∀ (s : Tor l (ι → ℤ_[l])) (j : J g), dd (pb φ ψ s) j ≠ 0 → dn2 j (dd (pb φ ψ s)) * a γ s * up2 j (dd (pb φ ψ s)) = 1) ∧
  ∀ (γ : H) (p n : ℕ) (s : Tor l (ι → ℤ_[l])), D.Fr (D.π γ) p → 1 ≤ n → Kal.tw (r (γ ^ n)) s = s → (pb φ ψ s = 1 → RootsHaveWeilWeight ((v (γ ^ n) s)⁻¹ • k2 (a (γ ^ n) s)).charpoly p ((n : ℤ) * (w - 1))) ∧
    ∀ j : J g, dd (pb φ ψ s) j ≠ 0 → RootsHaveWeilWeight (dn2 j (dd (pb φ ψ s)) * a (γ ^ n) s * up2 j (dd (pb φ ψ s))).charpoly p ((n : ℤ) * w)
def IsChartActionMatrix {H : Type} [Group H] (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) (j : J g) (a : H → Tor l (ι → ℤ_[l]) → Matrix (J g) (J g) (Kb l))
    (A : H → Matrix (I0 j.1) (I0 j.1) (BoundedTorsionFunctionField l ι)) : Prop := ∀ γ s, dd (pb φ ψ s) j ≠ 0 → dd (pb φ ψ (Kal.tw (r γ) s)) j ≠ 0 → ∀ x y,
  Red s (A γ x y) ((dn2 j (dd (pb φ ψ s)) * a γ s * up2 j (dd (pb φ ψ (Kal.tw (r γ) s)))) x y)
def LeadingVectorsAlong {I : Type} (S : Set (I → BoundedTorsionFunctionField l ι)) (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]) : Set (I → Kb l) :=
  {x | ∃ (n k : ℕ) (c : Fin n → PowerSeries (Kb l)) (m : Fin n → I → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])), (∀ a, (fun i => algebraMap _ (BoundedTorsionFunctionField l ι) (m a i)) ∈ S) ∧
    ∀ i, PowerSeries.X ^ (k + 1) ∣ ∑ a, c a * cf (m a i).1 s e - PowerSeries.X ^ k * PowerSeries.C (x i)}
def ChartsRegularAlong {m : ℕ} (φ : Fin m → T0 l g →+ (ι → ℤ_[l])) (ψ : Fin m → Tor l (T0 l g)) (j : Fin m → J g) (φ₀ : T0 l g →+ (ι → ℤ_[l])) (j₀ : J g) (s : Tor l (ι → ℤ_[l]))
    (e : (ι → ℤ_[l]) →+ ℤ_[l]) : Prop := Function.Injective φ₀ ∧ e (φ₀ (Pi.single j₀ 1)) ≠ 0 ∧ ∀ i, dd (pb (φ i) (ψ i) s) (j i) ≠ 0 ∨ pb (φ i) (ψ i) s = 1 ∧ j i = j₀ ∧ ∃ a : ℤ_[l], ∀ y, φ i y = a • φ₀ y
open Classical in
def Out1 {m : ℕ} (φ : Fin m → T0 l g →+ (ι → ℤ_[l])) (ψ : Fin m → Tor l (T0 l g)) (j : Fin m → J g) (ε : Fin m → Bool) (S : Set ((∀ i, I0 (j i).1) → BoundedTorsionFunctionField l ι)) (n : ℕ)
    (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]) : Prop := ∃ S₀ : Submodule (Kb l) ((∀ i, I0 (j i).1) → Kb l), (S₀ : Set _) = LeadingVectorsAlong S s e ∧ Module.finrank (Kb l) S₀ = n ∧
  ∀ w : J g → Kb l, ∀ x ∈ S₀, tD ε (fun i => if pb (φ i) (ψ i) s = 1 then RankOneOuterSquareMatrix fun y : I0 (j i).1 => w y.1 else 0) *ᵥ x ∈ S₀
end
def OuterActionFactorFirst : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)), IsStableCosetProjection D H r φ ψ → Function.Injective φ →
  ProjectionOrDualFactor D H r φ ψ 1 (fun γ s => D.a γ (pb φ ψ s)) (fun γ s => D.v γ (pb φ ψ s)) (fun _ _ => 1) ∧ ∃ a : H → Tor l (ι → ℤ_[l]) → Matrix (J g) (J g) (Kb l), ProjectionOrDualFactor D H r φ ψ (-1) a (fun _ _ => 1) (fun γ s => (D.v γ (pb φ ψ s))⁻¹) ∧
    ∀ (γ : H) (s : Tor l (ι → ℤ_[l])) (x y : J g → Kb l), cJ (a γ s *ᵥ x) ⬝ᵥ D.a γ (pb φ ψ s) *ᵥ y = cJ x ⬝ᵥ y
def OuterActionFactorSecond : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) (τ : H →* RingAut (BoundedTorsionFunctionField l ι)) (j : J g), IsStableCosetProjection D H r φ ψ → Function.Injective φ → Tau r τ →
  ∃ A : H → Matrix (I0 j.1) (I0 j.1) (BoundedTorsionFunctionField l ι), IsChartActionMatrix r φ ψ j (fun (γ : H) s => D.a γ (pb φ ψ s)) A ∧ A 1 = 1 ∧ ∀ γ δ, A (γ * δ) = A γ * (A δ).map (τ γ)
def OuterActionLeadingFactor : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (m : ℕ) (φ : Fin m → T0 l g →+ (ι → ℤ_[l])) (ψ : Fin m → Tor l (T0 l g)) (w : Fin m → ℤ)
    (a : Fin m → H → Tor l (ι → ℤ_[l]) → Matrix (J g) (J g) (Kb l)) (v v' : Fin m → H → Tor l (ι → ℤ_[l]) → Kb l) (j : Fin m → J g) (τ : H →* RingAut (BoundedTorsionFunctionField l ι)) (A : ∀ i, H → Matrix (I0 (j i).1) (I0 (j i).1) (BoundedTorsionFunctionField l ι)), Tau r τ → 1 ≤ m →
  (∀ i, ProjectionOrDualFactor D H r (φ i) (ψ i) (w i) (a i) (v i) (v' i) ∧ IsChartActionMatrix r (φ i) (ψ i) (j i) (a i) (A i)) → ∀ S : Submodule (BoundedTorsionFunctionField l ι) ((∀ i, I0 (j i).1) → BoundedTorsionFunctionField l ι),
  (∀ γ, ∀ y ∈ S, kr (fun i => A i γ) *ᵥ (τ γ ∘ y) ∈ S) → ∀ (φ₀ : T0 l g →+ (ι → ℤ_[l])) (j₀ : J g) (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]), ChartsRegularAlong φ ψ j φ₀ j₀ s e → Out1 φ ψ j (fun _ => true) (S : Set _) (Module.finrank (BoundedTorsionFunctionField l ι) S) s e
def FirstAuxiliaryTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (m : ℕ) (φ : Fin m → T0 l g →+ (ι → ℤ_[l])) (ψ : Fin m → Tor l (T0 l g)) (ε : Fin m → Bool)
    (j : Fin m → J g) (τ : H →* RingAut (BoundedTorsionFunctionField l ι)) (A : ∀ i, H → Matrix (I0 (j i).1) (I0 (j i).1) (BoundedTorsionFunctionField l ι)), Tau r τ → 1 ≤ m →
  (∀ i, IsStableCosetProjection D H r (φ i) (ψ i) ∧ Function.Injective (φ i) ∧ IsChartActionMatrix r (φ i) (ψ i) (j i) (fun (γ : H) s => D.a γ (pb (φ i) (ψ i) s)) (A i)) → ∀ S : Submodule (BoundedTorsionFunctionField l ι) ((∀ i, I0 (j i).1) → BoundedTorsionFunctionField l ι),
  (∀ γ, ∀ y ∈ S, tM ε (fun i => A i γ) *ᵥ (τ γ ∘ y) ∈ S) → ∀ (φ₀ : T0 l g →+ (ι → ℤ_[l])) (j₀ : J g) (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]), ChartsRegularAlong φ ψ j φ₀ j₀ s e → Out1 φ ψ j ε (S : Set _) (Module.finrank (BoundedTorsionFunctionField l ι) S) s e
def DegreeDvdOfChartFactors : Prop := ChartMatrixIdentities → OuterActionFactorFirst → OuterActionLeadingFactor → FirstAuxiliaryTheorem
end OuterAction₂
end G
end PadicSections
