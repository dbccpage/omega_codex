import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def LogarithmMatrixZeroBlockBound (p : ℕ) [Fact p.Prime] : Prop := ∀ (lg : ℂ_[p] → ℂ_[p]) (d l u w : ℕ) (A : Matrix (Fin d) (Fin l) ℂ_[p]), IsPadicLogOnNormOne lg →
  (∀ i j, ‖A i j‖ = 1 ∧ IsAlgebraic ℚ (A i j)) → ∃ (a b : ℕ) (S : Matrix (Fin a) (Fin d) ℤ) (H : Matrix (Fin l) (Fin b) ℤ),
    LinearIndependent ℤ S.row ∧ LinearIndependent ℤ H.col ∧ S.map ((↑) : ℤ → ℂ_[p]) * A.map lg * H.map ((↑) : ℤ → ℂ_[p]) = 0 ∧
      u * (d - a) + w * (l - b) ≤ (u + w) * (A.map lg).rank
section
variable (K : Type) [CommRing K] {I : Type}
def wd (w : List I) : FreeAlgebra K I := (w.map (FreeAlgebra.ι K)).prod
def cf (w : List I) (a : FreeAlgebra K I) : K := (FreeAlgebra.basisFreeMonoid K I).repr a (FreeMonoid.ofList w)
def Lw (wt : I → ℕ) (m : ℕ) : Submodule K (FreeAlgebra K I) := Submodule.span K
  {a | ∃ (i : I) (w : List I), ((i :: w).map wt).sum = m ∧ a = (w.map (FreeAlgebra.ι K)).foldl (fun a b => a * b - b * a) (FreeAlgebra.ι K i)}
variable {K}
def FreeAlgebraDerivation (v : I → FreeAlgebra K I) : Module.End K (FreeAlgebra K I) := (Matrix.entryLinearMap K _ 0 1).comp
  (FreeAlgebra.lift K fun i => (!![FreeAlgebra.ι K i, v i; 0, FreeAlgebra.ι K i] : Matrix (Fin 2) (Fin 2) (FreeAlgebra K I))).toLinearMap
def SpecialDerivation (ψ : FreeAlgebra K (Fin 2)) : Module.End K (FreeAlgebra K (Fin 2)) := FreeAlgebraDerivation ![0, ⁅ψ, FreeAlgebra.ι K 1⁆]
variable (K)
def dq : Fin 2 → Module.End K (FreeAlgebra K (Fin 3)) :=
  ![FreeAlgebraDerivation ![⁅FreeAlgebra.ι K (0 : Fin 3), FreeAlgebra.ι K 2⁆, ⁅FreeAlgebra.ι K (0 : Fin 3), FreeAlgebra.ι K 1⁆, 0],
    FreeAlgebraDerivation ![⁅FreeAlgebra.ι K (1 : Fin 3), FreeAlgebra.ι K 0⁆, ⁅FreeAlgebra.ι K (1 : Fin 3), FreeAlgebra.ι K 2⁆, 0]]
def fl : FreeAlgebra K (Fin 3) →ₐ[K] FreeAlgebra K (Fin 2) := FreeAlgebra.lift K ![FreeAlgebra.ι K 0, FreeAlgebra.ι K 1, 0]
def ExtendableSpecialDerivations (m : ℕ) : Set (FreeAlgebra K (Fin 2)) := {ψ | ∃ α ∈ Lw K (fun _ : Fin 3 => 1) m, ∃ β ∈ Lw K (fun _ : Fin 3 => 1) m, ∃ γ ∈ Lw K (fun _ : Fin 3 => 1) m,
  ∃ Δ, Δ = FreeAlgebraDerivation ![⁅α, FreeAlgebra.ι K 0⁆, ⁅β, FreeAlgebra.ι K 1⁆, 0] ∧ fl K α = 0 ∧ fl K β = ψ ∧
    ⁅α, FreeAlgebra.ι K (0 : Fin 3)⁆ + ⁅β, FreeAlgebra.ι K (1 : Fin 3)⁆ = ⁅γ, FreeAlgebra.ι K (0 : Fin 3) + FreeAlgebra.ι K 1 + FreeAlgebra.ι K 2⁆ ∧
    ⁅Δ, dq K 0⁆ = 0 ∧ ⁅Δ, dq K 1⁆ = ⁅FreeAlgebra.lift K (dq K) ψ, dq K 1⁆}
def xy (m : ℕ) : List (Fin 2) := List.replicate (m - 1) 0 ++ [1]
def FreeOnOddDegreeGenerators : Prop := ∃ σ : ℕ → FreeAlgebra K (Fin 2), (∀ i, σ i ∈ ExtendableSpecialDerivations K (2 * i + 3) ∧ cf K (xy (2 * i + 3)) (σ i) = 1) ∧ ∀ m, 2 ≤ m →
  (∀ ψ ∈ ExtendableSpecialDerivations K m, ∃ L ∈ Lw K (fun i => 2 * i + 3) m, FreeAlgebra.lift K (fun i => SpecialDerivation (σ i)) L = SpecialDerivation ψ) ∧
    ∀ L ∈ Lw K (fun i => 2 * i + 3) m, FreeAlgebra.lift K (fun i => SpecialDerivation (σ i)) L = 0 → L = 0
end
section
variable {p : ℕ} [Fact p.Prime] {P Γ I : Type} [Group P] [TopologicalSpace P] [Group Γ] [TopologicalSpace Γ]
def IsWeightedWordExpansion (wt : I → ℕ) (la : Γ →* ℤ_[p]ˣ) (μ : List I → Γ → ℚ_[p]) : Prop := (∀ w, Continuous (μ w)) ∧ (∀ g, μ [] g = 1) ∧
  (∀ w g h, μ w (g * h) = ∑ i ∈ Finset.range (w.length + 1), μ (w.take i) g * (((la g : ℤ_[p]) : ℚ_[p]) ^ ((w.drop i).map wt).sum * μ (w.drop i) h)) ∧
  ∀ (a b : ℕ) (u : Fin (a + b) → I) g, μ (List.ofFn fun i => u (Fin.castAdd b i)) g * μ (List.ofFn fun i => u (Fin.natAdd a i)) g =
    ∑ π : Equiv.Perm (Fin (a + b)) with (∀ i i' : Fin (a + b), i < i' → (i'.1 < a ∨ a ≤ i.1) → π i < π i'), μ (List.ofFn (u ∘ π.symm)) g
def IsExponentialMagnusExpansion [DecidableEq I] (x : I → P) (μ : List I → P → ℚ_[p]) : Prop := IsWeightedWordExpansion (fun _ => 0) 1 μ ∧
  (∀ i w, μ w (x i) = if w = List.replicate w.length i then (w.length.factorial : ℚ_[p])⁻¹ else 0) ∧ ∀ g, (∀ w, w ≠ [] → μ w g = 0) → g = 1
variable (A : FreePair₂ p P) (μ : List (Fin 2) → P → ℚ_[p])
def IsNormalisedAutomorphismFamily (r : Γ →* MulAut P × ℤ_[p]ˣ) (f : Γ → P) : Prop := Continuous f ∧ (Continuous fun g => (r g).2) ∧ (∀ g, A.IsNormalisedAutomorphism (r g) (f g)) ∧
  ∀ g m, (r g).2 = 1 → 2 ≤ m → (∀ w, w ≠ [] → w.length < m → μ w (f g) = 0) → ∑ w : Fin m → Fin 2, μ (List.ofFn w) (f g) • wd ℚ_[p] (List.ofFn w) ∈ ExtendableSpecialDerivations ℚ_[p] m
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def OddWeightCharactersNonzero (κ : ℕ → (Ω ≃ₐ[ℚ] Ω) → ℚ_[p]) : Prop := (∃ i₀, ∀ i ≥ i₀, ∃ g, cy p ℚ Ω g = 1 ∧ κ i g ≠ 0) ∧ ∀ i i', p - 1 ∣ 2 * i + 2 → p - 1 ∣ 2 * i' + 2 →
  (∃ g, cy p ℚ Ω g = 1 ∧ κ i g ≠ 0) ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ g, cy p ℚ Ω g = 1 →
    ∃ d, d • w = w ∧ cy p ℚ Ω d = 1 ∧ κ i d = κ i g ∧ κ i' d = κ i' g
end
def FreeGroupMagnusExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (x : Fin n → P), (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ u : Fin n → D, ∃! t : P →* D, IsLocallyConstant t ∧ ∀ i, t (x i) = u i) →
  ∃ μ : List (Fin n) → P → ℚ_[p], IsExponentialMagnusExpansion x μ ∧ ∀ g m, 0 < m → (∀ w, w ≠ [] → w.length < m → μ w g = 0) →
    ∑ w : Fin m → Fin n, μ (List.ofFn w) g • wd ℚ_[p] (List.ofFn w) ∈ Lw ℚ_[p] (fun _ => 1) m
def FreenessFromOddDegreeElements : Prop := (∀ i, ∃ (K : Type) (_ : Field K) (_ : CharZero K), ∃ ψ ∈ ExtendableSpecialDerivations K (2 * i + 3), cf K (xy (2 * i + 3)) ψ ≠ 0) →
  ∀ (K : Type) [Field K] [CharZero K], FreeOnOddDegreeGenerators K
def FX : Prop := ∀ (p : ℕ) [Fact p.Prime] (P Γ : Type) [Group P] [TopologicalSpace P] [Pf P] [Group Γ] [TopologicalSpace Γ] [Pf Γ] (A : FreePair₂ p P) (μ : List (Fin 2) → P → ℚ_[p])
  (r : Γ →* MulAut P × ℤ_[p]ˣ) (f : Γ → P), p ≠ 2 → IsExponentialMagnusExpansion ![A.x (ofAdd 1), A.y (ofAdd 1)] μ → IsNormalisedAutomorphismFamily A μ r f → (Function.Surjective fun g => (r g).2) →
  (∀ g m, (r g).2 = 1 → 2 ≤ m → ∃ ψ ∈ ExtendableSpecialDerivations ℚ_[p] m, cf ℚ_[p] (xy m) ψ = μ (xy m) (f g)) ∧ (FreeOnOddDegreeGenerators ℚ_[p] → ∃ ν : List ℕ → Γ → ℚ_[p],
    IsWeightedWordExpansion (fun i => 2 * i + 3) ((MonoidHom.snd _ _).comp r) ν ∧ ∀ g i, (r g).2 = 1 → ν [i] g = μ (xy (2 * i + 3)) (f g))
def ExponentsAgree : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] (la : Γ →* ℤ_[p]ˣ) (ν : List ℕ → Γ → ℚ_[p])
  (ρ₀ : (Ω ≃ₐ[ℚ] Ω) →* Γ) (V : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ : V →* Γ) (θ : Ideal (𝓞 Ω) → Γ) (w₀ : Ideal (𝓞 Ω)), p ≠ 2 → LogarithmMatrixZeroBlockBound p → Continuous la → IsWeightedWordExpansion (fun i => 2 * i + 3) la ν →
  Continuous ρ₀ → Continuous ρ → la.comp ρ₀ = cy p ℚ Ω → (OddWeightCharactersNonzero fun i g => ν [i] (ρ₀ g)) →
  (∃ V' : Subgroup (Ω ≃ₐ[ℚ] Ω), IsOpen (V' : Set (Ω ≃ₐ[ℚ] Ω)) ∧ V' ≤ V ∧ ∀ g : V, g.1 ∈ V' → la (ρ g) = cy p ℚ Ω g) → w₀.IsMaximal → (p : 𝓞 Ω) ∈ w₀ → θ w₀ = 1 →
  (∀ (g : V) (w : Ideal (𝓞 Ω)), w.IsMaximal → (p : 𝓞 Ω) ∈ w → θ (g.1 • w) = ρ g * θ w * (ρ₀ g)⁻¹) →
  (∀ g : (Ω ≃ₐ[ℚ] Ω), (∃ η, ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → la (θ (g • w)) = η * la (θ w)) → g ∈ V) →
  ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → la (θ w) = 1
end ProPGrothendieck.KummerCharacters₂
