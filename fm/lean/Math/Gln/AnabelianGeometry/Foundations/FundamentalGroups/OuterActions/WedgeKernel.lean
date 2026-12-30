import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Charts
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
def IsWedgeWithKernelVector {k : Type} [Field k] {g : ℕ} (d : J g → k) (Z : J g × J g → k) : Prop := (∀ a b, Z (a, b) = -Z (b, a)) ∧
  (∀ a b c, cJ d a * Z (b, c) + cJ d b * Z (c, a) + cJ d c * Z (a, b) = 0) ∧ ∀ b, ∑ a, d a * Z (a, b) = 0
def WedgeEmbeddingMatrix {k : Type} [Field k] {g : ℕ} (j : J g) (d : J g → k) : Matrix (J g × J g) (I0 j.1) k := fun p x => cJ d p.1 * up2 j d p.2 x - up2 j d p.1 x * cJ d p.2
def kr {k K : Type} [Field k] [Fintype K] {n n' : K → Type} (A : ∀ i, Matrix (n i) (n' i) k) : Matrix (∀ i, n i) (∀ i, n' i) k := fun x y => ∏ i, A i (x i) (y i)
def k2 {k n : Type} [Field k] (a : Matrix n n k) : Matrix (n × n) (n × n) k := fun p q => a p.1 q.1 * a p.2 q.2
def WedgeKernelDescription : Prop := ∀ (k : Type) [Field k] [CharZero k] (g : ℕ) (j : J g) (d : J g → k), d j ≠ 0 → (∀ Z, IsWedgeWithKernelVector d Z ↔ ∃ w, Z = WedgeEmbeddingMatrix j d *ᵥ w) ∧ (∃ L : Matrix (I0 j.1) (J g × J g) k, L * WedgeEmbeddingMatrix j d = 1) ∧
  ∀ (j' : J g) (d' : J g → k) (a : Matrix (J g) (J g) k) (v v' : k), d' j' ≠ 0 → a *ᵥ cJ d' = v • cJ d → d ᵥ* a = v' • d' → k2 a * WedgeEmbeddingMatrix j' d' = v • (WedgeEmbeddingMatrix j d * (dn2 j d * a * up2 j' d'))
def TensorImageSlotwise : Prop := ∀ (k K : Type) [Field k] [Fintype K] [DecidableEq K] (n n' : K → Type) [∀ i, Fintype (n i)] [∀ i, Fintype (n' i)] [∀ i, DecidableEq (n' i)],
  (∀ (E : ∀ i, Matrix (n i) (n' i) k) (y : (∀ i, n i) → k), (∃ w, y = kr E *ᵥ w) ↔ ∀ i x, ∃ w, (fun a => y (Function.update x i a)) = E i *ᵥ w) ∧
  (IsAlgClosed k → ∀ (A : ∀ i, Matrix (n' i) (n' i) k) (w : (∀ i, n' i) → k) (z : k), w ≠ 0 → kr A *ᵥ w = z • w → ∃ x : K → k, (∀ i, (A i).charpoly.IsRoot (x i)) ∧ z = ∏ i, x i)
def AuxiliaryStatementTwelve : Prop := ∀ (k ι K : Type) [Field k] [CharZero k] [Fintype ι] [Fintype K] [DecidableEq K] (g n : ℕ) (q : K → (ι → k) →ₗ[k] (J g → k)) (F : (K → J g × J g) → MvPolynomial ι k),
  (∀ κ, Function.Surjective (q κ)) → (∀ x, (F x).totalDegree ≤ n) → (∀ e κ x, IsWedgeWithKernelVector (q κ e) fun p => MvPolynomial.eval e (F (Function.update x κ p))) →
  (F ≠ 0 → Fintype.card K ≤ n) ∧ (n = Fintype.card K → ∀ q₀ : (ι → k) →ₗ[k] (J g → k), Function.Surjective q₀ → (∀ κ, ∃ a : k, q κ = a • q₀) → ∀ e, q₀ e ≠ 0 →
    ((∀ x, MvPolynomial.eval e (F x) = 0) → F = 0) ∧ ∀ (w : J g → k) (c : k), q₀ e ⬝ᵥ w = 0 →
      kr (fun _ : K => k2 (1 + c • vecMulVec w (cJ w))) *ᵥ (fun x => MvPolynomial.eval e (F x)) = fun x => MvPolynomial.eval e (F x))
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsMatrixCocycle₃ {H I : Type} [Group H] [TopologicalSpace H] [Fintype I] [DecidableEq I] (r : H →* Matrix ι ι ℤ_[l]) (B : H → Tor l (ι → ℤ_[l]) → Matrix I I (Kb l)) : Prop :=
  (∀ γ a b, (fun s => B γ s a b) ∈ BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) ∧ (∀ s, B 1 s = 1) ∧ (∀ γ δ s, B (γ * δ) s = B γ s * B δ (Kal.tw (r γ) s)) ∧
  ∀ s, (Continuous fun γ => B γ s) ∧ ∃ L : IntermediateField ℚ_[l] (Kb l), FiniteDimensional ℚ_[l] L ∧ ∀ γ a b, B γ s a b ∈ L
def PrimitiveMinorsCocycle : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι H I : Type) [Fintype ι] [DecidableEq ι] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Fintype I] [DecidableEq I]
    (r : H →* Matrix ι ι ℤ_[l]) (B : H → Tor l (ι → ℤ_[l]) → Matrix I I (Kb l)) (S : Submodule (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (I → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))) (n : ℕ), Continuous r → IsMatrixCocycle₃ r B →
  (∀ (f : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) m, f ≠ 0 → f • m ∈ S → m ∈ S) → (∀ γ, ∀ m ∈ S, ∀ m' : I → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), (∀ s, (fun i => (m' i).1 s) = B γ s *ᵥ fun i => (m i).1 (Kal.tw (r γ) s)) → m' ∈ S) →
  Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S = n → 1 ≤ n → ∃ (σ : (Fin n → I) → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (u : H → (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))ˣ), σ ≠ 0 ∧ IsSparseTorsionSet 2 {s | ∀ K, (σ K).1 s = 0} ∧
    (∀ m, m ∈ S ↔ SatisfiesMinorRelations σ m) ∧ (∀ K j, (fun i => σ (Function.update K j i)) ∈ S) ∧ IsMatrixCocycle₃ r (fun γ s => (of fun _ _ : Unit => (u γ).1.1 s)) ∧
    ∀ γ s, kr (fun _ : Fin n => B γ s) *ᵥ (fun K => (σ K).1 (Kal.tw (r γ) s)) = (u γ).1.1 s • fun K => (σ K).1 s
end OuterAction₂
end G
end PadicSections
