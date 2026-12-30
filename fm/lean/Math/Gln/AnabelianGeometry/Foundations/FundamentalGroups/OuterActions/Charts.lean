import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
def up2 {k : Type} [Field k] {g : ℕ} (j : J g) (d : J g → k) : Matrix (J g) (I0 j.1) k := fun i x => if i = j then -d x.1 / d j else if i = x.1 then 1 else 0
def dn2 {k : Type} [Field k] {g : ℕ} (j : J g) (d : J g → k) : Matrix (I0 j.1) (J g) k := fun x i => if i = (j.1, !j.2) then -cJ d x.1 / cJ d i else if i = x.1 then 1 else 0
def cI {k : Type} [Field k] {g : ℕ} {i₀ : Fin g} (w : I0 i₀ → k) (x : I0 i₀) : k := if x.1.2 then -w ⟨(x.1.1, false), x.2⟩ else w ⟨(x.1.1, true), x.2⟩
def RankOneOuterSquareMatrix {k : Type} [Field k] {g : ℕ} {i₀ : Fin g} (w : I0 i₀ → k) : Matrix (I0 i₀) (I0 i₀) k := vecMulVec w (cI w)
def ChartMatrixIdentities : Prop := ∀ (k : Type) [Field k] (g : ℕ) (j : J g) (d : J g → k), d j ≠ 0 → dn2 j d * up2 j d = 1 ∧ d ᵥ* up2 j d = 0 ∧ dn2 j d *ᵥ cJ d = 0 ∧
  (∀ m : J g → k, d ⬝ᵥ m = 0 → ∃ x : k, up2 j d *ᵥ (dn2 j d *ᵥ m) = m + x • cJ d) ∧ (∀ w : I0 j.1 → k, cJ (up2 j d *ᵥ w) ᵥ* up2 j d = cI w) ∧
  ∀ (a : Matrix (J g) (J g) k) (v : k), a *ᵥ cJ d = v • cJ d → d ᵥ* a = d → a.trace = v + 1 + (dn2 j d * a * up2 j d).trace
def tM {k : Type} [Field k] {m : ℕ} {n : Fin m → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (ε : Fin m → Bool) (A : ∀ i, Matrix (n i) (n i) k) :
    Matrix (∀ i, n i) (∀ i, n i) k := fun x y => ∏ i, (if ε i then A i else (A i)⁻¹ᵀ) (x i) (y i)
def tD {k : Type} [Field k] {m : ℕ} {n : Fin m → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (ε : Fin m → Bool) (N : ∀ i, Matrix (n i) (n i) k) :
    Matrix (∀ i, n i) (∀ i, n i) k := fun x y => ∑ i, if ∀ i', i' ≠ i → x i' = y i' then (if ε i then N i else -(N i)ᵀ) (x i) (y i) else 0
def SymplecticCommutantProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] (g : ℕ) (i₀ : Fin g), 3 ≤ g → (∀ Z : Matrix (I0 i₀) (I0 i₀) k, (∀ w, RankOneOuterSquareMatrix w * Z = Z * RankOneOuterSquareMatrix w) → ∃ c : k, Z = c • 1) ∧
  ∀ L : Submodule k (Matrix (I0 i₀) (I0 i₀) k), (∀ w, ∀ Z ∈ L, RankOneOuterSquareMatrix w * Z - Z * RankOneOuterSquareMatrix w ∈ L) → ((∀ Z ∈ L, ∀ Z' ∈ L, Z * Z' ∈ L) → (∃ Z ∈ L, ∀ c : k, Z ≠ c • 1) → L = ⊤) ∧
    ∀ N ∈ L, (∀ w, cI w ⬝ᵥ N *ᵥ w = 0) → (∀ c : k, N ≠ c • 1) → (∀ w, RankOneOuterSquareMatrix w ∈ Submodule.span k {Y | ∃ Z ∈ L, ∃ Z' ∈ L, Y = Z * Z' - Z' * Z}) ∧
      ((∀ Z ∈ L, ∀ Z' ∈ L, Z * Z' - Z' * Z ∈ L) → ∀ Z : Matrix (I0 i₀) (I0 i₀) k, Z.trace = 0 → Z ∈ L)
def AdGeneratesEndSl : Prop := ∀ (k n : Type) [Field k] [CharZero k] [Fintype n] [DecidableEq n] (Φ : Module.End k (Matrix n n k)), Φ 1 = 0 → (∀ Z, (Φ Z).trace = 0) →
  Φ ∈ Algebra.adjoin k (Set.range fun Z : Matrix n n k => (LinearMap.mulLeft k Z - LinearMap.mulRight k Z : Module.End k (Matrix n n k)))
def AuxiliaryStatementTwentySeven : Prop := ∀ (k Γ I : Type) [Field k] [Group Γ] [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (R : ∀ i, Representation k Γ (V i)), (∀ i, Submodule.span k (Set.range (R i)) = ⊤ ∧ Module.finrank k (V i) ≠ 1) →
  (∀ i j, (∀ γ, LinearMap.trace k _ (R i γ) = LinearMap.trace k _ (R j γ)) → i = j) → ∀ Φ : ∀ i, Module.End k (V i),
    ∃ r : Γ →₀ k, (r.sum fun _ c => c) = 0 ∧ ∀ i, (r.sum fun γ c => c • R i γ) = Φ i
def MapOfEqualTraces : Prop := ∀ (k Γ V V' : Type) [Field k] [Group Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (R : Representation k Γ V) (R' : Representation k Γ V'), Submodule.span k (Set.range R) = ⊤ → Submodule.span k (Set.range R') = ⊤ →
  (∀ γ, LinearMap.trace k _ (R γ) = LinearMap.trace k _ (R' γ)) → ∃ η : V ≃ₗ[k] V', ∀ θ : V →ₗ[k] V', (∀ γ x, θ (R γ x) = R' γ (θ x)) ↔ ∃ c : k, θ = c • η.toLinearMap
end OuterAction₂
end G
end PadicSections
