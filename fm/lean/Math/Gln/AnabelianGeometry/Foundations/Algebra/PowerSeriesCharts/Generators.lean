import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

abbrev MarkedGeneratorIndex (a d s : ℕ) : Type := Fin a ⊕ Fin d ⊕ (Fin s × Bool)

def fa {a d s : ℕ} (i : Fin a) : MarkedGeneratorIndex a d s := Sum.inl i
def ci {a d s : ℕ} (i : Fin d) : MarkedGeneratorIndex a d s := Sum.inr (Sum.inl i)
def ph {a d s : ℕ} (v : Fin s) : MarkedGeneratorIndex a d s := Sum.inr (Sum.inr (v, true))
def ta {a d s : ℕ} (v : Fin s) : MarkedGeneratorIndex a d s := Sum.inr (Sum.inr (v, false))

abbrev M2 (R : Type) [CommRing R] : Type := Matrix (Fin 2) (Fin 2) R
abbrev PS (σ R : Type) [CommRing R] : Type := MvPowerSeries σ R
abbrev Z2 : Type := ZMod 2

abbrev R0 (O : Type) [CommRing O] (a d s : ℕ) : Type := PS (MarkedGeneratorIndex a d s × Fin 2 × Fin 2) O

def IsCompleteUnramifiedTwoAdicDVR (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  maximalIdeal O = Ideal.span {2} ∧ (2 : O) ≠ 0 ∧ IsAdicComplete (maximalIdeal O) O ∧
    IsAlgClosed (ResidueField O)

def IsModTwoMarking {ι Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : ι → Φ) (e : Φ → ι → Z2)
    (q : Φ → ι → ι → Z2) : Prop :=
  IsLocallyConstant e ∧ IsLocallyConstant q ∧ (∀ i, e (x i) = Pi.single i 1 ∧ q (x i) = 0) ∧
    ∀ f g, e (f * g) = e f + e g ∧ ∀ i j, q (f * g) i j = q f i j + q g i j + e f i * e g j

def Un {Φ R : Type} [Group Φ] [TopologicalSpace Φ] [CommRing R] [IsLocalRing R]
    (ρ : Φ →* GL (Fin 2) R) : Prop :=
  ∀ n : ℕ, IsOpen {f : Φ | ∀ i j, ((ρ f : M2 R) - 1) i j ∈ maximalIdeal R ^ n}

def LR {a d s y : ℕ} {Φ : Type} (k : Type) [Field k] (e : Φ → MarkedGeneratorIndex a d s → Z2)
    (q : Φ → MarkedGeneratorIndex a d s → MarkedGeneratorIndex a d s → Z2) (r : Fin y → Φ) (I : Finset (Fin d)) (ν : ℕ) : Prop :=
  let ε : (Fin y → k) → MarkedGeneratorIndex a d s → k := fun μ i => ∑ j, μ j * ((e (r j) i).val : k)
  let Q : (Fin y → k) → Fin d → Fin d → k := fun μ m i => ∑ j, μ j * ((q (r j) (ci m) (ci i)).val : k)
  ∀ μ : Fin y → k, μ ≠ 0 → (∀ i, ε μ (fa i) = 0) →
    (ν ≤ #{i ∈ I | ε μ (ci i) ≠ 0} ∧ ν ≤ #{i ∈ Iᶜ | ε μ (ci i) ≠ 0}) ∨
      (∀ i, ε μ (ci i) = 0) ∧ ν ≤ (Matrix.of fun (m : I) (i : ↥Iᶜ) => Q μ m i).rank

def GeneratorMatrixConditions {a d s : ℕ} {R : Type} [CommRing R] (χ : Fin a → R) (N : Fin s → ℕ) (A : MarkedGeneratorIndex a d s → M2 R) :
    Prop :=
  (∀ i, (A (fa i)).det = χ i) ∧
    (∀ i, ∃ (g : GL (Fin 2) R) (b : R),
      A (ci i) = (g : M2 R) * !![-1, 0; b, 1] * ((g⁻¹ : GL (Fin 2) R) : M2 R)) ∧
    ∀ v, ∃ (g : GL (Fin 2) R) (b b' : R),
      A (ph v) = (g : M2 R) * !![1, 0; b, (N v : R)] * ((g⁻¹ : GL (Fin 2) R) : M2 R) ∧
        A (ta v) = (g : M2 R) * !![1, 0; b', 1] * ((g⁻¹ : GL (Fin 2) R) : M2 R)

def ForallMarkedProTwoPresentation (X : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a d s y ν : ℕ)
    (Φ : Type) [Group Φ] [TopologicalSpace Φ], (MarkedGeneratorIndex a d s → Φ) → (Φ → MarkedGeneratorIndex a d s → Z2) →
    (Φ → MarkedGeneratorIndex a d s → MarkedGeneratorIndex a d s → Z2) → (Fin y → Φ) → Finset (Fin d) → (Fin a → O) → (Fin s → ℕ) →
    (Φ →* GL (Fin 2) (R0 O a d s)) → Prop) : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
    ∀ (a d s y ν : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : MarkedGeneratorIndex a d s → Φ)
      (e : Φ → MarkedGeneratorIndex a d s → Z2) (q : Φ → MarkedGeneratorIndex a d s → MarkedGeneratorIndex a d s → Z2) (r : Fin y → Φ)
      (I : Finset (Fin d)) (χ : Fin a → O) (N : Fin s → ℕ),
      IsPresented 2 Φ x ∅ → IsModTwoMarking x e q → (∀ i, χ i - 1 ∈ maximalIdeal O) → (∀ v, Odd (N v)) →
      (∃ η : Φ →* Oˣ, (∀ n : ℕ, IsOpen {f : Φ | ((η f : O) - 1) ∈ maximalIdeal O ^ n}) ∧
        (∀ i, (η (x (fa i)) : O) = χ i) ∧ (∀ i, (η (x (ci i)) : O) = -1) ∧
        (∀ v, (η (x (ph v)) : O) = (N v : O)) ∧ (∀ v, (η (x (ta v)) : O) = 1) ∧
        ∀ j, η (r j) = 1) →
      LR (ResidueField O) e q r I ν → 40 * (y + 1) ≤ ν →
      ∀ ρ : Φ →* GL (Fin 2) (R0 O a d s), Un ρ →
        (∀ i, (ρ (x i) : M2 (R0 O a d s)) = 1 + Matrix.of fun j l => MvPowerSeries.X (i, j, l)) →
        X O a d s y ν Φ x e q r I χ N ρ

def IR : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s y _ Φ _ _ x _ _ r _ χ N ρ =>
  ∃ P : Ideal (R0 O a d s), P.IsPrime ∧ (∀ j i l, ((ρ (r j) : M2 (R0 O a d s)) - 1) i l ∈ P) ∧
    (∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra O S) (ξ : R0 O a d s →ₐ[O] S),
      RingHom.ker ξ = P ∧
        GeneratorMatrixConditions (fun i => algebraMap O S (χ i)) N (fun i => (ρ (x i) : M2 (R0 O a d s)).map ξ)) ∧
    ringKrullDim (R0 O a d s ⧸ P) + ((3 * y : ℕ) : WithBot ℕ∞) ≤
      ((1 + 3 * a + 2 * d + 3 * s : ℕ) : WithBot ℕ∞) ∧
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
      [Module.Finite O O'] [CharZero O'] (ξ : R0 O a d s →ₐ[O] O'),
      GeneratorMatrixConditions (fun i => algebraMap O O' (χ i)) N (fun i => (ρ (x i) : M2 (R0 O a d s)).map ξ) →
      (∀ j, (ρ (r j) : M2 (R0 O a d s)).map ξ = 1) → P ≤ RingHom.ker ξ

def MarkingAndUniversalMatrices : Prop :=
  (∀ (a d s : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : MarkedGeneratorIndex a d s → Φ),
    IsPresented 2 Φ x ∅ →
      (∃ (e : Φ → MarkedGeneratorIndex a d s → Z2) (q : Φ → MarkedGeneratorIndex a d s → MarkedGeneratorIndex a d s → Z2), IsModTwoMarking x e q) ∧
      ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
        ∃ ρ : Φ →* GL (Fin 2) (R0 O a d s), Un ρ ∧
          ∀ i, (ρ (x i) : M2 (R0 O a d s)) = 1 + Matrix.of fun j l => MvPowerSeries.X (i, j, l)) ∧
  ∀ (k : Type) [Field k] (ν : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ]
    (x : MarkedGeneratorIndex 0 (2 * ν) 0 → Φ) (e : Φ → MarkedGeneratorIndex 0 (2 * ν) 0 → Z2) (q : Φ → MarkedGeneratorIndex 0 (2 * ν) 0 → MarkedGeneratorIndex 0 (2 * ν) 0 → Z2),
    IsPresented 2 Φ x ∅ → IsModTwoMarking x e q →
      LR k e q (fun _ : Fin 1 => (List.ofFn fun i : Fin ν =>
          ⁅x (ci ⟨i, by omega⟩), x (ci ⟨ν + i, by omega⟩)⁆).prod)
        {i : Fin (2 * ν) | (i : ℕ) < ν} ν

end MarkedProTwoPresentation
end G
end PadicSections
