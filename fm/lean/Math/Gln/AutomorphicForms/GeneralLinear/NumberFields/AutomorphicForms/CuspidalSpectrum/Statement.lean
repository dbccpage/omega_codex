import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Statement
open NumberField NumberField.InfinitePlace.Completion Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

section
variable {Γ H ι : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Γ →* H ≃ₗᵢ[ℂ] H)
def IsSubrep (W : Submodule ℂ H) : Prop := IsClosed (W : Set H) ∧ ∀ g, ∀ ξ ∈ W, U g ξ ∈ W
def IsIrrep (W : Submodule ℂ H) : Prop := IsSubrep U W ∧ W ≠ ⊥ ∧ ∀ W' ≤ W, IsSubrep U W' → W' = ⊥ ∨ W' = W
structure Decomposes (S : ι → Submodule ℂ H) : Prop where
  countable : Countable ι
  hilbertSum : Pairwise (fun i j => S i ⟂ S j) ∧ (⨆ i, S i).topologicalClosure = ⊤
  irreducible : Function.Injective S ∧ ∀ W, IsIrrep U W ↔ ∃ i, S i = W
  subrep : ∀ W, IsSubrep U W → (⨆ i, ⨆ _ : S i ≤ W, S i).topologicalClosure = W
  once : ∀ i (T : S i →L[ℂ] H), (∀ g (ξ ξ' : S i), ξ'.1 = U g ξ.1 → T ξ' = U g (T ξ)) → ∀ ξ, T ξ ∈ S i
end

section
local instance borelG : MeasurableSpace (G k n) := borel _
variable (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (η : (Ad k)ˣ →* ℂ)
def IsUnitary : Prop := Continuous η ∧ (∀ z, ‖η z‖ = 1) ∧ ∀ x : kˣ, η (Units.map (algebraMap k (Ad k)).toMonoidHom x) = 1
def Central (f : G k n → ℂ) : Prop := ∀ z g, f (blockScalarDiagonal n z * g) = η z * f g
def AlmostAll (P : G k n → Prop) : Prop := ∀ m : Measure (G k n), m.IsHaarMeasure → ∀ᵐ g ∂m, P g
def IsL2 (f : G k n → ℂ) : Prop := Measurable f ∧ (∀ (γ : GL (Fin n) k) g, f (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = f g) ∧
  Central η f ∧ ∫⁻ y, ‖f y.out⁻¹‖ₑ ^ 2 ∂μ < ⊤
def IsCell {i : ℕ} (ν : Measure (Blk n i → Ad k)) (D : Set (Blk n i → Ad k)) : Prop := ν.IsAddHaarMeasure ∧
  IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k) k) D ν
def IsL2Cusp (f : G k n → ℂ) : Prop := IsL2 μ η f ∧ ∀ i, 0 < i → i < n → ∀ (ν : Measure (Blk n i → Ad k)) D, IsCell ν D →
  AlmostAll fun g => ∫ x in D, f (uni x * g) ∂ν = 0
structure Sound : Prop where
  cells : (∃ m : Measure (G k n), m.IsHaarMeasure) ∧ ∀ i, ∃ (ν : Measure (Blk n i → Ad k)) (D : Set (Blk n i → Ad k)), IsCell ν D
  product : ∀ f f', IsL2 μ η f → IsL2 μ η f' → Integrable (fun y => f y.out⁻¹ * star (f' y.out⁻¹)) μ
  term : ∀ f, IsL2 μ η f → ∀ i (ν : Measure (Blk n i → Ad k)) D, IsCell ν D → AlmostAll fun g => IntegrableOn (fun x => f (uni x * g)) D ν
  forms : ∀ φ, IsCuspForm φ ∧ Central η φ ↔ IsL2Cusp μ η φ ∧ Continuous φ ∧ (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ φ ≠ 0
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H)
structure IsCuspidalSpace : Prop where
  linear : ∃ P : Submodule ℂ (G k n → ℂ), ∀ f, f ∈ P ↔ IsL2Cusp μ η f
  onto : ∀ ξ, ∃ f, IsL2Cusp μ η f ∧ J f = ξ
  same : ∀ f f', IsL2Cusp μ η f → IsL2Cusp μ η f' → (J f = J f' ↔ AlmostAll fun g => f g = f' g)
  product : ∀ f f', IsL2Cusp μ η f → IsL2Cusp μ η f' → ⟪J f', J f⟫_ℂ = ∫ y, f y.out⁻¹ * star (f' y.out⁻¹) ∂μ
  act : ∀ f y, IsL2Cusp μ η f → IsL2Cusp μ η (fun g => f (g * y)) ∧ U y (J f) = J fun g => f (g * y)
variable (n) in
def Reps : Type := {π : CuspRep k n // ∀ φ ∈ π.1, Central η φ}
def space (π : Reps n η) : Submodule ℂ H := (Submodule.span ℂ (J '' π.1.1)).topologicalClosure
def Exhausts : Prop := (∀ ξ, Continuous fun g => U g ξ) ∧ Decomposes U (space η J) ∧
  ∀ (π : Reps n η) φ, IsCuspForm φ → Central η φ → (J φ ∈ space η J π ↔ φ ∈ π.1.1)
end

def End : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), 0 < n → (∃! μ : Measure (G k n ⧸ RationalTimesCentre k n), IsInvariant μ) ∧
  (∀ π : CuspRep k n, ∃! η, IsUnitary η ∧ ∀ φ ∈ π.1, Central η φ) ∧
  ∀ (μ : Measure (G k n ⧸ RationalTimesCentre k n)) η, IsInvariant μ → IsUnitary η → Sound μ η ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H),
      IsCuspidalSpace μ η U J ∧ Exhausts η U J
def Tempered (k : Type) [Field k] [NumberField k] : Prop := ∀ n (μ : Measure (G k n ⧸ RationalTimesCentre k n)) η f, 0 < n → IsInvariant μ → IsUnitary η → IsL2Cusp μ η f →
  (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) f) ∧ (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f) ∧ ∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f

end GeneralLinearForms.Spectrum
