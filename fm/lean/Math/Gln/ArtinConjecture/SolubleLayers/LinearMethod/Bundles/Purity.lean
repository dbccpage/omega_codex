import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixHypotheses
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Topology Multivectors

variable {p N : ℕ} [Fact p.Prime] {ι G C Λ : Type} [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G]

def HasLead [NormedField C] (n : ℕ) (y : G →ₜ* Multiplicative ℤ_[p]) (f : Chars G C → C) (χ : Chars G C) (d : C) : Prop :=
  Tendsto (fun θ : Chars (Multiplicative ℤ_[p]) C => f (χ * θ.comp y) / ((θ (.ofAdd 1) : C) - 1) ^ n)
    (comap (fun θ => (θ (.ofAdd 1) : C) - 1) (𝓝[≠] 0)) (𝓝 d)

variable [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]

section
variable {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

def blockOf (a : Slot N K) : V × Fin N := (a.1, a.2.1)

open Classical in
structure PureAt (z : Chars G C → ∀ δ : Blocks N C K, Multi δ) (y : Finset ι → G →ₜ* Multiplicative ℤ_[p]) (χ : Chars G C) {δ : Blocks N C K}
    (Z : Finset ι → Multi δ) : Prop where
  lead : ∀ J x, HasLead (Fintype.card ι) (y J) (z · δ x) χ (Z J x)
  gauss : ∀ s : ∀ v i, Slot N K ⊕ Slot N K → Blk.H (δ v i), IsGauss blockOf fun J a => Z J fun r => s r.1 r.2.1 (a r)
end

variable {D : Setting p} (S : Lev D) (L : D.Layer) (Q : Finset D.Probe)

instance layerOver : D.B.Over L.U.toSubgroup := Base.Over.mono (inferInstanceAs (D.B.Over D.K.toSubgroup)) L.le_K

def Lev.plus : Set (Place p) := S.S ∪ ⋃ q : Q, q.1.w.prime D.K

instance : Fact (IsLevel L.U.toSubgroup (S.plus Q)) := ⟨(S.level.union (System.isPrimeSet_iUnion _)).mono L.le_K⟩

abbrev Lev.toT : Cl L.U.toSubgroup (S.plus Q) →ₜ* D.T S.S := D.toTorus L.le_K Set.subset_union_left

structure Lev.Arcs (y : Finset (L.Places Q) → Cl L.U.toSubgroup (S.plus Q) →ₜ* Multiplicative ℤ_[p]) : Prop where
  tame : ∀ J, ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → y J (cl _ _ g) = 1
  τ : ∀ J (z : L.Places Q), y J (cl _ _ (L.marked z.1.1 z.2).τ) = .ofAdd (if z ∈ J then 1 else 0)
  φ : ∀ J (z : L.Places Q), y J (cl _ _ (L.marked z.1.1 z.2).φ) = .ofAdd (if z ∈ J then 0 else -1)

variable [CommRing Λ] [IsLocalRing Λ] (𝒯 : Fam.Tower D Λ) (V : Fam.Values D.B D.basic)

def PureOver (x : Fam.Pt p Λ) (j : x.C.WW →+* C) : Prop := ∀ h : Z.Reached D.toR L.U,
  ∃ (𝔏 : Locals p) (X : Fam.Forms D.B D.basic L.U x.C.WW) (η : _) (Z : Multivector C V 𝔏 X (Fam.Ch.res (Fam.br D false) h.le) j η), X.S₀ ⊆ D.pR ∧
    (∀ T [Fact (IsLevel L.U.toSubgroup T)], S.plus Q ⊆ T → ∀ t, (Fam.edge D.B L.U T).spec x.f (𝒯.Θ h V false _ t) = V.Θ X (Fam.Ch.res (Fam.br D false) h.le) _ t) ∧
    ∀ χ₀ : Chars (Cl L.U.toSubgroup (S.plus Q)) C, (∀ g, χ₀ (toCl _ _ g) = algebraMap ℚ_[p] C (D.sqrtEps ⟨g, L.le_K g.2⟩ : ℤ_[p])) → ∀ y, S.Arcs L Q y →
      ∃ g : Chars (D.T S.S) C → C, Chars.Hol g ∧ g ≠ 0 ∧ ∀ᶠ χ in S.edge.near C, g χ ≠ 0 →
        ∃ F : _ → Multi (blk (base D.basic (Fam.Ch.res (Fam.br D false) h.le) η) (localToClassGroup D.B L.U _) (χ₀ * χ.comp (S.toT L Q))),
          PureAt (Z.z _) y (χ₀ * χ.comp (S.toT L Q)) F

def Pure : Prop := ∀ L : D.Layer, L.Safe → ∃ N, ∀ Q, L.Splits Q → N ≤ Q.card → ∀ᶠ S : Lev D in atTop, ∀ b ≠ 0,
  ∃ (x : Fam.Pt p Λ) (C : Type) (_ : NontriviallyNormedField C) (_ : NormedAlgebra ℚ_[p] C) (_ : NormedAlgebra (PadicAlgCl p) C)
    (_ : NormedAlgebra ℂ_[p] C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : IsScalarTower ℚ_[p] (PadicAlgCl p) C)
    (_ : IsScalarTower (PadicAlgCl p) ℂ_[p] C) (j : x.C.WW →+* C),
    x.f b ≠ 0 ∧ Function.Injective j ∧ ∀ M, M = L ∨ M = ⊤ → PureOver S M Q 𝒯 V x j

end ArtinSoluble.L.LagrangianBundles
