import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B

def ForAllValidFamilies (P : ∀ (Φ : Fa) (_ : CA Φ), Prop) : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ c : CA Φ, c.Spec → P Φ c
def H0a : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ r j : ℕ, ∃ a : ℕ, ∀ i (D : Set _), Set.range (Φ.X i).S ⊆ D → D.encard = Φ.n + 1 + r →
  (LevelQuotientKernel (Φ.X i) Φ.l D j).Normal ∧ IsOpen (LevelQuotientKernel (Φ.X i) Φ.l D j : Set (Φ.X i).G) ∧ (LevelQuotientKernel (Φ.X i) Φ.l D j).index = Φ.l ^ a
def H0b : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (V : HPlace Φ.k (Φ.X i).L), (∃ W : ValuationSubring (Φ.X i).A, W.comap (algebraMap _ _) = V.1) ∧
  ∀ W : ValuationSubring (Φ.X i).A, W.comap (algebraMap _ _) = V.1 →
  (∀ W' : ValuationSubring (Φ.X i).A, W'.comap (algebraMap _ _) = V.1 → ∃ σ : (Φ.X i).G, ∀ t, σ t ∈ W' ↔ t ∈ W) ∧
  (∃ σ ∈ (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) V, ∀ t, σ t ∈ W ↔ t ∈ W) ∧
  ∀ σ ∈ (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) V, (∀ t, σ t ∈ W ↔ t ∈ W) → ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ →
    ∀ μ : (Φ.X i).G →* Γ, IsOpen (μ.ker : Set (Φ.X i).G) → μ '' {σ' | ∀ t, σ' t ∈ W ↔ t ∈ W} = Subgroup.zpowers (μ σ)
def H0c : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∃ c : CA Φ, c.Spec
def H0 : Prop := ForAllValidFamilies fun Φ c => c.amb.IsValidAmbient ∧ (∀ τ i (m m' : Φ.Fm τ i), Set.range (c.pt m) = Set.range (c.pt m') → ∃! h, m' = c.sm h m) ∧
  ∀ r j : ℕ, ∃ (ι : Type) (_ : Finite ι) (τ : ι → Φ.TestDatumType), (∀ ν, (τ ν).1.2 = j ∧ (τ ν).1.1.r = r) ∧
    ∀ i (D : Set (Φ.UnlabelledPlace i)), D.encard = r → ∃! ν, ∃ m : Φ.Fm (τ ν) i, Set.range (c.pt m) = D
def H1 : Prop := ForAllValidFamilies fun Φ c => ∀ S : Sp c.amb, S.IsValidSpace → ∀ w : ∀ i, Φ.FrobeniusExponentPair i → S.Y i → ZMod (Φ.l ^ Φ.b), IsCodeCocycleWeight S w →
  ∃ (ι : Type) (_ : Fintype ι) (τ : ι → TestDatum Φ.l (Φ.n + 1)), (∀ ν, (τ ν).b = Φ.b) ∧ ∀ i (ξ : Φ.FrobeniusExponentPair i),
    {y | S.fr ξ y = y}.ncard = ∑ ν, cnt (Φ.X i) (τ ν) (Φ.ζ i) ξ.1.1 ∧ ∀ ω : Φ.k, ω ^ Φ.l ^ Φ.b = 1 → ∃ z : ι → PowerSeries Φ.k,
      (∀ ν, IsHurwitzOrbitEulerProduct (Φ.X i) (τ ν) (Φ.ζ i) ω ξ.1.1 (z ν)) ∧ weightedOrbitZeta (S.fr ξ) (fun y => ω ^ (w i ξ y).val) = ∏ ν, z ν
def H2' : Prop := ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r s (H : Fin s → Subgroup Γ),
  ∃ (C : Sp c.amb) (cl : ∀ i, PointedCover Φ Γ r s H i → C.Y i), IsCoverClassSpace c C cl
def H2m : Prop := ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r s (H : Fin s → Subgroup Γ) C
  (cl : ∀ i, PointedCover Φ Γ r s H i → C.Y i), IsCoverClassSpace c C cl → (∀ a, ∃ π, Hom c.pl C π ∧ ∀ i q, π i (cl i q) = q.u a) ∧
  Inv C (fun i => cl i '' {q | Function.Surjective q.μ}) ∧
  (∀ T : Set Γ, Inv (C.prod c.pl) fun i => {y | ∃ q, cl i q = y.1 ∧ q.μ '' (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) (labelledOrUnlabelledPlace y.2) = T}) ∧
  (∀ M, Inv (C.prod (c.pl.pi M)) fun i => {y | ∃ q, cl i q = y.1 ∧ ∀ V ∈ br Φ Γ q.μ, ∃ a, y.2 a = .inr V}) ∧
  (∀ s' (e : Fin s' → Fin s) C' (cl' : ∀ i, PointedCover Φ Γ r s' (H ∘ e) i → C'.Y i), IsCoverClassSpace c C' cl' →
    ∃ π, Hom C' C π ∧ ∀ i q, ∃ q', π i (cl i q) = cl' i q' ∧ q'.μ = q.μ ∧ q'.W = q.W ∘ e) ∧
  ∀ (Q : Type) [Group Q] [Finite Q] (ν : Γ →* Q) r' C' (cl' : ∀ i, PointedCover Φ Q r' 0 Fin.elim0 i → C'.Y i), IsPGroup Φ.l Q → IsCoverClassSpace c C' cl' →
    Inv (C.prod C') fun i => {y | ∃ q q', cl i q = y.1 ∧ cl' i q' = y.2 ∧ q'.μ = ν.comp q.μ}
def H8 : Prop := ∀ p G : ℕ, p.Prime → ∃ m, 1 ≤ m ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Algebra k L],
  PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ g ≤ G, IsGenus k L (g : ℕ) → ∃ γ ≤ 2 * G, Nat.card (Pic0Tors k L p) = p ^ γ ∧
  ∀ d, 1 ≤ d → ∀ s : ConstantPreservingAut₃ k L, (∀ a, s.σ (algebraMap k L a) = algebraMap k L (a ^ p ^ d)) →
    (∀ x : L, {y | ∃ t : ℕ, (⇑s.σ)^[t] x = y}.Finite) → ∀ e, 1 ≤ e →
    DworkCongruentTo p (fun j => ({V : HPlace k L | (HPlace.push s)^[j * (m * e)] V = V}.ncard : ℤ)) (1 - γ)


end FixedPointSeriesCongruence
end G
end PadicSections
