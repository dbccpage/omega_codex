import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.Statements
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.IntegerPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B

def LevelQuotientKernel {k : Type} [Field k] {n : ℕ} (X : Cu k n) (l : ℕ) (D : Set (HPlace k X.L)) (j : ℕ) : Subgroup X.G :=
  (Subgroup.normalClosure (⋃ V ∉ D, X.Can 1 1 V) ⊔ FrattiniFrame.frattiniSeries₂ X.G l j).topologicalClosure
structure Fa where
  (p l b g n : ℕ)
  k : Type
  [fk : Field k]
  I : Type
  X : I → Cu k (n + 1)
  ζ : I → k
  x : ∀ i, ℕ → (X i).L
  y : I → CanonicalBasisIndex g n → k
attribute [instance] Fa.fk
variable (Φ : Fa)
def Fa.IsValidFamily : Prop := Φ.p.Prime ∧ Φ.l.Prime ∧ Φ.p ≠ Φ.l ∧ 1 ≤ Φ.b ∧ CharP Φ.k Φ.p ∧ IsAlgClosed Φ.k ∧ PadicSections.V.IsAlgebraicOverFiniteField Φ.k ∧ 2 * Φ.g + 2 ≤ Φ.n ∧
  ∀ i, InRigidRange Φ.g (Φ.X i) ∧ IsPrimitiveRoot (Φ.ζ i) (Φ.l ^ Φ.b) ∧ (Φ.X i).IsCanonicalBasis Φ.g (Φ.x i) (Φ.y i)
abbrev Fa.UnlabelledPlace (i : Φ.I) : Type := {V : HPlace Φ.k (Φ.X i).L // V ∉ Set.range (Φ.X i).S}
abbrev Fa.FrobeniusExponentPair (i : Φ.I) : Type := {q : ((Φ.X i).A ≃+* (Φ.X i).A) × ℕ // 1 ≤ q.2 ∧ (Φ.X i).IsFrobeniusOfExponent₂ (Φ.p ^ q.2) q.1 ∧ Φ.ζ i ^ Φ.p ^ q.2 = Φ.ζ i}
abbrev Fa.TestDatumType : Type 1 := {q : TestDatum Φ.l (Φ.n + 1) × ℕ // q.1.b = Φ.b ∧ (∀ h : MulAut q.1.Γ × Equiv.Perm (Fin q.1.r),
  (∀ c, h.1 '' q.1.C c = q.1.C (Sum.map id h.2 c)) → h ∈ q.1.H) ∧
  ∀ i, ∀ m ∈ HurwitzSet (Φ.X i) q.1 (Φ.ζ i), m.2.ker = LevelQuotientKernel (Φ.X i) Φ.l (Set.range (Sum.elim (Φ.X i).S m.1)) q.2}
abbrev Fa.Fm (τ : Φ.TestDatumType) (i : Φ.I) : Type := HurwitzSet (Φ.X i) τ.1.1 (Φ.ζ i)
structure CA where
  pw : ∀ {i}, Φ.FrobeniusExponentPair i → ℕ → Φ.FrobeniusExponentPair i
  ac : ∀ {i}, Φ.FrobeniusExponentPair i → Equiv.Perm (Φ.UnlabelledPlace i)
  sm : ∀ {τ i}, τ.1.1.H → Φ.Fm τ i → Φ.Fm τ i
  pt : ∀ {τ i}, Φ.Fm τ i → Fin τ.1.1.r → Φ.UnlabelledPlace i
  mv : ∀ {τ i}, Φ.FrobeniusExponentPair i → Φ.Fm τ i → Φ.Fm τ i
variable {Φ} (c : CA Φ)
def CA.Spec : Prop := ∀ i, (∀ ξ : Φ.FrobeniusExponentPair i, (∀ a, 1 ≤ a → (c.pw ξ a).1 = (ξ.1.1 ^ a, ξ.1.2 * a)) ∧ ∀ V, (Φ.X i).CarriesPlaceTo₂ ξ.1.1 V.1 (c.ac ξ V).1) ∧
  ∀ τ (m : Φ.Fm τ i), (∀ h, (c.sm h m).1 = hs _ _ h m.1) ∧ (∀ a, (c.pt m a).1 = m.1.1 a) ∧ ∀ ξ, IsMarkedCoverTransport _ _ ξ.1.1 m.1 (c.mv ξ m).1
def CA.amb : AmbientData := ⟨Φ.I, Φ.UnlabelledPlace, Φ.FrobeniusExponentPair, c.pw, c.ac, Φ.TestDatumType, fun τ => τ.1.2, fun τ => τ.1.1.r, fun τ => τ.1.1.H,
  fun τ => Set.range fun γ => ⟨_, τ.1.1.inn γ⟩, Φ.Fm, c.sm, c.pt, c.mv⟩
abbrev CA.pl : Sp c.amb := Sp.pl c.amb (Φ.n + 1)
def labelledOrUnlabelledPlace {i : Φ.I} : Fin (Φ.n + 1) ⊕ Φ.UnlabelledPlace i → HPlace Φ.k (Φ.X i).L := Sum.elim (Φ.X i).S Subtype.val
variable (Φ) (Γ : Type) [Group Γ] (r s : ℕ) (H : Fin s → Subgroup Γ)
def br {i : Φ.I} (μ : (Φ.X i).G →* Γ) : Set (Φ.UnlabelledPlace i) := {V | ∃ σ ∈ (Φ.X i).Can 1 1 V.1, μ σ ≠ 1}
structure PointedCover (i : Φ.I) where
  μ : (Φ.X i).G →* Γ
  W : Fin s → Set (ValuationSubring (Φ.X i).A)
  u : Fin s → Fin (Φ.n + 1) ⊕ Φ.UnlabelledPlace i
  ok : IsOpen (μ.ker : Set (Φ.X i).G) ∧ (br Φ Γ μ).encard ≤ r ∧ ∀ a, ∃ V : ValuationSubring (Φ.X i).A,
    V.comap (algebraMap _ _) = (labelledOrUnlabelledPlace (u a)).1 ∧ W a = {V' | ∃ σ, μ σ ∈ H a ∧ ∀ t, σ t ∈ V' ↔ t ∈ V}
variable {Φ Γ r s H}
def PointedCover.Tr {i} (φ : (Φ.X i).A ≃+* (Φ.X i).A) (q q' : PointedCover Φ Γ r s H i) : Prop :=
  (∀ σ σ' : (Φ.X i).G, (∀ t, σ' (φ t) = φ (σ t)) → q'.μ σ' = q.μ σ) ∧ ∀ a V', V' ∈ q'.W a ↔ V'.comap φ.toRingHom ∈ q.W a
def PointedCover.ps {τ i} (m : Φ.Fm τ i) (q : PointedCover Φ Γ r s H i) : Set (τ.1.1.Γ × Γ) × (Fin s → c.pl.E τ × Set τ.1.1.Γ) :=
  (Set.range fun σ => (m.1.2 σ, q.μ σ), fun a => (c.pl.cd m (q.u a), m.1.2 '' {σ | ∃ V ∈ q.W a, ∀ t, σ t ∈ V ↔ t ∈ V}))
def IsCoverClassSpace (C : Sp c.amb) (cl : ∀ i, PointedCover Φ Γ r s H i → C.Y i) : Prop := C.IsValidSpace ∧ ∀ i, Function.Surjective (cl i) ∧ ∀ q,
  C.supp (cl i q) = br Φ Γ q.μ ∪ ⋃ a, c.pl.supp (q.u a) ∧
  (∀ q', (cl i q = cl i q' ↔ ∃ σ : (Φ.X i).G, q.Tr σ.toRingEquiv q') ∧ ∀ ξ : Φ.FrobeniusExponentPair i, q.Tr ξ.1.1 q' → C.fr ξ (cl i q) = cl i q') ∧
  (∀ ξ : Φ.FrobeniusExponentPair i, ∃ q', q.Tr ξ.1.1 q') ∧ (∀ σ : (Φ.X i).G, ∃ q', q.Tr σ.toRingEquiv q') ∧ ∀ τ (m : Φ.Fm τ i) i' (m' : Φ.Fm τ i') y',
    C.cd m (cl i q) = C.cd m' y' ↔ ∃ q', cl i' q' = y' ∧ q.ps c m = q'.ps c m'


end FixedPointSeriesCongruence
end G
end PadicSections
