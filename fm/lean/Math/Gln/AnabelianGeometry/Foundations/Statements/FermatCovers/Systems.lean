import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Naturality
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.WittVectorEmbedding

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR RamifiedWittVectors AffineCurveCorrespondences Loc FunctionFieldLFunctionRoots

noncomputable section

structure FermatSystemFamily (p : ℕ) [Fact p.Prime] where
  𝒪 : ValuationSubring (EllAdicAlgClosure 2)
  r₀ : 𝒪 →+* k0 p
  θ : k0 p →*₀ EllAdicAlgClosure 2
  jp : EllAdicAlgClosure 2 ≃+* Qpa p
  Y : Cv (K0 p)
  r : ℕ
  ρ : Fin r → (Y.G →* G2 2)
  h : Fin r → G0 p → Qpa p
  ν₀ : Fin r
  x : Qpa p
  δ : G0 p → Qpa p
  T : Set (Fin r)
  xs : Fin r → ℕ
structure HahnSeriesLocalField (p : ℕ) [Fact p.Prime] where
  κ : Type
  P : Type
  [i₁ : Field κ]
  [i₂ : CharP κ p]
  [i₃ : PerfectRing κ p]
  [i₄ : Field P]
  [i₅ : CharP P p]
  [i₆ : PerfectRing P p]
  ι : P →+* HahnSeries ℚ κ
  ok : IsCompletedPerfection p ι
  j : Ω0 p →+* Pka P
  z : P
  hz : ι z = HahnSeries.single 1 1
attribute [instance] HahnSeriesLocalField.i₁ HahnSeriesLocalField.i₂ HahnSeriesLocalField.i₃ HahnSeriesLocalField.i₄ HahnSeriesLocalField.i₅ HahnSeriesLocalField.i₆
section
variable {p : ℕ} [Fact p.Prime] (N : ℕ) (A : FermatSystemFamily p) (C : Subgroup (G0 p × G0 p))
def FermatSystemFamily.IsAdmissibleSystem : Prop := AffineCurveCorrespondences.IsPlaceWithTeichmullerSection p 2 A.𝒪 A.r₀ A.θ ∧ (∀ y, y ∈ A.𝒪 ↔ ‖A.jp y‖ ≤ 1) ∧ IsTripodSystemFamily p N A.𝒪 A.jp A.Y A.ρ A.h ∧ IsDegreeCharacter p A.δ ∧ TripodCharacterSums.IsCharacterSumRepresentation p 2 A.Y (yy p) A.θ N ![128 * (N / 128) - 256, 128, N / 128 - 1] (A.ρ A.ν₀) ∧ A.ν₀ ∉ A.T ∧
  (∀ ν ∈ A.T, TripodCharacterSums.IsCharacterSumRepresentation p 2 A.Y (yy p) A.θ (N / 64) ![2 * A.xs ν * (N / 128 - 1), N / 128, A.xs ν] (A.ρ ν)) ∧ A.xs '' A.T = {3, N / 256 - 1, N / 128 - 3, N / 128 + 3, N / 128 + N / 256 - 1, N / 64 - 3} ∧
  (∀ y, (y = A.x ∨ ∃ ν, ∃ g ∈ A.Y.G, y = A.h ν g) → y ∈ FrobeniusFixedWittImage p 2 128 A.θ A.jp ∧ ‖y‖ < 1) ∧ ∀ w : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → (∀ ν ∈ insert A.ν₀ A.T, ¬ HasUnitFrobeniusTrace p 2 A.𝒪 A.Y (A.ρ ν) w) ∧
    ∀ (g : A.Y.G) (m : ℕ), HE.Fr p g.1 w (128 * m) → ∃ (e : EllAdicAlgClosure 2) (u : Qpa p), (A.ρ A.ν₀ g).val.charpoly.IsRoot e ∧ A.jp e = (p : Qpa p) ^ m * u ∧ ‖u‖ = 1 ∧ Luu p u ((128 * m : ℕ) * A.x)
def FermatSystemFamily.sh (ν : Fin A.r) (g : G0 p) : Qpa p := if ν = A.ν₀ then A.x * A.δ g else 0
def Lya (w : ValuationSubring (Ω0 p)) (a : ℕ) (L : HahnSeriesLocalField p) : Prop := Nat.card L.κ = p ^ a ∧ ∃ F : IntermediateField (K0 p) (Ω0 p), F.toSubfield = SubfieldWithFiniteConstants p {yy p} a ∧ Pea p L.ι F w (yy p - 1) L.j
def WordClassOnLine (w : ValuationSubring (Ω0 p)) (a : ℕ) (L : HahnSeriesLocalField p) (σ : RingAut (Ω0 p)) (ν : Fin A.r) (β : WittFractionField p L.P) : Prop := IsUnramifiedPlaceFixingMap p N w a σ ∧ β ∈ WittDigitsVanishBelow p 1 ∧ ∃ τ : G0 p → G0 p, (∀ g ∈ DecompositionOverFiniteField p w a, IsConjugateVia p σ g (τ g)) ∧
  IsPadicArtinSchreierWittClass p 2 128 A.θ A.jp (DecompositionOverFiniteField p w a) L.j (fun g => A.h ν (τ g) - A.sh ν g) β
def Cx1 (x : ValuationSubring (Ω0 p)) (F : IntermediateField (K0 p) (Ω0 p)) (L : HahnSeriesLocalField p) (σ : RingAut (Ω0 p)) (ν : Fin A.r) (β : WittFractionField p L.P) : Prop := β ∈ WittDigitsVanishBelow p 1 ∧ ∃ F' V h, Pkb p A.𝒪 A.jp C A.Y (A.ρ ν) σ F' V h ∧
  DecompositionGroupOver F x ⊆ (F'.fixingSubgroup : Set (G0 p)) ∧ IsPadicArtinSchreierWittClass p 2 128 A.θ A.jp (DecompositionGroupOver F x) L.j (fun g => h g - A.sh ν g) β
def Bas (w x : ValuationSubring (Ω0 p)) (F₀ : IntermediateField (K0 p) (Ω0 p)) (t₀ : Ω0 p) : Prop := IsCorrespondingPlaceOver p N A.𝒪 A.jp C A.Y A.ρ A.h w x F₀ ∧ A.Y.F ≤ F₀ ∧ IsPBasis₂ p F₀.toSubfield t₀ ∧ RamifiedWittVectors.IsUniformiserOfSubfield F₀.toSubfield x t₀ ∧ ∀ σ ν, IsTowerSelfMap p N σ →
  ∃ F V h, Pkb p A.𝒪 A.jp C A.Y (A.ρ ν) σ F V h ∧ F₀ ≤ F ∧ (∀ y ∈ F, IsSeparable F₀ y) ∧ (∀ (v : ValuationSubring (Ω0 p)) (i : G0 p), v ≠ ⊤ → i ∈ F₀.fixingSubgroup → HE.InertAt i v → i ∈ F.fixingSubgroup) ∧
    (((GeometricGaloisSubgroup₃ p (⟨F, ∅⟩ : Cv (K0 p))).relIndex (GeometricGaloisSubgroup₃ p ⟨F₀, ∅⟩) : ℕ) : ℕ∞) ≤ {y : Ω0 p | ∃ g : G0 p, Ge p g ∧ y = g (σ (yy p))}.encard ∧
    ∀ q ∈ C, ∀ g₀ : G0 p, q.1 ∈ F₀.fixingSubgroup → IsConjugateVia p σ q.2 g₀ → q.1 ∈ F.fixingSubgroup
def Lxa (x : ValuationSubring (Ω0 p)) (F₀ : IntermediateField (K0 p) (Ω0 p)) (t₀ : Ω0 p) (a : ℕ) (F : IntermediateField (K0 p) (Ω0 p)) (t : Ω0 p) (L : HahnSeriesLocalField p) : Prop := F₀ ≤ F ∧ t ^ (2 * (p ^ 128 - 1)) = t₀ ∧ (∀ c : Ω0 p, c ^ p ^ a = c → c ∈ F) ∧ Pea p L.ι F x t L.j
def Oja (L L' : HahnSeriesLocalField p) {R : Type} [CommRing R] (o : R →+* WittFractionField p L.P) (o' : R →+* WittFractionField p L'.P) : Prop := IsFrobeniusFixedRing p 128 o ∧ IsFrobeniusFixedRing p 128 o' ∧ ∀ c, ∃ y, WittVectorCorresponds p L.j y (o c) ∧ WittVectorCorresponds p L'.j y (o' c)
def IsFormalMap₂ (w x : ValuationSubring (Ω0 p)) (a : ℕ) (F : IntermediateField (K0 p) (Ω0 p)) (L L' : HahnSeriesLocalField p) (e : ℚ) (g : L.P →+* L'.P) (W : WittFractionField p L.P →+* WittFractionField p L'.P) : Prop := ScalesValuation L.ι L'.ι e g ∧ ActsOnDigits p g W ∧ (∃ k, g L.z ∈ Loc.LaurentFieldOfLevel p L'.ι k) ∧
  (∀ (c : Ω0 p) (y : L.P), c ^ p ^ 128 = c → L.j c = algebraMap _ _ y → L'.j c = algebraMap _ _ (g y)) ∧ ∀ σ ν β β', WordClassOnLine N A w a L σ ν β → Cx1 A C x F L' σ ν β' → Ce p 128 β' (W β)
end
def HFb (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (_ : FermatSystemFamily p) (_ : Subgroup (G0 p × G0 p)) (_ : ValuationSubring (Ω0 p)), Prop) : Prop :=
  HPr fun p _ N => ∀ (A : FermatSystemFamily p) F C (w : ValuationSubring (Ω0 p)), A.IsAdmissibleSystem N → Cro p N F C → w.valuation (yy p - 1) < 1 → R p N A C w
def ForallLocalFieldPair (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (_ : FermatSystemFamily p) (_ : Subgroup (G0 p × G0 p)) (_ _ : ValuationSubring (Ω0 p)) (_ : ℕ) (_ : IntermediateField (K0 p) (Ω0 p)) (_ _ : HahnSeriesLocalField p), Prop) : Prop :=
  HFb fun p _ N A C w => ∀ x F₀ t₀ (e : ℕ) F t (L L' : HahnSeriesLocalField p), Bas N A C w x F₀ t₀ → Lya w (256 * 2 ^ e) L → Lxa x F₀ t₀ (256 * 2 ^ e) F t L' → R p N A C w x (256 * 2 ^ e) F L L'

end

end FermatCoverSystems
end G
end PadicSections
