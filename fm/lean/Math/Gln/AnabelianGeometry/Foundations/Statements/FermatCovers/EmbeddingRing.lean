import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.EmbeddingLaws
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Coboundary
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerElements.TorsionFree
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FrobeniusAtPointOrCusp

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots

noncomputable section

abbrev Qpa (p : ℕ) [Fact p.Prime] : Type := PadicAlgCl p
def Luu (p : ℕ) [Fact p.Prime] (u x : Qpa p) : Prop := ∃ N : ℕ, 1 ≤ N ∧ Filter.Tendsto (fun n : ℕ => (u ^ (N * p ^ n) - 1) / ((N * p ^ n : ℕ) : Qpa p)) Filter.atTop (nhds x)
section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (jp : EllAdicAlgClosure l ≃+* Qpa p) (X : Cv K) (V : X.G →* G2 l)
def IsContinuousAdditiveCharacter (H : Subgroup (HE.GK K)) (h : HE.GK K → Qpa p) : Prop := ContinuousOn h H ∧ (∀ g ∈ H, ∀ g' ∈ H, h (g * g') = h g + h g') ∧
  ∃ L : IntermediateField ℚ_[p] (Qpa p), FiniteDimensional ℚ_[p] L ∧ ∀ g ∈ H, h g ∈ L
def IsDegreeCharacter (δ : HE.GK K → Qpa p) : Prop := IsContinuousAdditiveCharacter p ⊤ δ ∧ ∀ g (n : ℕ), HasFrobeniusDegree₃ p g n → δ g = n
def HasUnitFrobeniusTrace (w : ValuationSubring (HE.Cl K)) : Prop := ∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧ 𝒪.valuation (tr l V g) = 1
def IsStronglyIrreducibleSystem : Prop := FiniteDimensional K X.F ∧ X.S.Finite ∧ Rp p l X V ∧ (∃ (m : ℕ) (υ : EllAdicAlgClosure l), 1 ≤ m ∧ IsAlgebraic ℚ υ ∧ 𝒪.valuation υ = 1 ∧ ∀ g ∈ X.G, ∀ n, HasFrobeniusDegree₃ p g n → dt l V g ^ m = ((p : EllAdicAlgClosure l) ^ m * υ) ^ n) ∧
  ∀ U : Subgroup X.G, IsOpen (U : Set X.G) → ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 → ∃ g ∈ U, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (V g).val.mulVec v ≠ c • v
def Hlu (h : HE.GK K → Qpa p) : Prop := IsStronglyIrreducibleSystem p l 𝒪 X V ∧ IsContinuousAdditiveCharacter p X.G h ∧ (od p l 𝒪 X fun _ : Fin 1 => tr l V).S.Finite ∧ ∀ w g n (u : EllAdicAlgClosure l), Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n →
  𝒪.valuation u = 1 → u ^ 2 - tr l V g * u + dt l V g = 0 → Luu p (jp u) (h g)
end
def ForallPadicIdentification (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ValuationSubring (EllAdicAlgClosure l)) (_ : EllAdicAlgClosure l ≃+* Qpa p), Prop) : Prop :=
  ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ _ => ∀ jp : EllAdicAlgClosure l ≃+* Qpa p, (∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1) → P p l K 𝒪 jp
def PuT : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => (∃ δ : HE.GK K → Qpa p, IsDegreeCharacter p δ) ∧ ∃ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (jp : EllAdicAlgClosure l ≃+* Qpa p), IsLocalHom r₀ ∧
  (∀ c, ∃ x : 𝒪, (x : EllAdicAlgClosure l) = θ c ∧ r₀ x = c) ∧ ∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1
def PuC : Prop := ForallPadicIdentification fun p l _ _ K _ _ 𝒪 jp => ∀ (X : Cv K) (V : X.G →* G2 l), IsStronglyIrreducibleSystem p l 𝒪 X V → ∃ (V' : X.G →* G2 l) (c : X.G →* (EllAdicAlgClosure l)ˣ) (x : Qpa p), IsStronglyIrreducibleSystem p l 𝒪 X V' ∧ IsNormUpToTorsion p l X (dt l V') ∧
  ∀ g : X.G, (V' g).val = (c g : EllAdicAlgClosure l) • (V g).val ∧ ∀ n, HasFrobeniusDegree₃ p g.1 n → IsAlgebraic ℚ (c g : EllAdicAlgClosure l) ∧ 𝒪.valuation (c g : EllAdicAlgClosure l) = 1 ∧ Luu p (jp (c g)) (n * x)
def PuH : Prop := ForallPadicIdentification fun p l _ _ K _ _ 𝒪 jp => ∀ (X : Cv K) (V : X.G →* G2 l), IsStronglyIrreducibleSystem p l 𝒪 X V → (∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n → tr l V g ∈ 𝒪 ∧ (HasUnitFrobeniusTrace p l 𝒪 X V w → 𝒪.valuation (tr l V g) = 1)) ∧
  ((∃ w, Gd X.F X.S w ∧ HasUnitFrobeniusTrace p l 𝒪 X V w) → ∃ h, Hlu p l 𝒪 jp X V h)
def PuQ : Prop := ForallPadicIdentification fun p l _ _ K _ _ 𝒪 jp => ∀ (X Z : Cv K) (V : X.G →* G2 l) (W : Z.G →* G2 l) h h' (π : RingAut (HE.Cl K)) (m : ℕ), Hlu p l 𝒪 jp X V h → Hlu p l 𝒪 jp Z W h' → 1 ≤ m →
  (∀ (g : X.G) (g' : Z.G), (∀ x, g'.1 (π x) = π (g.1 x)) → tr l W (g'.1 ^ m) = tr l V (g.1 ^ m)) → ∀ (g : X.G) (g' : Z.G), (∀ x, g'.1 (π x) = π (g.1 x)) → h' g'.1 = h g.1
def PuN : Prop := ForallPadicIdentification fun p l _ _ K _ _ 𝒪 jp => ∀ (X : Cv K) (V : X.G →* G2 l) h w, Hlu p l 𝒪 jp X V h → Gd X.F X.S w → (HasUnitFrobeniusTrace p l 𝒪 X V w ↔ ∀ i ∈ X.G, HE.InertAt i w → h i = 0)
def PuD : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X ⟨Y.F, ∅⟩ C → ∀ (m : Type) [Fintype m] [DecidableEq m]
    (WX : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (WY : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l ⟨Y.F, ∅⟩ WY → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → WX g = WY g') →
  ∃ (PX P' : Polynomial (EllAdicAlgClosure l)) (ε : Multiset (EllAdicAlgClosure l)), PP p l X a WX PX ∧ PP p l Y a WY (P' * (ε.map fun e => 1 - Polynomial.C e * Polynomial.X).prod) ∧ P' ∣ PX ∧
    ∀ e ∈ ε, ∃ (w : ValuationSubring (HE.Cl K)) (g : Y.G) (n : ℕ), ¬ Gd Y.F Y.S w ∧ HE.Fr p g.1 w (a * n) ∧ (WY g).val.charpoly.IsRoot (e ^ n)
def ZerosAtOne : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ) dg g, X.IsAdmissibleCurve p a → AreDegreesAndFrobeniusElements p X a dg g → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (π : O) (ω : X.G →* Oˣ) (e : ℕ),
  (∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0) → π ∣ (p : O) → IsOpen (ω.ker : Set X.G) → (∀ h, ω h ^ p ^ e = 1) → (∀ w (i : X.G), Gd X.F X.S w → HE.InertAt i.1 w → ω i = 1) →
  (∀ j : ℕ, Rst π (EulerProductSeries dg fun v => (ω (g v) : O) ^ j)) → (IsAdicZeroOfSeries π (EulerProductSeries dg fun v => (ω (g v) : O)) 1 ↔ ∃ w, w ≠ ⊤ ∧ ¬ Gd X.F X.S w ∧ ∀ d : X.G, HE.act d.1 w = w → ω d = 1)
def HZu (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ValuationSubring (EllAdicAlgClosure l)) (_ : EllAdicAlgClosure l ≃+* Qpa p) (X Y : Cv K) (s : ℕ) (_ : Fin s → (X.G →* G2 l))
    (_ : Fin s → HE.GK K → Qpa p), Prop) : Prop := ForallPadicIdentification fun p l _ _ K _ _ 𝒪 jp => ∀ (X Y : Cv K) (a s : ℕ) C (V : Fin s → (X.G →* G2 l)) (ρ : Fin s → (Y.G →* G2 l)) (hY : Fin s → HE.GK K → Qpa p), X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a →
  Cor p l X ⟨Y.F, ∅⟩ C → (∀ i, Hlu p l 𝒪 jp ⟨Y.F, ∅⟩ (ρ i) (hY i)) → (∀ w, w ≠ ⊤ → (Gd Y.F Y.S w ↔ ∀ i, HasUnitFrobeniusTrace p l 𝒪 Y (ρ i) w)) →
  (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → ∀ i, V i g = ρ i g') → P p l K 𝒪 jp X Y s V hY
def PuO : Prop := HZu fun p l _ _ _ _ _ 𝒪 _ X _ _ V _ => ∃ w, Gd X.F X.S w ∧ ∀ i, HasUnitFrobeniusTrace p l 𝒪 X (V i) w
def PuZ : Prop := HZu fun p l _ _ K _ _ 𝒪 jp X Y s V hY => ∀ (hX : Fin s → HE.GK K → Qpa p) δ (w₀ : ValuationSubring (HE.Cl K)) (χ : (Option (Fin s) → Qpa p) →+ AddCircle (1 : ℚ)), (∀ i, Hlu p l 𝒪 jp X (V i) (hX i)) →
  (∀ w i, Gd X.F X.S w → HasUnitFrobeniusTrace p l 𝒪 X (V i) w) → IsDegreeCharacter p δ → w₀ ≠ ⊤ → ¬ Gd Y.F Y.S w₀ → IsOpen (χ.ker : Set (Option (Fin s) → Qpa p)) →
  (∀ g ∈ Y.G, HE.act g w₀ = w₀ → χ (fun o => o.elim (δ g) (hY · g)) = 0) → ∃ w, w ≠ ⊤ ∧ ¬ Gd X.F X.S w ∧ ∀ g ∈ X.G, HE.act g w = w → χ (fun o => o.elim (δ g) (hX · g)) = 0
def PuB : Prop := ∀ (p : ℕ) [Fact p.Prime] (I J : Type) [Fintype I] [Fintype J] (Λ : AddSubgroup (I → Qpa p)) (M : J → AddSubgroup (I → Qpa p)), IsCompact (Λ : Set (I → Qpa p)) →
  (∀ χ : (I → Qpa p) →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (I → Qpa p)) → Λ ≤ χ.ker → ∃ j, M j ≤ χ.ker) → (∃ j, Λ.relIndex (M j) ≠ 0 ∧ Λ.relIndex (M j) ≤ Fintype.card J) ∧
  ∀ χ : (I → Qpa p) →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (I → Qpa p)) → Λ ≤ χ.ker → ∃ j, M j ≤ χ.ker ∧ Λ.relIndex (M j) ≠ 0
def PuL : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ lg : Qpa p → Qpa p, (∀ u x, ‖u‖ = 1 → (Luu p u x ↔ x = lg u)) ∧ (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → lg (u * v) = lg u + lg v) ∧
  (∀ u, ‖u‖ = 1 → (lg u = 0 ↔ IsOfFinOrder u)) ∧ (∀ u, ‖u - 1‖ ≤ ‖(p : Qpa p)‖ ^ 2 → ‖lg u‖ = ‖u - 1‖) ∧ ∀ (L : IntermediateField ℚ_[p] (Qpa p)), ∀ u ∈ L, ‖u‖ = 1 → lg u ∈ L
def PuE : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (jp : EllAdicAlgClosure l ≃+* Qpa p) E a Fd em (O : Type) [CommRing O] (h : O →+* RamifiedWittVector p E (kF (K := K) p)), (∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1) → Eis p E →
  IsEmbeddingOverResidueMap p l E a 𝒪 r₀ Fd em → FiniteDimensional ℚ Fd → 1 ≤ a → Function.Injective h → (∀ x, x ∈ h.range ↔ fr p E _ a x = x) → ∃ j : O →+* Qpa p, (∀ x (n : ℕ), (p : O) ^ n ∣ x ↔ ‖j x‖ ≤ ‖(p : Qpa p)‖ ^ n) ∧
    (∀ x, ∀ y ∈ 𝒪, y ∈ Fd → h x = em y → j x = jp y) ∧ ∀ x (y : 𝒪), pw p E _ ∣ h x - tc p E (r₀ y) → ‖j x - jp y‖ < 1
def EmbeddingRingFirstReduction : Prop := W4 → EmL → PuE
def EmbeddingRingSecondReduction : Prop := CharactersGeometricallyFinite → MoreConstantsStatement → PuL → PuC
def EmbeddingRingThirdReduction : Prop := FrobeniusElementsExist₃ → MoreConstantsStatement → CoversAndCorrespondences → PlacesOverSetAndGoodFrobenius → PuL → PuQ
def EmbeddingRingFourthReduction : Prop := AffineCurveCorrespondences.RepresentationFamilyFiniteSet → KummerElementUnitRootCharacter → W4 → EmL → FrobeniusElementsExist₃ → MoreConstantsStatement → PuL → PuE → PuC → PuQ → PuH
def EmbeddingRingFifthReduction : Prop := AffineCurveCorrespondences.RepresentationFamilyFiniteSet → FrameAtPlaceOfCover → ConstantFixesQuotient → PdN → PuL → PuE → PuC → PuH → PuQ → PuN
def EmbeddingRingOfTraceFormula : Prop := CocyclesFiniteDimConjExists → TraceFormulaAsLSeries → InvariantsGiveDenominator → TripodCharacterSums.FrobeniusInertiaRelation → PlacesBasicProperties → PuD
def EmbeddingRingZerosReduction : Prop := AffineCurveCorrespondences.RepresentationFamilyFiniteSet → OrdinaryEulerProductStatement → PowersToFiniteLevelCharacters → PuC → PuD → ZerosAtOne → PuO
def EmbeddingRingSixthReduction : Prop := AffineCurveCorrespondences.RepresentationFamilyFiniteSet → OrdinaryEulerProductStatement → PowersToFiniteLevelCharacters → W4 → EmL → PuL → PuE → PuC → PuD → ZerosAtOne → PuZ

end

end FermatCoverSystems
end G
end PadicSections
