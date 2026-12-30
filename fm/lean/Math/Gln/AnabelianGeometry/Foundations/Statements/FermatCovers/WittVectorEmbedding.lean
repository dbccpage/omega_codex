import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TranslationAction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TranslationAutomorphism
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Coboundaries
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ApproximateEigenvector
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TeichmullerPowers
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.EmbeddingRing

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR RamifiedWittVectors AffineCurveCorrespondences Loc FunctionFieldLFunctionRoots

noncomputable section

abbrev Pka (P : Type) [Field P] : Type := AlgebraicClosure P

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {κ P κ' P' : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  [Field κ'] [Field P'] [CharP P' p] [PerfectRing P' p] (ι : P →+* HahnSeries ℚ κ)

def DecompositionGroupOver (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) : Set (HE.GK K) := {g | g ∈ F.fixingSubgroup ∧ HE.act g w = w}
def Pea (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P) : Prop := FiniteDimensional K F ∧ RamifiedWittVectors.IsUniformiserOfSubfield F.toSubfield w t ∧
  (∀ x, (∀ g ∈ DecompositionGroupOver F w, g x = x) ↔ j x ∈ (algebraMap P (Pka P)).range) ∧ (∀ x y, j x = algebraMap P _ y → (x ∈ w ↔ 0 ≤ vv ι y) ∧ (x ∈ F → y ∈ Loc.LaurentFieldOfLevel p ι 0) ∧ (x = t → ι y = HahnSeries.single 1 1)) ∧
  ∀ (y : P) (c : ℚ), ∃ x y', j x = algebraMap P _ y' ∧ (c : WithTop ℚ) ≤ vv ι (y - y')
def WittVectorCorresponds (j : HE.Cl K →+* Pka P) (y : WittVector p (HE.Cl K)) (x : WittFractionField p P) : Prop := ∃ x₀ : WittVector p P, WittVector.map j y = WittVector.map (algebraMap P (Pka P)) x₀ ∧ x = algebraMap _ _ x₀
def IsArtinSchreierWittClass (f : ℕ) (D : Set (HE.GK K)) (j : HE.Cl K →+* Pka P) (h : HE.GK K → WittVector p (HE.Cl K)) (β : WittFractionField p P) : Prop := ∃ y x, WittVectorCorresponds p j ((WittVector.frobenius)^[f] y - y) x ∧
  (∀ g ∈ D, WittVector.map (g : HE.Cl K →+* HE.Cl K) y - y = h g) ∧ Ce p f β x
def Hca (f : ℕ) (D : Set (HE.GK K)) (h : HE.GK K → WittVector p (HE.Cl K)) : Prop := (∀ g ∈ D, (WittVector.frobenius)^[f] (h g) = h g ∧ ∀ g' ∈ D, h (g * g') = h g + h g') ∧
  ∀ N : ℕ, ∃ V : Set (HE.GK K), IsOpen V ∧ 1 ∈ V ∧ ∀ g ∈ V ∩ D, (p : WittVector p (HE.Cl K)) ^ N ∣ h g
def CarriesPlaceAndDecomposition (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (F' : IntermediateField K (HE.Cl K)) (w' : ValuationSubring (HE.Cl K)) (π : RingAut (HE.Cl K)) (τ : HE.GK K → HE.GK K) : Prop :=
  (∀ x, π x ∈ w' ↔ x ∈ w) ∧ ∀ g' ∈ DecompositionGroupOver F' w', τ g' ∈ DecompositionGroupOver F w ∧ ∀ x, π (τ g' x) = g' (π x)
def InducesLocalFieldMap (j : HE.Cl K →+* Pka P) (j' : HE.Cl K →+* Pka P') (π : RingAut (HE.Cl K)) (g : P →+* P') : Prop := ∀ x y, j x = algebraMap P _ y → j' (π x) = algebraMap P' _ (g y)
end

def WittEmbeddingFirstProperty : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (a : ℕ), Nat.card κ = p ^ a → FiniteDimensional K F → (∀ c : HE.Cl K, c ^ p ^ a = c → ∀ g ∈ DecompositionGroupOver F w, g c = c) → (∃ g ∈ F.fixingSubgroup, HE.Fr p g w a) → RamifiedWittVectors.IsUniformiserOfSubfield F.toSubfield w t →
  ∃ j, Pea p ι F w t j
def WittEmbeddingSecondProperty : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  (∀ h, Hca p f (DecompositionGroupOver F w) h → ∃ β ∈ WittDigitsVanishBelow p 0, IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β) ∧ (∀ c, (WittVector.frobenius)^[f] c = c → ∃ x, WittVectorCorresponds p j c x) ∧ (∀ x ∈ WittDigitsVanishBelow p 0, (fb p)^[f] x = x → ∃ c, WittVectorCorresponds p j c x) ∧
  ∀ h β, IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β → (∀ N : ℕ, CongruentModFrobeniusCoboundary p f N β 0 ↔ ∀ g ∈ (DecompositionGroupOver F w), (p : WittVector p (HE.Cl K)) ^ N ∣ h g) ∧ ∀ h' β' c x, IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h' β' → (WittVector.frobenius)^[f] c = c → WittVectorCorresponds p j c x → IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j (fun g => c * h g + h' g) (x * β + β')
def WittEmbeddingWord : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  ∀ (σ : RingAut (HE.Cl K)) (τ : HE.GK K → HE.GK K) z, ι z = HahnSeries.single 1 1 → (∀ c ∈ HE.kSet (K := K) p, σ c = c) → (∀ x, σ x ∈ w ↔ x ∈ w) → (∀ g ∈ (DecompositionGroupOver F w), τ g ∈ (DecompositionGroupOver F w) ∧ ∀ x, σ (τ g x) = g (σ x)) →
  IsSeparable F (σ t) → w.valuation (σ t - t) ≤ w.valuation t ^ 2 → ∃ a, j (σ t) = algebraMap P _ (z + a) ∧ IsDeepLevelZero p ι 2 a ∧ ∀ h β β', IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β → IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j (h ∘ τ) β' → IsTranslationAction p ι f z a β β'
def WittEmbeddingLargerField : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p] [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  ∀ F' t' (m : ℕ) j', F ≤ F' → t' ^ m = t → Pea p ι' F' w t' j' → ∃ (e : κ →+* κ') (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P'), (∀ x r, (ι' (g x)).coeff (m * r) = e ((ι x).coeff r)) ∧ ActsOnDigits p g W ∧
  (∀ y x, WittVectorCorresponds p j y x → WittVectorCorresponds p j' y (W x)) ∧ ∀ h β (n : ℕ), IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β → IsArtinSchreierWittClass p f (DecompositionGroupOver F' w) j' h (W β) ∧ IsArtinSchreierWittClass p (f * n) (DecompositionGroupOver F' w) j' h (∑ i ∈ Finset.range n, (fb p)^[f * i] (W β))
def TracesInertiaSeparableElements : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  (∀ h β, IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β → IsArtinSchreierWittClass p 1 (DecompositionGroupOver F w) j (fun g => ∑ i ∈ Finset.range f, (WittVector.frobenius)^[i] (h g)) β) ∧ (∀ h β (N : ℕ), IsArtinSchreierWittClass p 1 (DecompositionGroupOver F w) j h β →
  (CongrModFrobeniusSubOneRegular p ι N β 0 ↔ ∀ g ∈ (DecompositionGroupOver F w), HE.InertAt g w → (p : WittVector p (HE.Cl K)) ^ N ∣ h g)) ∧ ∀ x y, j x = algebraMap P _ y → IsSeparable F x → y ∈ Loc.LaurentFieldOfLevel p ι 0
def Pga : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p] [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  ∀ F' w' t' j' π τ, Pea p ι' F' w' t' j' → CarriesPlaceAndDecomposition F w F' w' π τ → ∃ e g W, ScalesValuation ι ι' e g ∧ ActsOnDigits p g W ∧ InducesLocalFieldMap j j' π g ∧
  ∀ h β, IsArtinSchreierWittClass p f (DecompositionGroupOver F w) j h β → IsArtinSchreierWittClass p f (DecompositionGroupOver F' w') j' (fun g' => WittVector.map (π : HE.Cl K →+* HE.Cl K) (h (τ g'))) (W β)
def Pha : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p] [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (j : HE.Cl K →+* Pka P), 1 ≤ f → (∀ c : HE.Cl K, c ^ p ^ f = c → c ∈ F) → Pea p ι F w t j →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p] [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  ∀ F' w' t' j' e g z, Pea p ι' F' w' t' j' → ScalesValuation ι ι' e g → ι z = HahnSeries.single 1 1 → algebraMap P' (Pka P') (g z) ∈ j'.range → (∃ π τ, CarriesPlaceAndDecomposition F w F' w' π τ ∧ InducesLocalFieldMap j j' π g) ∧
  ∀ π e' g', InducesLocalFieldMap j j' π g → InducesLocalFieldMap j j' π g' → ScalesValuation ι ι' e' g' → g' = g

section
variable (p l : ℕ) [Fact p.Prime] [Fact l.Prime] {K : Type} [Field K] [CharP K p] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
def Wqa (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (jp : EllAdicAlgClosure l ≃+* Qpa p) (c : WittVector p (HE.Cl K)) (x : Qpa p) : Prop := ∃ a : ℕ → kF (K := K) p, (∀ r, c.coeff r = (a r : HE.Cl K) ^ p ^ r) ∧ HasSum (fun r => (p : Qpa p) ^ r * jp (θ (a r))) x
def FrobeniusFixedWittImage (f : ℕ) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (jp : EllAdicAlgClosure l ≃+* Qpa p) : Set (Qpa p) := {x | ∃ c, (WittVector.frobenius)^[f] c = c ∧ Wqa p l θ jp c x}
def IsPadicArtinSchreierWittClass (f : ℕ) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (jp : EllAdicAlgClosure l ≃+* Qpa p) (D : Set (HE.GK K)) (j : HE.Cl K →+* Pka P) (h : HE.GK K → Qpa p) (β : WittFractionField p P) : Prop := ∃ h', IsArtinSchreierWittClass p f D j h' β ∧ ∀ g ∈ D, Wqa p l θ jp (h' g) (h g)
end

def FrobeniusFixedWittImageProperties : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ jp : EllAdicAlgClosure l ≃+* Qpa p, (∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1) →
  ∀ f : ℕ, 1 ≤ f → (∀ x, x ∈ FrobeniusFixedWittImage p l f θ jp ↔ x ∈ IntermediateField.adjoin ℚ_[p] {ζ : Qpa p | ζ ^ p ^ f = ζ} ∧ ‖x‖ ≤ 1) ∧ ∀ c, (WittVector.frobenius)^[f] c = c → (∃! x, Wqa p l θ jp c x) ∧ ∀ x, Wqa p l θ jp c x → (∀ N : ℕ, (p : WittVector p (HE.Cl K)) ^ N ∣ c ↔ ‖x‖ ≤ ‖(p : Qpa p)‖ ^ N) ∧
  ∀ c' x', (WittVector.frobenius)^[f] c' = c' → Wqa p l θ jp c' x' → Wqa p l θ jp (c - c') (x - x') ∧ Wqa p l θ jp (c * c') (x * x')
def FermatWittEmbeddingFirstReduction : Prop := CompletionAfterTameRoot → WittEmbeddingFirstProperty
def FermatWittEmbeddingSecondReduction : Prop := DD → Loc.DeepIsCoboundary → WittEmbeddingSecondProperty
def FermatWittEmbeddingThirdReduction : Prop := WittEmbeddingSecondProperty → TracesInertiaSeparableElements → Pga → WittEmbeddingWord
def FermatWittEmbeddingFourthReduction : Prop := Pga → WittEmbeddingLargerField

end

end FermatCoverSystems
end G
end PadicSections
