import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.EmbeddingRing
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.WittVectorEmbedding

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences FunctionFieldLFunctionRoots

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (N : ℕ) (𝒪 : ValuationSubring (EllAdicAlgClosure 2)) (jp : EllAdicAlgClosure 2 ≃+* Qpa p) (C : Subgroup (G0 p × G0 p)) (Y : Cv (K0 p))
def IsConjugateVia (σ : RingAut (Ω0 p)) (g' g₀ : G0 p) : Prop := ∀ x, g' (σ x) = σ (g₀ x)
def Pkb (ρ : Y.G →* G2 2) (σ : RingAut (Ω0 p)) (F : IntermediateField (K0 p) (Ω0 p)) (V : F.fixingSubgroup →* G2 2) (h : G0 p → Qpa p) : Prop := Hlu p 2 𝒪 jp ⟨F, ∅⟩ V h ∧
  ∀ g : F.fixingSubgroup, ∃ (g' : G0 p) (g₀ : Y.G), (g.1, g') ∈ C ∧ IsConjugateVia p σ g' g₀.1 ∧ V g = ρ g₀
def Prr (ρ' ρ'' : Y.G →* G2 2) : Prop := (∃ β : EllAdicAlgClosure 2 →+* EllAdicAlgClosure 2, ∀ g, tr 2 ρ'' g = β (tr 2 ρ' g)) ∧ ∀ w : ValuationSubring (Ω0 p),
  (w.valuation (yy p - 1) < 1 → HasUnitFrobeniusTrace p 2 𝒪 Y ρ' w ∧ ¬ HasUnitFrobeniusTrace p 2 𝒪 Y ρ'' w) ∧ (1 < w.valuation (yy p) → HasUnitFrobeniusTrace p 2 𝒪 Y ρ'' w)
variable {r : ℕ} (ρ : Fin r → (Y.G →* G2 2)) (hY : Fin r → G0 p → Qpa p)
def IsTripodSystemFamily : Prop := Y.IsAdmissibleCurve p 256 ∧ IsTripodCoordinate p Y 256 (yy p) ∧ (∀ ν, Hlu p 2 𝒪 jp Y (ρ ν) (hY ν) ∧ ∀ g : Y.G, g.1 ∈ OrbifoldTripodKernel p N → ρ ν g = 1) ∧ ∃ ν' ν'', Prr p 𝒪 Y (ρ ν') (ρ ν'')
def IsCorrespondingPlaceOver (w x : ValuationSubring (Ω0 p)) (F₁ : IntermediateField (K0 p) (Ω0 p)) : Prop := FiniteDimensional (K0 p) F₁ ∧ x ≠ ⊤ ∧ (∀ g ∈ DecompositionGroupOver F₁ x, (HE.InertAt g x → (g, 1) ∈ C) ∧ ∃ g', (g, g') ∈ C ∧ HE.act g' w = w) ∧
  ∀ (δ : G0 p → Qpa p) (e s : ℕ) (σ : Fin s → RingAut (Ω0 p)) (ν : Fin s → Fin r) (F : Fin s → IntermediateField (K0 p) (Ω0 p)) (V : ∀ j, (F j).fixingSubgroup →* G2 2) (h : Fin s → G0 p → Qpa p), IsDegreeCharacter p δ →
    (∀ j, IsUnramifiedPlaceFixingMap p N w (256 * 2 ^ e) (σ j) ∧ Pkb p 𝒪 jp C Y (ρ (ν j)) (σ j) (F j) (V j) (h j)) → ∀ g ∈ DecompositionGroupOver F₁ x, (∀ j, g ∈ (F j).fixingSubgroup) →
    ∃ g₁ ∈ DecompositionOverFiniteField p w (256 * 2 ^ e), δ g₁ = δ g ∧ ∀ j g₀, IsConjugateVia p (σ j) g₁ g₀ → h j g = hY (ν j) g₀
def IsPartner₂ (T : Set (Fin r)) (u S : Ω0 p) : Prop := ∃ (σ π : RingAut (Ω0 p)) (x : ValuationSubring (Ω0 p)) (U : Subgroup (G0 p)), IsTowerSelfMap p N σ ∧ σ (yy p) = u ∧ π (yy p) = S ∧ (∀ c : Ω0 p, c ^ p ^ 2 = c → π c = c) ∧
  IsOpen (U : Set (G0 p)) ∧ (x.valuation S < 1 ∨ x.valuation (S - 1) < 1) ∧ ∀ ν ∈ T, ∃ F V h, Pkb p 𝒪 jp C Y (ρ ν) σ F V h ∧ U ≤ F.fixingSubgroup ∧
    ∀ i ∈ U, HE.InertAt i x → ∃ g₀ ∈ Y.G, IsConjugateVia p π i g₀ ∧ h i = hY ν g₀
end
def HFa (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (_ : ValuationSubring (EllAdicAlgClosure 2)) (_ : EllAdicAlgClosure 2 ≃+* Qpa p) (Y : Cv (K0 p)) (r : ℕ) (_ : Fin r → (Y.G →* G2 2)) (_ : Fin r → G0 p → Qpa p), Prop) : Prop :=
  HPr fun p _ N => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure 2)) (r₀ : 𝒪 →+* k0 p) (jp : EllAdicAlgClosure 2 ≃+* Qpa p) (Y : Cv (K0 p)) (r : ℕ) ρ hY, IsLocalHom r₀ → (∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1) →
    IsTripodSystemFamily p N 𝒪 jp Y ρ hY → R p N 𝒪 jp Y r ρ hY
def OrbitsArePowersOfTwo : Prop := HOd fun p _ N => ∀ (w : ValuationSubring (Ω0 p)) (F : G0 p) (e : ℕ), w.valuation (yy p - 1) < 1 → HE.Fr p F w (2 ^ e) → ∀ x ∈ OrbifoldTowerField p N, F x = x → ∃ e' : ℕ, ∀ g : G0 p, (g ^ 2 ^ e') x = x
def PsP : Prop := HFa fun p _ N 𝒪 jp Y r ρ hY => ∀ (F : IntermediateField (K0 p) (Ω0 p)) E C σ ν, FiniteDimensional (K0 p) F → Fre p N E → Cor p 2 (⟨F, ∅⟩ : Cv (K0 p)) ⟨E, ∅⟩ C → IsTowerSelfMap p N σ → ∃ F' V h, Pkb p 𝒪 jp C Y (ρ ν) σ F' V h ∧
  ∀ q ∈ C, ∀ g₀ ∈ Y.G, IsConjugateVia p σ q.2 g₀ → q.1 ∈ F'.fixingSubgroup
def PsO : Prop := HFa fun p _ N 𝒪 jp Y r ρ hY => ∀ ν w (n : ℕ), ∀ g ∈ Y.G, HE.Fr p g w n → tr 2 (ρ ν) g ∈ 𝒪 ∧ (HasUnitFrobeniusTrace p 2 𝒪 Y (ρ ν) w ↔ 𝒪.valuation (tr 2 (ρ ν) g) = 1) ∧
  (HasUnitFrobeniusTrace p 2 𝒪 Y (ρ ν) w ↔ ∀ i ∈ Y.G, HE.InertAt i w → hY ν i = 0)
def PsS : Prop := HFa fun p _ N 𝒪 jp Y r ρ hY => ∀ F C, Cro p N F C → ∀ w : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → ∃ x F₁, F ≤ F₁ ∧ IsCorrespondingPlaceOver p N 𝒪 jp C Y ρ hY w x F₁
def PsN : Prop := HFa fun p _ N 𝒪 jp Y r ρ hY => ∀ F C T, Cro p N F C → (∀ q ∈ C, q.2 ∈ Y.G) → (∀ q ∈ C, ∀ u S, IsPartner₂ p N 𝒪 jp C Y ρ hY T u S → IsPartner₂ p N 𝒪 jp C Y ρ hY T (q.2 u) (q.1 S)) ∧
  (∀ u S, IsPartner₂ p N 𝒪 jp C Y ρ hY T u S ↔ IsPartner₂ p N 𝒪 jp C Y ρ hY T u (S ^ p ^ 2)) ∧ ∀ κ, IsTowerSelfMap p N κ → κ (yy p) = 1 - yy p → (∀ ν ∈ T, ∃ ν' ∈ T, ∀ g ∈ Y.G, ∀ g₀, IsConjugateVia p κ g g₀ →
    tr 2 (ρ ν') (g ^ N) = tr 2 (ρ ν) (g₀ ^ N)) → ∀ u S, IsPartner₂ p N 𝒪 jp C Y ρ hY T u S → IsPartner₂ p N 𝒪 jp C Y ρ hY T (1 - u) (1 - S)
def OrbitsArePowersOfTwoReduction : Prop := Br → PuncturedLineSections.ExistsCommutingLift → PwL → PwZ → OrbitsArePowersOfTwo
def PsOOf : Prop := PwY → PuH → PuQ → PuN → PsO
def PsPOf : Prop := CorrespondenceConstructions → CoversAndCorrespondences → MoreConstantsStatement → PwL → PwY → PuH → PuO → PsO → PsP
def PsSOf : Prop := PlacesBasicProperties → CoversAndCorrespondences → MoreConstantsStatement → CharactersGeometricallyFinite → PwL → PwY → PwI → PwP → PwW → PwD → PuT → PuL → PuQ → PuN → PuZ → PuB → OrbitsArePowersOfTwo → PsO → PsP → PsS
def PsNOf : Prop := PwL → PwY → PwI → PuQ → PsP → PsN

end

end FermatCoverSystems
end G
end PadicSections
