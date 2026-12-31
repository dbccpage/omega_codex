import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassMaps.Statement

namespace AbsoluteGrothendieck.VirtualSectionRetraction
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections AbsoluteGrothendieck.ProfiniteClassMaps MeasureTheory Pointwise
noncomputable section

class Pf (P : Type) [Group P] [TopologicalSpace P] : Prop extends IsTopologicalGroup P, CompactSpace P,
  T2Space P, TotallyDisconnectedSpace P

section
variable {P G : Type} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]
structure VirtualSection (Q : Set G → Prop) (res : P →* G) (C : Subgroup G → G → Set P) : Prop where
  cls : ∀ H : Subgroup G, Q H → ∀ h ∈ H, ∃ d0, res d0 = h ∧
    C H h = {d | ∃ e, res e ∈ H ∧ d = e * d0 * e⁻¹}
  lc : ∀ H : Subgroup G, Q H → ∀ U : Subgroup P, U.Normal →
    IsOpen (U : Set P) → IsLocallyConstant fun h : H => C H h * (U : Set P)
  v1 : ∀ H : Subgroup G, Q H → ∀ χ : H.comap res → ℂ, IsOpenKernelCharacter χ →
    ∃ θ : H → ℂ, VCh θ ∧ ∀ (h : H) (d : H.comap res), (d : P) ∈ C H h → χ d = θ h
  v2 : ∀ H : Subgroup G, Q H → ∀ h ∈ H, ∀ d ∈ C H h, ∀ j : ℕ, 0 < j → d ^ j ∈ C H (h ^ j)
  v4 : ∀ H' H : Subgroup G, Q H' → Q H → H' ≤ H → ∀ h ∈ H', C H' h ⊆ C H h
  v5 : ∀ H : Subgroup G, Q H → ∀ h ∈ H, ∀ d ∈ C H h, ∀ e : P,
    e * d * e⁻¹ ∈ C (H.map (MulAut.conj (res e)).toMonoidHom) (res e * h * (res e)⁻¹)
def OO (H : Subgroup G) : Set G := {h | h ∈ H ∧ ∀ z, z * h = h * z → z ∈ H}
def cp (res : P →* G) (C0 : G → Set P) (H : Subgroup G) (h : G) : Set P :=
  {d | ∃ d1 ∈ C0 h, res d1 = h ∧ ∃ e, res e ∈ H ∧ d = e * d1 * e⁻¹}
def GraphClosureFibre (res : P →* G) (C0 : G → Set P) (H : Subgroup G) (h : G) : Set P :=
  {d | (h, d) ∈ closure {x : G × P | x.1 ∈ OO H ∧ x.2 ∈ cp res C0 H x.1}}
def ConjugateCharacterRestrictions (q : ℕ) (H N : Subgroup G) {ι : Type} [Fintype ι] (x : ι → G) (m : ι → ZMod q) (c : ZMod q) :
    Set (N → ZMod q) := {lam | ∃ ψ : G → ZMod q, IsLocallyConstantHomToAdd (fun h : H => ψ h) ∧
      lam = fun u : N => ∑ a, m a * ψ ((x a)⁻¹ * u * x a) - c * ψ u}
def PsiAt (q : ℕ) (H N : Subgroup G) : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → G) (m : ι → ZMod q)
  (c : ZMod q), (∀ a, x a ∉ H) → c ≠ 0 → (ConjugateCharacterRestrictions q H N x m c).Infinite
variable (G)
def Psi0 : Prop := ∀ q : ℕ, q.Prime → ∀ N0 : Subgroup G, N0.Normal → IsOpen (N0 : Set G) →
  ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ N0 ∧ PsiAt q N N
def Psi : Prop := ∀ q : ℕ, q.Prime → ∀ H N : Subgroup G, IsOpen (H : Set G) → N.Normal →
  IsOpen (N : Set G) → N ≤ H → PsiAt q H N
end

def AdamsPreservesVirtualCharacter : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (θ : P → ℂ) (j : ℕ),
  0 < j → VCh θ → VCh fun d => θ (d ^ j)
def SeparationProperty : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (U : Subgroup P), U.Normal →
  IsOpen (U : Set P) → ∃ S : Set (P → ℂ), S.Finite ∧ (∀ χ ∈ S, IsOpenKernelCharacter χ ∧ ∀ d, ∀ u ∈ U, χ (d * u) = χ d) ∧
    ∀ d d', (∀ χ ∈ S, χ d = χ d') → ∃ e, ∃ u ∈ U, d' = e * d * e⁻¹ * u
def AdditiveRespectsLinearRelations : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (φ : (P → ℂ) → ℂ),
  (∀ θ η, VCh θ → VCh η → φ (θ + η) = φ θ + φ η) → ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ)
  (θ : ι → P → ℂ), (∀ i ∈ s, VCh (θ i)) → (∀ d, ∑ i ∈ s, c i * θ i d = 0) → ∑ i ∈ s, c i * φ (θ i) = 0
open Classical in
def InductionFromOpenSubgroup : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (V : Subgroup P) (χ : V → ℂ),
  IsOpen (V : Set P) → IsOpenKernelCharacter χ → IsOpenKernelCharacter fun d : P =>
    ∑ᶠ y : P ⧸ V, if h : y.out⁻¹ * d * y.out ∈ V then χ ⟨_, h⟩ else 0
open Classical in
def RiemannLebesgueLinearCharacters : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] [MeasurableSpace P] [BorelSpace P]
  (μ : Measure P) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (q : ℕ) [Fact q.Prime] (V : Subgroup P)
  (Ψ : P → ℂ) (B ε : ℝ), IsOpen (V : Set P) → AEStronglyMeasurable Ψ μ → (∀ g, ‖Ψ g‖ ≤ B) → 0 < ε →
  Set.Finite {lam : V → ZMod q | IsLocallyConstantHomToAdd lam ∧
    ε ≤ ‖∫ g, Ψ g * (if h : g ∈ V then ex q (lam ⟨g, h⟩) else 0) ∂μ‖}
def RetractionEvaluationProfinite : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (Φ : (P → ℂ) → G → ℂ), Continuous res → Function.Surjective res → Lam res Φ →
  ∃ C0, IsVirtualSection res C0 ∧ ∀ θ, VCh θ → ∀ g, ∀ d ∈ C0 g, θ d = Φ θ g

def KummerCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k], Psi0 (GG k)
def TransferProperties : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G], Psi0 G → Psi G
def ComplementCoveredByInfiniteIndex : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G], Psi G → ∀ H : Subgroup G,
  IsOpen (H : Set G) → ∃ S : Set (Subgroup G), S.Finite ∧ (∀ K ∈ S, IsClosed (K : Set G) ∧ K.index = 0) ∧
    ∀ h ∈ H, h ∉ OO H → ∃ K ∈ S, h ∈ K
def DensityStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G], Psi G → ∀ H N : Subgroup G,
  IsOpen (H : Set G) → N.Normal → IsOpen (N : Set G) → N ≤ H → ∀ j : ℕ, 0 < j → ∀ h ∈ H,
    ∃ u ∈ N, (h * u) ^ j ∈ OO H

def LocalProperty : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (C0 : G → Set P), Continuous res → Function.Surjective res → IsVirtualSection res C0 →
  ∀ H : Subgroup G, IsOpen (H : Set G) → IsOpen (OO H) ∧ ∀ h ∈ OO H,
    (∃ d0 ∈ C0 h, res d0 = h ∧ cp res C0 H h = {d | ∃ e, res e ∈ H ∧ d = e * d0 * e⁻¹}) ∧
    (∀ y ∈ H, y * h * y⁻¹ ∈ OO H ∧ cp res C0 H (y * h * y⁻¹) = cp res C0 H h) ∧
    ∀ U : Subgroup P, U.Normal → IsOpen (U : Set P) →
      ∀ᶠ h' in nhds h, cp res C0 H h' * (U : Set P) = cp res C0 H h * (U : Set P)
def ClassMapConjInvariant : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (C0 : G → Set P), IsVirtualSection res C0 → ∀ y g, C0 (y * g * y⁻¹) = C0 g
def VirtualCharacterOnClassesOver : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (C0 : G → Set P), Continuous res → Function.Surjective res → IsVirtualSection res C0 → Psi G →
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ χ : H.comap res → ℂ, IsOpenKernelCharacter χ → ∃ θ : H → ℂ, VCh θ ∧
    ∀ (h : H) (d : H.comap res), (h : G) ∈ OO H → (d : P) ∈ cp res C0 H h → χ d = θ h
def VirtualSectionOpenSubgroups : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (C0 : G → Set P), Continuous res → Function.Surjective res → IsVirtualSection res C0 → Psi G →
  VirtualSection IsOpen res (GraphClosureFibre res C0) ∧ ∀ g, GraphClosureFibre res C0 ⊤ g = C0 g
def NonEigenvectorSetOpen : Prop := ∀ (P G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group G] [TopologicalSpace G]
  [Pf G] (res : P →* G) (C : Subgroup G → G → Set P), Continuous res → Function.Surjective res →
  VirtualSection IsOpen res C → ∃ C', VirtualSection IsClosed res C' ∧ ∀ g, C' ⊤ g = C ⊤ g
end
end AbsoluteGrothendieck.VirtualSectionRetraction
