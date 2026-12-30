import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroNumberField

open B

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def KernelMarkedClosure {n : ℕ} (F : Subgroup E) (c : Fin n → F) (i : Fin n) : Subgroup F :=
  (Subgroup.zpowers (c i)).topologicalClosure

def Keeps {n : ℕ} (π : E →* G) (c : Fin n → π.ker) : Prop :=
  ∀ (e : E) (i : Fin n), ∃ f : π.ker,
    (fun x : π.ker => e * (x : E) * e⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker) =
      (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker)

def IsMarkedKernelTypeZero (l : ℕ) {n : ℕ} (F : Subgroup E') (c' : Fin n → F) : Prop :=
  ∃ (p : ℕ) (k : Type) (_ : Field k), p.Prime ∧ p ≠ l ∧ CharP k p ∧ IsAlgClosed k ∧
    (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
    ∃ a : Fin n → Option k, HR.PtNorm a ∧ ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* F, HR.Mark F c' l a al

def IsMatchWithExponent {n : ℕ} (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (g : G) (be : π.ker ≃ₜ* π'.ker) (q : ℕ) : Prop :=
  ∃ (e : E) (e' : E'), π e = g ∧ π' e' = g ∧
    (∀ x y : π.ker, (y : E) = e * (x : E) * e⁻¹ → (be y : E') = e' * (be x : E') * e'⁻¹) ∧
    (∀ i, ∃ f : π'.ker, (KernelMarkedClosure π.ker c i).map be.toMulEquiv.toMonoidHom =
      MulAut.conj f • KernelMarkedClosure π'.ker c' i) ∧
    ∀ i : Fin n, i.1 = 0 →
      (∃ f : π'.ker, be (c i) = f * c' i * f⁻¹) ∧
      ∃ f : π'.ker, e' * (c' i : E') * e'⁻¹ = (f : E') * ((c' i : E') ^ q) * (f : E')⁻¹

def CentralisingLiftSet (π : E →* G) (π' : E' →* G) : Set G :=
  {g | ∃ (e : E) (e' : E'), π e = g ∧ π' e' = g ∧ (∀ x ∈ π.ker, e * x * e⁻¹ = x) ∧
    ∀ x ∈ π'.ker, e' * x * e'⁻¹ = x}

def Den (π : E →* G) (π' : E' →* G) (DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ)) [TopologicalSpace G]
    (G0 : Subgroup G) : Prop :=
  ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → ∀ g ∈ G0, ∃ t ∈ DD, ∃ j : ℕ, 1 ≤ j ∧
    ∃ i ∈ CentralisingLiftSet π π', g⁻¹ * t.1 ^ j * i ∈ N

def Gen (π : E →* G) (π' : E' →* G) (DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ)) [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  (Subgroup.closure ((fun t => t.1) '' DD ∪ CentralisingLiftSet π π')).topologicalClosure = ⊤

variable {K : Type} [Field K]

def nrm (u : ValuationSubring (HE.Cl K)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below u))

def FrobeniusMatches {n : ℕ} (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (S : Set (ValuationSubring K)) : Set (HE.GK K × (π.ker ≃ₜ* π'.ker) × ℕ) :=
  {t | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.FrobAt t.1 u ∧ t.2.2 = nrm u ∧
    IsMatchWithExponent π π' c c' t.1 t.2.1 t.2.2}

def Hyp (l : ℕ) {n : ℕ} (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (S : Set (ValuationSubring K)) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Continuous π' ∧ Function.Surjective π' ∧
  Keeps π c ∧ Keeps π' c' ∧ IsMarkedKernelTypeZero l π'.ker c' ∧ S.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ (g : HE.GK K) (be : π.ker ≃ₜ* π'.ker), HE.FrobAt g u ∧ IsMatchWithExponent π π' c c' g be (nrm u)

end GenusZeroNumberField

def Nf0Each : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
  (S : Set (ValuationSubring K)), GenusZeroNumberField.Hyp l π π' c c' S →
  ∀ t ∈ GenusZeroNumberField.FrobeniusMatches π π' c c' S, ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = t.2.1 x

def Nf0Core : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
  (S : Set (ValuationSubring K)), GenusZeroNumberField.Hyp l π π' c c' S →
  ∃ Ps : E ≃ₜ* E', ∀ e, π' (Ps e) = π e

def GenusZeroMatchExtension : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n →
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' → GenusZeroNumberField.IsMarkedKernelTypeZero l π'.ker c' →
  ∀ DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ), (∀ t ∈ DD, 2 ≤ t.2.2 ∧ GenusZeroNumberField.IsMatchWithExponent π π' c c' t.1 t.2.1 t.2.2) →
  ∀ G0 : Subgroup G, IsOpen (G0 : Set G) → G0.Normal → GenusZeroNumberField.Den π π' DD G0 → GenusZeroNumberField.Gen π π' DD →
  ∀ t ∈ DD, (∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = t.2.1 x) ∧
    ∀ t' ∈ DD, ∃ f : π'.ker, ∀ x, t'.2.1 x = f * t.2.1 x * f⁻¹

def Nf0Nrm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → 2 ≤ GenusZeroNumberField.nrm u

def Nf0Off : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S

def Nf0DenL : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
  (S : Set (ValuationSubring K)), GenusZeroNumberField.Hyp l π π' c c' S →
  ∃ G0 : Subgroup (HE.GK K), IsOpen (G0 : Set (HE.GK K)) ∧ G0.Normal ∧ GenusZeroNumberField.Den π π' (GenusZeroNumberField.FrobeniusMatches π π' c c' S) G0

def Nf0GenL : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
  (S : Set (ValuationSubring K)), GenusZeroNumberField.Hyp l π π' c c' S → GenusZeroNumberField.Gen π π' (GenusZeroNumberField.FrobeniusMatches π π' c c' S)

theorem nf0Each_of (h : GenusZeroMatchExtension) (hq : Nf0Nrm) (hd : Nf0DenL) (hg : Nf0GenL) : Nf0Each := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' c c' S hH t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := id hH
  have hDD : ∀ t ∈ GenusZeroNumberField.FrobeniusMatches π π' c c' S, 2 ≤ t.2.2 ∧ GenusZeroNumberField.IsMatchWithExponent π π' c c' t.1 t.2.1 t.2.2 := by
    rintro t ⟨u, hu, -, -, hq', hm⟩
    exact ⟨hq' ▸ hq K u hu, hm⟩
  obtain ⟨G0, hG0, hG0n, hD⟩ := hd l n hl hn K E E' π π' c c' S hH
  exact (h l n hl hn (HE.GK K) E E' π π' h1 h2 h3 h4 c c' h5 h6 h7 _ hDD G0 hG0 hG0n hD
    (hg l n hl hn K E E' π π' c c' S hH) t ht).1

theorem nf0Core_of_each (h : Nf0Each) (hu : Nf0Off) : Nf0Core := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' c c' S hH
  obtain ⟨u, hu1, hu2⟩ := hu K S hH.2.2.2.2.2.2.2.1
  obtain ⟨g, be, hg, hm⟩ := hH.2.2.2.2.2.2.2.2 u hu1 hu2
  obtain ⟨Ps, hPs, -⟩ := h l n hl hn K E E' π π' c c' S hH (g, be, GenusZeroNumberField.nrm u) ⟨u, hu1, hu2, hg, rfl, hm⟩
  exact ⟨Ps, hPs⟩

end G
end PadicSections
