import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.ComplexRepresentations

namespace PadicSections.G.ProfiniteSystemConjugacy

open PadicSections.G.RepresentationTraceConjugacy

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def subgroupOverOpenSubgroup (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (E' : Subgroup E) : Subgroup G :=
  (E'.map (QuotientGroup.mk' F)).comap d

open Classical in
noncomputable def trOn {H : Type} [Group H] (E' : Subgroup H) {n : ℕ}
    (r : E' →* GL (Fin n) ℂ) (e : H) : ℂ :=
  if h : e ∈ E' then tr r ⟨e, h⟩ else 0

def act (U : Subgroup E) [U.Normal] (e : E) (be : U →* ℂˣ) : U →* ℂˣ :=
  be.comp (MulAut.conjNormal (H := U) e⁻¹).toMonoidHom

structure Sys (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E) (F0 : Subgroup E) :
    Prop where
  over_d : ∀ g, (QuotientGroup.mk' F) (c g) = d g
  pw : ∀ (g : G) (a : ℕ), IsConjBySubgroup F (c (g ^ a)) ((c g) ^ a)
  eq : ∀ s g : G, IsConjBySubgroup F (c (s * g * s⁻¹)) (c s * c g * (c s)⁻¹)
  le : F0 ≤ F
  isOpen : IsOpen ((F0.subgroupOf F : Subgroup F) : Set F)
  normal : F0.Normal
  ch : ∀ E' : Subgroup E, IsOpen (E' : Set E) → F ≤ E' → ∀ V : OpenKernelComplexRep E',
    ∃ rh : OpenKernelComplexRep (subgroupOverOpenSubgroup F d E'),
      (∀ g : subgroupOverOpenSubgroup F d E', tr rh.r g = trOn E' V.r (c g)) ∧
      (NoInv V.r {x : E' | (x : E) ∈ F0} → NoInv rh.r {g : subgroupOverOpenSubgroup F d E' | d g = 1})

structure Lvl (F U : Subgroup E) : Prop where
  le : U ≤ F
  isOpen : IsOpen ((U.subgroupOf F : Subgroup F) : Set F)
  normal : U.Normal

def Ext (F U : Subgroup E) (be : U →* ℂˣ) (y : E) : Prop :=
  ∃ O : Subgroup E, IsOpen (O : Set E) ∧ y ∈ O ∧ O ⊓ F = U ∧ ∃ ch : O →* ℂˣ,
    IsOpen (ch.ker : Set O) ∧ ∀ (u : O) (hu : (u : E) ∈ U), ch u = be ⟨u, hu⟩

def Pack (F U : Subgroup E) [U.Normal] (s b : ℕ) (X : Subgroup (U →* ℂˣ)) : Prop :=
  (∃ gen : Fin s → (U →* ℂˣ), Subgroup.closure (Set.range gen) = X) ∧
  (∀ e : E, ∀ be ∈ X, act U e be ∈ X) ∧
  (∃ m : ℕ, 1 ≤ m ∧ (∀ q : ℕ, q.Prime → q ∣ m → b < q) ∧ ∀ be ∈ X, be ^ m = 1) ∧
  ∀ be ∈ X, Ext F U be 1

def Reg (F : Subgroup E) (DD : Set E) : Prop :=
  ∀ Ut : Subgroup E, IsOpen (Ut : Set E) → Ut.Normal →
    ∃ U : Subgroup E, Lvl F U ∧ U ≤ Ut ∧ ∃ _ : U.Normal,
      ∀ Ps : Finset E, (Ps : Set E) ⊆ DD → ∃ s : ℕ, ∀ M b : ℕ, 1 ≤ M →
        ∃ r : ℕ, r % M = 1 % M ∧ ∃ X : Subgroup (U →* ℂˣ), Pack F U s b X ∧
          ∀ ps ∈ Ps, ∃ be ∈ X, (∀ f ∈ F, act U f be = be → f ∈ U) ∧ Ext F U be (ps ^ r)

def Den (c : G → E) (DD : Set E) : Prop := Dense {g : G | c g ∈ DD}

def Gen [IsTopologicalGroup G] (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) : Prop :=
  ∃ g0 : G, (Subgroup.closure (insert g0 {g : G | d g = 1})).topologicalClosure = ⊤

end PadicSections.G.ProfiniteSystemConjugacy

namespace PadicSections

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy

def G.ProfiniteSystemConjugateToHom : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal],
    IsClosed (F : Set E) → commutator E ≤ F → ∀ d : G →* E ⧸ F, Continuous d →
    ∀ (c : G → E) (F0 : Subgroup E) (DD : Set E), Sys F d c F0 →
    (∀ f ∈ F, ∀ e ∈ DD, f * e * f⁻¹ ∈ DD) → Den c DD → Gen F d → Reg F DD →
    ∃ om : G →* E, Continuous om ∧ (∀ g, IsConjBySubgroup F (c g) (om g)) ∧ F0 ≤ d.ker.map om ∧
      ∀ om' : G →* E, Continuous om' → (∀ g, IsConjBySubgroup F (c g) (om' g)) →
        ∃ f ∈ F, ∀ g, om' g = f * om g * f⁻¹

end PadicSections
