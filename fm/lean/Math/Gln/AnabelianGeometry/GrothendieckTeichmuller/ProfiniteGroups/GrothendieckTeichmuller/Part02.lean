import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

def e0 (n : ℕ) : PlaneConfiguration (Fin n) := ⟨fun i => (i.1 : ℂ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩

structure ArtinConfigurationData (br : ∀ n, G (PlaneConfiguration (Fin (n + 1))) →ₜ* Hat (Br n)) : Prop where
  conn : ∀ n, PathConnectedSpace (PlaneConfiguration (Fin n))
  bij : ∀ n, Set.BijOn (br n) (ProfiniteFundamentalGroup (e0 (n + 1))) (PureBraidSubgroup (sb n))
  rel : ∀ n (τ : Equiv.Perm (Fin (n + 1))) g, br n (profinitePathMap (forgetConfiguration τ.toEmbedding) g) = br n g
  all : ∀ n b, ∃ τ : Equiv.Perm (Fin (n + 1)),
    ∃ p ∈ P (e0 _) (forgetConfiguration τ.toEmbedding (e0 _)), br n p = b
  forgetAux : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 2)), (br (n + 1) g,
    br n (profinitePathMap (forgetConfiguration Fin.castSuccEmb) g)) ∈ EraseStrandGraph n (sb (n + 1)) (sb n)
  tw : ∀ n A (b : PlaneConfiguration (Fin (n + 1))) (γ : Path b b), Turn A γ →
    IsConj (om (sb n) A.ncard) (br n (cls γ))
  tri : ∀ b γ δ, Std b γ δ → ∀ e : Fin 3 ≃ Option (Fin 2), ∃ c : Hat (Br 2),
    br 2 (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) (cls γ)) = c * sb 2 0 ^ 2 * c⁻¹ ∧
    br 2 (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) (cls δ)) = c * sb 2 1 ^ 2 * c⁻¹
  onto : ∀ n, ∀ h ∈ ProfiniteFundamentalGroup (mk (e0 n)), ∃ g ∈ ProfiniteFundamentalGroup (e0 n), profinitePathMap mk g = h
  ker : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)),
    profinitePathMap mk g = 1 ↔ br n g ∈ Set.range (zp (om (sb n) (n + 1)))
def ArtinProperty : Prop := ∃ br, ArtinConfigurationData br

abbrev AuxiliaryTeichmullerType : Type := ∀ n, G (M (Fin (n + 1))) →ₜ* ProfiniteBraidModFullTwist n

structure ArtinModuliData (ρ : AuxiliaryTeichmullerType) : Prop where
  bij : ∀ n a b, Set.BijOn (ρ n) (P a b) (AuxiliaryBraidTypeOfRank n)
  rel : ∀ n (τ : Equiv.Perm (Fin (n + 1))) a, ∃ b, ∀ g ∈ ProfiniteFundamentalGroup a,
    ρ n (profinitePathMap (fg τ.toEmbedding) g) = b * ρ n g * b⁻¹
  all : ∀ n a b, ∃ τ : Equiv.Perm (Fin (n + 1)), ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a,
    ρ n (profinitePathMap (fg τ.toEmbedding) g) = u * b * ρ n g * (u * b)⁻¹
  forgetAux : ∀ n a, ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a,
    (ρ (n + 1) g, u * ρ n (profinitePathMap (fg Fin.castSuccEmb) g) * u⁻¹) ∈ EraseStrandGraphQuotient n
  tw : ∀ n A a g, IsClusterTwist A a g → IsConj (om (sq n) A.ncard) (ρ n g)
  tri : ∀ b γ δ, Std b γ δ → ∀ e : Fin 3 ≃ Option (Fin 2), ∃ c : ProfiniteBraidModFullTwist 2, ∀ w,
    ρ 2 (profinitePathMap (fg e.toEmbedding) (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w))) = c * e3 w * c⁻¹

def Rho : Prop := ∀ br, ArtinConfigurationData br → ∃ ρ : AuxiliaryTeichmullerType, (∀ n a b, Set.BijOn (ρ n) (P a b) (AuxiliaryBraidTypeOfRank n)) ∧
  ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g)
def RhoOf : Prop := Ker → Rho
def RhoM : Prop := Ker → Rho → ArtinProperty → ∃ ρ, ArtinModuliData ρ
def TEx : Prop := ∀ (I : Type) [Finite I] (A : Set I) (a : M I), ∃ g, IsClusterTwist A a g

def Link (ρ : AuxiliaryTeichmullerType) (β : BraidAuxiliaryType) (B : Fam) : Prop :=
  ∀ (I : Type) (n : ℕ) (e : Fin (n + 1) ≃ I) (a : M I), ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h : AuxiliaryBraidTypeOfRank n,
    h.1 = ρ n (profinitePathMap (fg e.toEmbedding) g) →
    ρ n (profinitePathMap (fg e.toEmbedding) (B I g)) = u * β n h * u⁻¹
def FamilyBraidCondition (B : Fam) : Prop :=
  ∀ (I : Type) [Finite I] (a b : M I), Set.BijOn (B I) (P a b) (P a b)

def TeichmullerAuxImplicationA : Prop := ∀ ρ, ArtinModuliData ρ → ErE
def BraidTowerFact1 : Prop := ∀ ρ m β, ArtinModuliData ρ → IsBraidAutomorphismSystem m β → ∃ B, FamilyBraidCondition B ∧ Link ρ β B
def BraidTowerFact2 : Prop := ErU → ∀ ρ m β B, ArtinModuliData ρ → IsBraidAutomorphismSystem m β → FamilyBraidCondition B → Link ρ β B →
  ∀ (I J : Type) [Finite I] (j : J ↪ I) (a : M I), ∃ c ∈ ProfiniteFundamentalGroup (fg j a), ∀ g ∈ ProfiniteFundamentalGroup a,
    profinitePathMap (fg j) (B I g) = c * B J (profinitePathMap (fg j) g) * c⁻¹
def BraidTowerFact3 : Prop := ∀ ρ m β B, ArtinModuliData ρ → IsBraidAutomorphismSystem m β → FamilyBraidCondition B → Link ρ β B →
  ∀ (I : Type) [Finite I] (A : Set I) (a : M I) (g : G (M I)), IsClusterTwist A a g →
    ∃ c ∈ ProfiniteFundamentalGroup a, B I g = c * lp g m * c⁻¹
def TA : Prop := ErU → TEx →
  ∀ ρ m B, ArtinModuliData ρ → Sys m B → ∃ β, IsBraidAutomorphismSystem m β ∧ Link ρ β B
def TT : Prop := ∀ ρ m β B e, ArtinModuliData ρ → IsBraidAutomorphismSystem m β → FamilyBraidCondition B → Link ρ β B → ATri β e → Tri B e

theorem teichmullerClauseA_of_braidTowerFacts (art : ArtinProperty) (w1 : W1) (d1 : D1) (dy : BraidActionFact1) (d2 : BraidActionImplication1) (d3 : BraidActionImplication2) (op : OpP)
    (cab : Cab) (hopf : Hopf) (ac : ActOf) (auxiliaryProperty₄ : GrothendieckTeichmullerLemmaImplication) (ker : KerOf) (eru : ErU)
    (rho : RhoOf) (rm : RhoM) (t1 : BraidTowerFact1) (t2 : BraidTowerFact2) (t3 : BraidTowerFact3) (tt : TT) : TeichmullerClauseA := by
  intro m f h
  obtain ⟨ρ, hρ⟩ := rm (ker w1) (rho (ker w1)) art
  obtain ⟨β, hβ, ht⟩ := auxiliaryProperty₄ op (ac op cab (d3 w1 dy (d2 d1)) hopf) m f h
  obtain ⟨B, hB, hl⟩ := t1 ρ m β hρ hβ
  exact ⟨B, ⟨hB, t2 eru ρ m β B hρ hβ hB hl, t3 ρ m β B hρ hβ hB hl⟩,
    tt ρ m β B _ hρ hβ hB hl ht⟩

theorem grothendieckTeichmullerFact1_of_implications (art : ArtinProperty) (w1 : W1) (op : OpP) (cen : Cen) (un : BraidActionImplication3) (ker : KerOf)
    (ere : TeichmullerAuxImplicationA) (eru : ErU) (fr : Fr3Of) (hex : HexagonOf) (cyc : CycOf) (cx : ∀ ρ, ArtinModuliData ρ → ThreeStrandFact → CuspLoopCentralisers) (a3 : BraidActionImplication4)
    (a4 : BraidActionImplication5) (five : FiveOf) (rho : RhoOf) (rm : RhoM) (existenceProperty : TEx) (ta : TA) (tt : TT) :
    GrothendieckTeichmullerFact1 := by
  intro m B h
  obtain ⟨ρ, hρ⟩ := rm (ker w1) (rho (ker w1)) art
  obtain ⟨β, hβ, hl⟩ := ta eru existenceProperty ρ m B hρ h
  obtain ⟨f, hf, ht⟩ := a3 (fr cen) (hex cen) m β hβ
  exact ⟨f, five w1 cen (ker w1) op m f hf
    (a4 w1 (ker w1) (fr cen) (ere ρ hρ) eru (cx ρ hρ (fr cen)) (cyc cen un) m β f hβ hf ht),
    tt ρ m β B _ hρ hβ h.bij hl ht⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
