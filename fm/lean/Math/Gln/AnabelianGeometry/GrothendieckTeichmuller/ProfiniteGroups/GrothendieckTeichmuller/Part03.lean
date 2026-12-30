import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

def HopfOf : Prop := P1.All → Hopf
def CenOf : Prop := P1.All → FreeProfiniteGroupLemmas.All → Cen
def TeichmullerAuxImplicationB : Prop := W1 → T.BraidPermutationStatement → T.ErasingStatement → ErU
def Cos : Prop := ∀ n (g : Br (n + 1)), T.braidPermutation _ g (Fin.last _) = Fin.last _ →
  (g, T.er n g (Fin.last _)) ∈ Subgroup.closure
    ({x | ∃ i < n, x = (sd (n + 1) i, sd n i)} ∪ {(sd (n + 1) n ^ 2, 1)})
def CosOf : Prop := T.BraidPermutationStatement → T.ErasingStatement → Cos
def CoxeterStatement : Prop := ∀ n g, Hat.map (T.braidPermutation n) g = 1 ↔ g ∈ PureBraidSubgroup (sb n)
def CoxeterOf : Prop := T.BraidPermutationStatement → T.Pos → P1.RightExactCompletion → CoxeterStatement
def bh (n : ℕ) : G (PlaneConfiguration (Fin (n + 1))) →ₜ* Hat (Br n) := Hat.map (T.br (Equiv.refl _))
def ArtinStatement1 : Prop := (∀ n, Set.BijOn (bh n) (ProfiniteFundamentalGroup (e0 (n + 1))) (PureBraidSubgroup (sb n))) ∧
  (∀ n (τ : Equiv.Perm (Fin (n + 1))) g, bh n (profinitePathMap (forgetConfiguration τ.toEmbedding) g) = bh n g) ∧
  (∀ n b, ∃ τ : Equiv.Perm (Fin (n + 1)),
    ∃ p ∈ P (e0 _) (forgetConfiguration τ.toEmbedding (e0 _)), bh n p = b) ∧
  ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 2)), (bh (n + 1) g,
    bh n (profinitePathMap (forgetConfiguration Fin.castSuccEmb) g)) ∈ EraseStrandGraph n (sb (n + 1)) (sb n)
def ArtinFirstOf : Prop := T.BraidGroupFact1 → T.BraidGroupFact2 → T.BrP → T.BrF → Cos → CoxeterStatement → ArtinStatement1
def ArtinStatement2 : Prop := (∀ n A (b : PlaneConfiguration (Fin (n + 1))) (γ : Path b b), Turn A γ →
    IsConj (om (sb n) A.ncard) (bh n (cls γ))) ∧
  ∀ b γ δ, Std b γ δ → ∀ e : Fin 3 ≃ Option (Fin 2),
    bh 2 (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) (cls γ)) = sb 2 0 ^ 2 ∧
    bh 2 (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) (cls δ)) = sb 2 1 ^ 2
def ArtinSecondOf : Prop := W1 → T.BraidGroupFact1 → T.BrT → T.ClusterTurnsExistAndConjugate → ArtinStatement2
def ArtinOf : Prop := W1 → T.Cnn → T.MkK → T.ClusterTurnsExistAndConjugate → ArtinStatement1 → ArtinStatement2 → ArtinConfigurationData bh
def TExOf : Prop := ModuliFrameLemmas.All → TEx
def CoxeterFourOf : Prop := ModuliFrameLemmas.All → ErU → ∀ ρ, ArtinModuliData ρ → ThreeStrandFact → CuspLoopCentralisers

def SystemRaisesWindingsToUnitPower : Prop := ∀ m B, Sys m B → P1.IsTwoMulAddOneUnit m ∧ ∀ (I : Type) [Finite I] (a : M I) (w : G (M I) →ₜ* ProfiniteInt₃),
  ∀ p ∈ ProfiniteFundamentalGroup a, w (B I p) = lp (w p) m
def BraidEndomorphismImplication : Prop := ModuliFrameLemmas.All → SystemRaisesWindingsToUnitPower
def LaminarCherry : Prop := ∀ (I : Type) [Finite I] [Nontrivial I] (o : I ↪ ℝ) (L : List (Set I)), Lam L →
  (∀ A ∈ L, Itv o A) → ∃ u v, u ≠ v ∧ Itv o {u, v} ∧ ∀ A ∈ L, AreCompatibleSets A {u, v}
def BraidConfigurationFact : Prop := ∀ m B, Sys m B → ∀ (I : Type) [Finite I] o L (a : M I) g, Tor o L a g →
  ∃ c ∈ ProfiniteFundamentalGroup a, ∀ A ∈ L, B I (g A) = c * lp (g A) m * c⁻¹
def TeichmullerAuxImplicationC : Prop := P1.All → ModuliFrameLemmas.All → SystemRaisesWindingsToUnitPower → LaminarCherry → BraidConfigurationFact
def ST : Prop := ∀ m B, Sys m B → ∀ (I : Type) [Finite I] o o' L (a a' : M I) g g',
  Tor o L a g → Tor o' L a' g' → ∃ c ∈ P a a', ∀ A ∈ L, c * B I (g A) * c⁻¹ = lp (g' A) m
def BraidConfigurationImplication : Prop := ModuliFrameLemmas.All → BraidConfigurationFact → ST

structure BraidActionFacts : Prop where
  w1 : W1
  d1 : D1
  dy : BraidActionFact1
  d2 : BraidActionImplication1
  d3 : BraidActionImplication2
  op : OpP
  cab : Cab
  un : BraidActionImplication3
  ac : ActOf
  auxiliaryProperty₄ : GrothendieckTeichmullerLemmaImplication
  ker : KerOf
  fr : Fr3Of
  hex : HexagonOf
  cyc : CycOf
  a3 : BraidActionImplication4
  a4 : BraidActionImplication5
  five : FiveOf
structure BraidRepresentationFacts : Prop where
  rho : RhoOf
  rm : RhoM
  ere : TeichmullerAuxImplicationA
  t1 : BraidTowerFact1
  t2 : BraidTowerFact2
  t3 : BraidTowerFact3
  ta : TA
  tt : TT
structure ArtinCoxeterFacts : Prop where
  hopf : HopfOf
  cen : CenOf
  eru : TeichmullerAuxImplicationB
  cos : CosOf
  cox : CoxeterOf
  ar1 : ArtinFirstOf
  ar2 : ArtinSecondOf
  art : ArtinOf
  existenceProperty : TExOf
  cx : CoxeterFourOf
  sa : BraidEndomorphismImplication
  ch : LaminarCherry
  st0 : TeichmullerAuxImplicationC
  st : BraidConfigurationImplication

theorem all_of (a : BraidActionFacts) (b : BraidRepresentationFacts) (c : ArtinCoxeterFacts) (p1 : P1.All) (p2 : FreeProfiniteGroupLemmas.All) (p3 : ModuliFrameLemmas.All)
    (prm : T.BraidPermutationStatement) (pos : T.Pos) (er : T.ErasingStatement) (rk : T.BraidGroupFact1) (braidOfConfPair : T.BraidGroupFact2) (brp : T.BrP) (brf : T.BrF)
    (brt : T.BrT) (cnn : T.Cnn) (mkk : T.MkK) (tc : T.ClusterTurnsExistAndConjugate) : TeichmullerClauseA ∧ GrothendieckTeichmullerFact1 ∧ SystemRaisesWindingsToUnitPower ∧ ST := by
  have art : ArtinProperty := ⟨bh, c.art a.w1 cnn mkk tc
    (c.ar1 rk braidOfConfPair brp brf (c.cos prm er) (c.cox prm pos p1.auxiliaryDatum)) (c.ar2 a.w1 rk brt tc)⟩
  have eru := c.eru a.w1 prm er
  exact ⟨teichmullerClauseA_of_braidTowerFacts art a.w1 a.d1 a.dy a.d2 a.d3 a.op a.cab (c.hopf p1) a.ac a.auxiliaryProperty₄ a.ker eru b.rho b.rm
      b.t1 b.t2 b.t3 b.tt,
    grothendieckTeichmullerFact1_of_implications art a.w1 a.op (c.cen p1 p2) a.un a.ker b.ere eru a.fr a.hex a.cyc (c.cx p3 eru) a.a3
      a.a4 a.five b.rho b.rm (c.existenceProperty p3) b.ta b.tt,
    c.sa p3, c.st p3 (c.st0 p1 p3 (c.sa p3) c.ch)⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
