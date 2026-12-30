import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

abbrev RaH : Prop := Base ∧ P1.All ∧ FreeProfiniteGroupLemmas.All ∧ ModuliFrameLemmas.All ∧ T.PathGroupTopologyFacts ∧ T.ConfigurationFibrationFacts ∧ T.BraidGroupFacts

def RaO : Set M3 := {A | ∃ (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂), A = aff ((s : ℤ) • 1) (2 • t)}

def OrderTwoPoints : Fin 3 → Fin 2 → ProfiniteIntegerRing₂ := ![![0, 0], ![1, 0], ![1, 1]]

def IsIdentityModTwo (g : M2) : Prop := ∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g i j - (1 : M2) i j

def SquaredTwists (e : El) (x : X Unit) : Set (G (MM Unit)) :=
  {z | ∃ w : Option (Fin 3), ∃ g, IsPairTwist (.inr ()) (w.map .inl) (e.Wm _ x) g ∧ z = g ^ 2}

def DiscreteImagesInFourPointGroup (e : El) {K : Type} [Finite K] (x : X K) : Set (G (M (Fin 3))) :=
  {ρ | ∃ γ q, e.IsModuliLoopAtRest γ x q ∧ ρ = profinitePathMap (fg .inl) q}

end PadicSections.GrothendieckTeichmullerTheory.R
