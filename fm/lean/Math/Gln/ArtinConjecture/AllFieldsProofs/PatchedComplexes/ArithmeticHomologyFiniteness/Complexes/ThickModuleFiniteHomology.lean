import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.SplitSequences
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.EF.Op.BlockPoles

variable {p N : ℕ} [Fact p.Prime] {K k : Type} [Field K] [NumberField K] [Field k] [CharP k p] [Algebra ℤ_[p] k] (X : Side p K)
  {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ)
include hA

theorem finite_of_thick
    (cfin : ∀ {J : Subgroup (GA K N)}, IsCompactOpenSubgroupAt (wild p K) J → ∀ {W : Rep.{0} k J}, IsSmoothRep W → Module.Finite k W → ∀ i,
      Module.Finite k (((chains X (wild p K) (idRel N k (wild p K)) A).obj ((compactInductionFunctor k (wild p K) J).obj W)).homology i))
    {V : Rep.{0} k (GA K N)} (h : Thick p V) (i : ℤ) :
    Module.Finite k (((chains X (wild p K) (idRel N k (wild p K)) A).obj V).homology i) := by
  induction h generalizing i with
  | ind hI =>
    obtain ⟨M, sm, fin, a, b, e⟩ := InducedChainsRetract.retract hI
    exact FiniteHomologyTwoOutOfThree.fin_of_retract _ a b e i (cfin hI.co sm fin i)
  | ext f g sp _ _ ihU ihW =>
    obtain ⟨r, s, hr, hs, hid⟩ := sp.split
    have z : f ≫ g = 0 := Rep.hom_ext (by
      ext u
      have e := hid (f.hom u)
      rw [hr, add_eq_left] at e
      change g.hom (f.hom u) = 0
      rw [← hs (g.hom (f.hom u)), e, map_zero])
    exact FiniteHomologyTwoOutOfThree.fin_mid (SplitSequenceChains.chains_shortExact X A hA sp.left sp.mid sp.right f g r s hr hs hid z) i (ihU i) (ihW i)
  | coker f g sp _ _ ihU ihV =>
    obtain ⟨r, s, hr, hs, hid⟩ := sp.split
    have z : f ≫ g = 0 := Rep.hom_ext (by
      ext u
      have e := hid (f.hom u)
      rw [hr, add_eq_left] at e
      change g.hom (f.hom u) = 0
      rw [← hs (g.hom (f.hom u)), e, map_zero])
    exact FiniteHomologyTwoOutOfThree.fin_right (SplitSequenceChains.chains_shortExact X A hA sp.left sp.mid sp.right f g r s hr hs hid z) i (ihU (i + 1)) (ihV i)
  | retract f g e _ ih =>
    exact FiniteHomologyTwoOutOfThree.fin_of_retract _ f g e i (ih i)

end ArtinAllFieldsProofs.NeatLevelResolution
