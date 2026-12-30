import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Complexes.ThickModuleFiniteHomology
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.ParabolicInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
open scoped NumberField

variable {p N M : ℕ} [Fact p.Prime] {K k : Type} [Field K] [NumberField K] [Field k] [CharP k p] [Algebra ℤ_[p] k] (X : Side p K)
  {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ)
include hA

theorem finite_par_of'
    (cfin : ∀ {J : Subgroup (GA K N)}, IsCompactOpenSubgroupAt (wild p K) J → ∀ {W : Rep.{0} k J}, IsSmoothRep W → Module.Finite k W → ∀ i,
      Module.Finite k (((chains X (wild p K) (idRel N k (wild p K)) A).obj ((compactInductionFunctor k (wild p K) J).obj W)).homology i))
    {B : Blk N M K} (le : B.V ⊆ wild p K) {J} (h : IsCompactOpenSubgroupAt B.V J) (i) :
    Module.Finite k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (.trivial k J k))).homology i) := by
  have : IsSt p k := ⟨inferInstance, inferInstance, by rw [CharP.cast_eq_zero]; exact IsNilpotent.zero⟩
  obtain ⟨e, -⟩ := ExactFreeChains.chains_ind (S := wild p K) (A := A) X (ExactFreeChains.off_par (S := wild p K) (R := k) X 1 B) hA
  have e1 := HomologicalComplex.homologyMapIso (e.app ((compactInductionFunctor k B.V J).obj (.trivial k J k))) i
  have th := ArtinAllFields.EF.Op.BlockPoles.thick_par (R := k) X (δ := 1)
    (fun _ => by convert IsLocallyConstant.const (X := (Af K)ˣ) (1 : kˣ) using 1; funext x; simp) le h (.trivial k J k)
    (fun _ => .of_forall fun _ => rfl)
  have hM := finite_of_thick X hA cfin th i
  have : Module.Finite k (((ind (parRel X (wild p K) 1 B) ⋙ chains X (wild p K) (idRel N k (wild p K)) A).obj
      ((compactInductionFunctor k B.V J).obj (.trivial k J k))).homology i) := hM
  exact Module.Finite.equiv e1.toLinearEquiv

end ArtinAllFieldsProofs.NeatLevelResolution
