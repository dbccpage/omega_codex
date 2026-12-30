import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.LogTermNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def multLeafBasisVec (i : Fin S.g) : padicRationalSpace p S.h := Pi.single (Fin.cast hgh i) 1

def multLeafIntCoord (a : padicRationalSpace p S.h) (i : Fin S.g) : ℤ_[p] :=
  if h : ‖a (Fin.cast hgh i)‖ ≤ 1 then ⟨a (Fin.cast hgh i), h⟩ else 0

def onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) : S.PS :=
  MvPowerSeries.subst (fun _ : Fin 1 => (X i : S.PS)) (padicBinomialSeries₂ S.ι c)

def multLeafGroupElement (a : padicRationalSpace p S.h) : S.PS := ∏ i, onePlusVarPow S i (multLeafIntCoord S hgh a i)

def multLeafLinMatrix : Matrix (Fin S.g) (Fin S.g) Cp := fun i j => S.lin (multLeafBasisVec S hgh i) j

def multLeafLinMatrixInv : Matrix (Fin S.g) (Fin S.g) Cp := (multLeafLinMatrix S hgh)⁻¹

def logOnePlusVar (i : Fin S.g) : S.PS :=
  MvPowerSeries.subst (fun _ : Fin 1 => (X i : S.PS)) (mulFormalLog (Cp := Cp))

def multLeafLogCoord (j : Fin S.g) : S.PS := ∑ i, C (multLeafLinMatrixInv S hgh j i) * logOnePlusVar S i

def multLeafZerothCoord : S.PS := multLeafLogCoord S hgh 0

def multLeafSuccCoord (l : Fin S.e) : S.PS := multLeafLogCoord S hgh l.succ

def multLeafMaxIndex : Fin S.g :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i : Fin S.g => ‖S.c 0 (multLeafBasisVec S hgh i)‖)
    ⟨0, Finset.mem_univ _⟩)

def multLeafMaxCoeff : Cp := S.c 0 (multLeafBasisVec S hgh (multLeafMaxIndex S hgh))

def multLeafNormalizedCoeff (i : Fin S.g) : S.PS :=
  C ((multLeafMaxCoeff S hgh)⁻¹ * S.c 0 (multLeafBasisVec S hgh i)) * (1 + X i)

def multLeafDerivation : Derivation Cp S.PS S.PS := (C (multLeafMaxCoeff S hgh) : S.PS) • vectorFieldDerivation (multLeafNormalizedCoeff S hgh)

def multLeafActVar (σ : G) (i : Fin S.g) : S.PS := multLeafGroupElement S hgh (S.act σ (multLeafBasisVec S hgh i)) - 1

def multLeafAct (σ : G) (f : S.PS) : S.PS := MvPowerSeries.subst (multLeafActVar S hgh σ) (powerSeriesCoeffAction S σ f)

def groupAlgebraExpMap : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →ₐ[S.PS] S.PS :=
  AddMonoidAlgebra.lift S.PS S.PS (padicRationalSpace p S.h)
    { toFun := fun a => S.expLin (S.lin (Multiplicative.toAdd a))
      map_one' := by
        show S.expLin (S.lin 0) = 1
        rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero]
      map_mul' := fun a b => by
        show S.expLin (S.lin (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add] }

theorem groupAlgebraExpMap_single (a : padicRationalSpace p S.h) (f : S.PS) :
    groupAlgebraExpMap S (AddMonoidAlgebra.single a f) = f * S.expLin (S.lin a) := by
  rw [groupAlgebraExpMap, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

theorem span_rel_le_ker_groupAlgebraExpMap : Ideal.span S.rel ≤ RingHom.ker (groupAlgebraExpMap S).toRingHom := by
  rw [Ideal.span_le]
  rintro x ⟨t, -, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    groupAlgebraExpMap_single, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    one_mul, mul_one, sub_self]

def ainfExpMap : S.Ainf →+* S.PS :=
  Ideal.Quotient.lift (Ideal.span S.rel) (groupAlgebraExpMap S).toRingHom fun _ hx => span_rel_le_ker_groupAlgebraExpMap S hx

def ainfExpMapScaled (n : ℕ) (x : S.Ainf) : S.PS :=
  MvPowerSeries.subst (fun j : Fin S.g => C ((p : Cp) ^ n) * multLeafLogCoord S hgh j) (ainfExpMap S x)

def radiusShiftDown (c n : ℕ) : ℝ := levelRadius p (n - c)

def radiusShiftUp (c n : ℕ) : ℝ := levelRadius p (n + c)

def IsAdmissibleShift (c n0 : ℕ) : Prop :=
  (∀ j i, (p : ℝ)⁻¹ ^ c * ‖multLeafLinMatrixInv S hgh j i‖ ≤ S.rad j) ∧
  (∀ i, (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i ∈ S.T) ∧
  c ≤ n0 ∧ S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h))

def ainfExpMapScaledInv (n : ℕ) (f : S.PS) : S.Ainf :=
  haveI := Classical.propDecidable
  if h : ∃ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x = f then h.choose else 0

def mvHasseDeriv (I : Fin S.g →₀ ℕ) (f : S.PS) : S.PS :=
  fun J => (∏ i, (((J i + I i).choose (I i) : ℕ) : Cp)) * coeff (J + I) f

def groupLawTaylorCoeff (I : Fin S.g →₀ ℕ) (f : S.PS) : S.PS :=
  (∏ i, (1 + X i : S.PS) ^ (I i)) * mvHasseDeriv S I f

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
