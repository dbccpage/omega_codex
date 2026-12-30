import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev galoisComponent₂AtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def kernelConj₂AtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj_atEveryPrime : Function.Injective (SemidirectProduct.inl : X.F →* ArithSemidirectProduct₂AtEveryPrime A) :=
  SemidirectProduct.inl_injective

theorem inl_kernelConj_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    SemidirectProduct.inl (kernelConj₂AtEveryPrime f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [kernelConj₂AtEveryPrime]
  · simp [kernelConj₂AtEveryPrime]

theorem kernelConj_mul_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : kernelConj₂AtEveryPrime (f * g) v = kernelConj₂AtEveryPrime f (kernelConj₂AtEveryPrime g v) := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_kernelConj_atEveryPrime, inl_kernelConj_atEveryPrime, inl_kernelConj_atEveryPrime]; simp only [mul_inv_rev, mul_assoc]

theorem kernelConj_one_atEveryPrime (v : X.F) : kernelConj₂AtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) v = v := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_kernelConj_atEveryPrime]; simp

theorem kernelConj_inv_kernelConj_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : kernelConj₂AtEveryPrime f⁻¹ (kernelConj₂AtEveryPrime f v) = v := by
  rw [← kernelConj_mul_atEveryPrime, inv_mul_cancel, kernelConj_one_atEveryPrime]

theorem kernelConj_kernelConj_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : kernelConj₂AtEveryPrime f (kernelConj₂AtEveryPrime f⁻¹ v) = v := by
  rw [← kernelConj_mul_atEveryPrime, mul_inv_cancel, kernelConj_one_atEveryPrime]

def semidirectConjOnKernelAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : X.F →* X.F where
  toFun := kernelConj₂AtEveryPrime f
  map_one' := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_kernelConj_atEveryPrime]; simp
  map_mul' a b := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_kernelConj_atEveryPrime, map_mul, map_mul, inl_kernelConj_atEveryPrime, inl_kernelConj_atEveryPrime]; simp only [mul_assoc, inv_mul_cancel_left]

def conjugateSubgroup₄AtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernelAtEveryPrime f⁻¹)

theorem mem_conjugateSubgroup_iff₅_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) (v : X.F) : v ∈ conjugateSubgroup₄AtEveryPrime f V ↔ kernelConj₂AtEveryPrime f⁻¹ v ∈ V := Iff.rfl

theorem conjugateSubgroup_mul₂_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) : conjugateSubgroup₄AtEveryPrime (f * g) V = conjugateSubgroup₄AtEveryPrime f (conjugateSubgroup₄AtEveryPrime g V) := by
  ext v; simp only [mem_conjugateSubgroup_iff₅_atEveryPrime, mul_inv_rev, kernelConj_mul_atEveryPrime]

theorem conjugateSubgroup_one₂_atEveryPrime (V : Subgroup X.F) : conjugateSubgroup₄AtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) V = V := by
  ext v; simp only [mem_conjugateSubgroup_iff₅_atEveryPrime, inv_one, kernelConj_one_atEveryPrime]

def e3_tr_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (galoisComponent₂AtEveryPrime f) * galoisComponent₂AtEveryPrime f • w (kernelConj₂AtEveryPrime f⁻¹ v)

theorem e3_tr_cond_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ conjugateSubgroup₄AtEveryPrime f V ↔ v ∈ V) ∧ e3_tr_atEveryPrime f w v' = chi p (galoisComponent₂AtEveryPrime f) * galoisComponent₂AtEveryPrime f • w v := by
  have hv : kernelConj₂AtEveryPrime f v = v' := e3_inl_inj_atEveryPrime (by rw [inl_kernelConj_atEveryPrime, h])
  subst hv
  simp only [mem_conjugateSubgroup_iff₅_atEveryPrime, kernelConj_inv_kernelConj_atEveryPrime, e3_tr_atEveryPrime, and_self]

open Classical in
def formOfWeightFunction₂AtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsFormOfHomomorphism V w g then h.choose else 0

def formRatio₂AtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := formOfWeightFunction₂AtEveryPrime T V w / formOfWeightFunction₂AtEveryPrime T V w'

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
