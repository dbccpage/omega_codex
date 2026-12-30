import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

abbrev galoisComponent₂ (f : ArithSemidirectProduct₂ A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def kernelConj₂ (f : ArithSemidirectProduct₂ A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj : Function.Injective (SemidirectProduct.inl : X.F →* ArithSemidirectProduct₂ A) :=
  SemidirectProduct.inl_injective

theorem inl_kernelConj (f : ArithSemidirectProduct₂ A) (v : X.F) :
    SemidirectProduct.inl (kernelConj₂ f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [kernelConj₂]
  · simp [kernelConj₂]

theorem kernelConj_mul (f g : ArithSemidirectProduct₂ A) (v : X.F) : kernelConj₂ (f * g) v = kernelConj₂ f (kernelConj₂ g v) := by
  apply e3_inl_inj
  rw [inl_kernelConj, inl_kernelConj, inl_kernelConj]; simp only [mul_inv_rev, mul_assoc]

theorem kernelConj_one (v : X.F) : kernelConj₂ (1 : ArithSemidirectProduct₂ A) v = v := by
  apply e3_inl_inj
  rw [inl_kernelConj]; simp

theorem kernelConj_inv_kernelConj (f : ArithSemidirectProduct₂ A) (v : X.F) : kernelConj₂ f⁻¹ (kernelConj₂ f v) = v := by
  rw [← kernelConj_mul, inv_mul_cancel, kernelConj_one]

theorem kernelConj_kernelConj_inv (f : ArithSemidirectProduct₂ A) (v : X.F) : kernelConj₂ f (kernelConj₂ f⁻¹ v) = v := by
  rw [← kernelConj_mul, mul_inv_cancel, kernelConj_one]

def semidirectConjOnKernel (f : ArithSemidirectProduct₂ A) : X.F →* X.F where
  toFun := kernelConj₂ f
  map_one' := by
    apply e3_inl_inj
    rw [inl_kernelConj]; simp
  map_mul' a b := by
    apply e3_inl_inj
    rw [inl_kernelConj, map_mul, map_mul, inl_kernelConj, inl_kernelConj]; simp only [mul_assoc, inv_mul_cancel_left]

def conjugateSubgroup₄ (f : ArithSemidirectProduct₂ A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernel f⁻¹)

theorem mem_conjugateSubgroup_iff₅ (f : ArithSemidirectProduct₂ A) (V : Subgroup X.F) (v : X.F) : v ∈ conjugateSubgroup₄ f V ↔ kernelConj₂ f⁻¹ v ∈ V := Iff.rfl

theorem conjugateSubgroup_mul₂ (f g : ArithSemidirectProduct₂ A) (V : Subgroup X.F) : conjugateSubgroup₄ (f * g) V = conjugateSubgroup₄ f (conjugateSubgroup₄ g V) := by
  ext v; simp only [mem_conjugateSubgroup_iff₅, mul_inv_rev, kernelConj_mul]

theorem conjugateSubgroup_one₂ (V : Subgroup X.F) : conjugateSubgroup₄ (1 : ArithSemidirectProduct₂ A) V = V := by
  ext v; simp only [mem_conjugateSubgroup_iff₅, inv_one, kernelConj_one]

def e3_tr (f : ArithSemidirectProduct₂ A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (galoisComponent₂ f) * galoisComponent₂ f • w (kernelConj₂ f⁻¹ v)

theorem e3_tr_cond (f : ArithSemidirectProduct₂ A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ conjugateSubgroup₄ f V ↔ v ∈ V) ∧ e3_tr f w v' = chi p (galoisComponent₂ f) * galoisComponent₂ f • w v := by
  have hv : kernelConj₂ f v = v' := e3_inl_inj (by rw [inl_kernelConj, h])
  subst hv
  simp only [mem_conjugateSubgroup_iff₅, kernelConj_inv_kernelConj, e3_tr, and_self]

open Classical in
def formOfWeightFunction₂ (T : Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsFormOfHomomorphism V w g then h.choose else 0

def formRatio₂ (T : Pre0 A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := formOfWeightFunction₂ T V w / formOfWeightFunction₂ T V w'

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
