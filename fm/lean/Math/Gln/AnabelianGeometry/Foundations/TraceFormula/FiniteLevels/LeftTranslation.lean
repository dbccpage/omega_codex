import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

variable (R Q ι : Type) [CommRing R] [Group Q]

def leftTranslationProdRep : Representation R Q (Q × ι → R) where
  toFun q :=
    { toFun := fun p c => p (q⁻¹ * c.1, c.2)
      map_add' := fun p p' => rfl
      map_smul' := fun r p => rfl }
  map_one' := by ext p c; simp
  map_mul' q q' := by ext p c; simp [mul_assoc]

def lt1 : Representation R Q (Q → R) where
  toFun q :=
    { toFun := fun p c => p (q⁻¹ * c)
      map_add' := fun p p' => rfl
      map_smul' := fun r p => rfl }
  map_one' := by ext p c; simp
  map_mul' q q' := by ext p c; simp [mul_assoc]

variable {R Q ι}

@[simp] lemma leftTranslationProdRep_apply (q : Q) (p : Q × ι → R) (c : Q × ι) : leftTranslationProdRep R Q ι q p c = p (q⁻¹ * c.1, c.2) := rfl
@[simp] lemma leftTranslation_apply₂ (q : Q) (p : Q → R) (c : Q) : lt1 R Q q p c = p (q⁻¹ * c) := rfl

def trA (a : Q ≃* Q) : (Q → R) ≃ₗ[R] (Q → R) :=
  LinearEquiv.funCongrLeft R R a.symm.toEquiv

@[simp] lemma automorphismTransport_apply (a : Q ≃* Q) (f : Q → R) (c : Q) : trA a f c = f (a.symm c) := rfl

def eP [DecidableEq Q] [DecidableEq ι] (c : Q × ι) : Q × ι → R := Pi.single c 1

def epsP [Fintype ι] (xb : ι → Q) : (Q × ι → R) →ₗ[R] (Q → R) where
  toFun p r := ∑ i, (p (r * (xb i)⁻¹, i) - p (r, i))
  map_add' p p' := by ext r; simp [Finset.sum_add_distrib]; abel
  map_smul' c p := by ext r; simp [Finset.mul_sum, mul_sub]

end SemidirectIntRepresentation
end G
end PadicSections
