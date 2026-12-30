import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
namespace ArtinAllFields.Zeta
open Ch
variable {A M : Type} [CommRing A] {q : ℕ} [AddCommGroup M] [DifferentialGrading M]

variable (A q) in
def IsCyc : Prop := ∃ p : ℕ, p.Prime ∧ (p : A) = 0 ∧ ∃ e, q = p ^ (e + 1)

variable (A M) in
def Fix.sgn [Module A M] : Module.End A M := Classical.epsilon fun f => ∀ n : ℤ, ∀ x ∈ DifferentialGrading.X n, f x = (n.negOnePow : ℤ) • x

theorem Fix.sgn_apply [Module A M] (h : IsDifferentialGraded A M) {n : ℤ} {x : M} (hx : x ∈ DifferentialGrading.X n) : sgn A M x = (n.negOnePow : ℤ) • x :=
  Classical.epsilon_spec (p := fun f : Module.End A M => ∀ n : ℤ, ∀ x ∈ DifferentialGrading.X n, f x = (n.negOnePow : ℤ) • x)
    (h.exists_glue (N := M) fun n => (n.negOnePow : ℤ) • LinearMap.id) n x hx

variable [Module (Cyc A q) M]

def Fix.act (m : ℕ) : Fix A q M →ₗ[A] Fix A q M where
  toFun y k := ((if k < m then 0 else if Odd m ∧ Even k then per A q 0 ^ (q - 2) else 1) • sgn (Cyc A q) M ^ m) (y (k - m))
  map_add' _ _ := funext fun _ => LinearMap.map_add _ _ _
  map_smul' a y := funext fun k => LinearMap.map_smul _ (algebraMap A (Cyc A q) a) (y (k - m))

end ArtinAllFields.Zeta
