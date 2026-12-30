import Gln.Functoriality.TensorProducts.Statements.Joint
open NumberField Filter
namespace AutomorphicRepresentation
def TensorRigid (F : Type) [Field F] [NumberField F] (rec : LocalCorrespondence.Rec) : Prop :=
  ∀ n n' (π : Rep F n) (π' : Rep F n') (φ : Fam F n) (φ' : Fam F n'), π.Cuspidal → π'.Cuspidal → π.Rec rec φ → π'.Rec rec φ' →
    ∀ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (x : ℝ) (ψ₀ : Fam F (n * n')), ψ₀.IsIsobaricSum rec σ (fun _ => x) →
      (∀ᶠ v in cofinite, (ψ₀.fin v).tr = (φ.fin v).tr * (φ'.fin v).tr) → φ.IsTensorFamily φ' ψ₀
def TensorRigidityAdmissible : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → TensorRigid F rec
def FunctorialityWithTensorRigidity : Prop := Joint ∧ TensorRigidityAdmissible
end AutomorphicRepresentation
