import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
noncomputable section
namespace ArtinSoluble.X.Katz.MatrixCoordinates₂
open Matrix Filter Topology NumberField IsDedekindDomain
open Z.K (cob padicEmb Witt idem psi Induces box schwartz)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt)
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n] {N p : ℕ} [Fact p.Prime]

variable (K) in
def above (P : Set (RamanujanSelberg.Pl k)) : Set (RamanujanSelberg.Pl K) := {w | w.under (𝓞 k) ∈ P}

variable (k K) in
def up : FiniteAdeles₈ k →+ FiniteAdeles₈ K := Classical.epsilon fun f => Continuous f ∧ ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x)

def lin (b : Module.Basis n k (SquareMatrix₂ N K)) : (n → FiniteAdeles₈ k) →+ SquareMatrix₂ N (FiniteAdeles₈ K) :=
  .mk' (fun x => ∑ i, up k K (x i) • (b i).map (algebraMap K (FiniteAdeles₈ K))) fun _ _ => by
    simp only [Pi.add_apply, _root_.map_add, add_smul, Finset.sum_add_distrib]

variable (k K N n) in
structure Bases where
  b : Module.Basis n k (SquareMatrix₂ N K)
  d : Module.Basis n k (SquareMatrix₂ N K)
  dual : ∀ i j, Algebra.trace k K (d i * b j).trace = if i = j then 1 else 0

def stab (a : FiniteAdelicGeneralLinear₂ K N) : Subgroup (GL (Fin N) K) := ⨅ w, (RamanujanSelberg.KO w N).comap ((cpt w).comp ((MulAut.conj a).symm.toMonoidHom.comp (iK K N)))

theorem mem_stab {a : FiniteAdelicGeneralLinear₂ K N} {γ} : γ ∈ stab a ↔ ∀ w, cpt w (a⁻¹ * iK K N γ * a) ∈ RamanujanSelberg.KO w N := Subgroup.mem_iInf

namespace Bases
variable (B : Bases k K n N) (P : Set (RamanujanSelberg.Pl k))

def disc : k := (Matrix.of fun i j => Algebra.trace k K (B.b i * B.b j).trace).det

def pt (x : n → FiniteAdeles₈ k) : SquareMatrix₂ N (FiniteAdeles₈ K) := mix (above K P) (lin B.d x) (lin B.b x)

def vol : ℂ := ft (above K P) ((B.pt P '' box .univ 0 1).indicator 1) 0

def ρ : GL (Fin N) K × GL (Fin N) K →* GL n k := MonoidHom.toHomUnits <| (LinearMap.toMatrixAlgEquiv B.b).toMonoidHom.comp
  { toFun γ := LinearMap.mulLeftRight k (γ.1.val, γ.2⁻¹.val)
    map_one' := LinearMap.ext fun _ => by simp
    map_mul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc, -coe_units_inv] }

theorem ρ_mulVec (γ l) : (B.ρ γ).val *ᵥ B.b.repr l = B.b.repr (γ.1.val * l * γ.2⁻¹.val) :=
  LinearMap.toMatrix_mulVec_repr B.b B.b (LinearMap.mulLeftRight k (γ.1.val, γ.2⁻¹.val)) l
end Bases

end ArtinSoluble.X.Katz.MatrixCoordinates₂
