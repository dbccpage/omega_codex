import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Loc
open C.Rec
variable (p : ℕ) [Fact p.Prime]

def Q2 : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  .adjoin ℚ_[p] (Polynomial.nthRootsFinset (p ^ 2 - 1) (1 : PadicAlgCl p) : Set (PadicAlgCl p))

instance : FiniteDimensional ℚ_[p] (Q2 p) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

def Z2 : Subring (PadicAlgCl p) where
  carrier := {x | x ∈ Q2 p ∧ ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 k.2)⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, (norm_mul_le _ _).trans (mul_le_one₀ h.2 (norm_nonneg _) k.2)⟩

def W2 : Subring ℂ_[p] := (Z2 p).map (algebraMap (PadicAlgCl p) ℂ_[p])

variable {p}

def unramifiedQuadraticInclusion : C.Rec.Emb p (Q2 p) := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp (Q2 p).val

def e2 : Bool → C.Rec.Emb p (Q2 p)
  | true => unramifiedQuadraticInclusion
  | false => @Classical.epsilon _ ⟨unramifiedQuadraticInclusion⟩ (· ≠ unramifiedQuadraticInclusion)

@[simp] def rot : Bool → ℕ
  | true => 0
  | false => 1

def quasiLog₂ (s : Bool) (t : AddChar (PInvertedNaturals p) ℂ_[p]) : ℂ_[p] := ∑' i : ℤ, (p : ℂ_[p]) ^ (-i) * t (ppow p (rot s + 2 * i))

variable (p) in
structure Curve extends P.Roots p where
  X : Type
  [group : AddCommGroup X]
  [module : Module (Q2 p) X]
  D : Disc p Unit X
  add_mor : (D.prod D).IsMor D (W2 p) fun x => x.1 + x.2
  smul_mor : ∀ k : Q2 p, D.IsMor D (W2 p) (k • ·)
  T_p : ∀ x b, D.T (p • x) () b = D.T x () b ^ p ^ 2
  rad_add : ∀ x y, D.rad (x + y) ≤ max (D.rad x) (D.rad y)
  rad_smul : ∀ (k : Q2 p) x, ‖k‖ ≤ 1 → D.rad (k • x) ≤ D.rad x
  q : Bool → X →+ ℂ_[p]
  q_eq : ∀ s x, q s x = quasiLog₂ s (D.T x ())
  q_smul : ∀ s (k : Q2 p) x, q s (k • x) = e2 s k * q s x
  E : X → X → ℂ_[p]
  E_mem : (fun x : X × X => E x.1 x.2) ∈ (D.prod D).holIn (W2 p)
  E_comm : ∀ x y, E x y = E y x
  E_zero : ∀ y, E 0 y = 1
  E_add : ∀ x x' y, E (x + x') y = E x y * E x' y
  E_smul : ∀ (k : Q2 p) x y, E (k • x) y = E x (k • y)
  log_E : ∀ x y, P.padicLogarithm (E x y) = ∑ s, q s x * q s y / p ^ rot s
  ξ : Bool → X
  zeros : ∀ s, D.IsZeros (fun _ => q s) fun k : Q2 p => k • ξ s
  rad_ξ : ∀ s, D.rad (ξ s) ^ (p ^ 2 - 1) = (p : ℝ)⁻¹ ^ p ^ (2 - rot s)
  E_ξ : ∀ k : Q2 p, E (k • ξ true) (ξ false) = psi toRoots k

attribute [instance] Curve.group Curve.module

abbrev Null {ι V : Type} [Zero V] [TopologicalSpace V] (α : Pole p ι → V) : Prop := Tendsto α cofinite (𝓝 0)

def subPole {ι κ : Type} (f : κ → ι) (a : Pole p ι) : Pole p κ := ⟨a.e ∘ f, fun _ => a.pos _⟩

def linSubst {ι κ R : Type} [Fintype κ] [CommRing R] (A : Matrix ι κ R) : MvPolynomial ι R →ₐ[R] MvPolynomial κ R :=
  MvPolynomial.aeval fun i => ∑ j, A i j • .X j

namespace Curve
variable (𝔈 : Curve p) {ι κ : Type}

def per (s t : Bool) : ℂ_[p] := if t = s then 𝔈.q t (𝔈.ξ (!s)) / p ^ rot t else (𝔈.q t (𝔈.ξ s))⁻¹

def coord (s t : Bool) (x : 𝔈.X) : ℂ_[p] := 𝔈.per s t * 𝔈.q t x

abbrev disc (ι : Type) : Disc p ι (ι → 𝔈.X) := 𝔈.D.power ι

def pt (s : Bool) (k : ι → Q2 p) : ι → 𝔈.X := fun i => k i • 𝔈.ξ s

def lin [Fintype κ] (A : Matrix ι κ (Q2 p)) (x : κ → 𝔈.X) : ι → 𝔈.X := fun i => ∑ j, A i j • x j

variable [Fintype ι] [DecidableEq ι]

def pull (A : Matrix ι ι (Q2 p)) : M p ι →L[ℂ_[p]] M p ι := (𝔈.disc ι).pull (𝔈.disc ι) (𝔈.lin A)

def mat (A : Matrix ι ι (Q2 p)) (a b : Pole p ι) : Z2 p :=
  Function.invFun (fun c : Z2 p => ((c : PadicAlgCl p) : ℂ_[p])) (𝔈.pull A (.single a) b)

def op {V : Type} [AddCommGroup V] [Module (Z2 p) V] [TopologicalSpace V] (A : Matrix ι ι (Q2 p)) (α : Pole p ι → V)
    (b : Pole p ι) : V := ∑' a, 𝔈.mat A a b • α a

def cls (s : Bool) (Ψ : (ι → Q2 p) → ℂ_[p]) (g : (ι → 𝔈.X) → ℂ_[p]) : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] M p ι :=
  (𝔈.disc ι).dfrac (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) Ψ g

end Curve
end ArtinSoluble.L.Loc
