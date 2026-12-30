import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Action
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

variable (p K) in
def tame : Set (RamanujanSelberg.Pl K) := {w | (p : 𝓞 K) ∉ w.asIdeal}

open Classical in
def ind (S : Set (RamanujanSelberg.Pl K)) : FiniteAdeles₈ K := ⟨fun w => if w ∈ S then 1 else 0, .of_forall fun w => by
  dsimp only; split_ifs; exacts [one_mem _, zero_mem _]⟩

open Classical in
theorem ind_apply (S : Set (RamanujanSelberg.Pl K)) (w) : ind S w = if w ∈ S then 1 else 0 := rfl

theorem ind_mul_self (S : Set (RamanujanSelberg.Pl K)) : ind S * ind S = ind S := by
  ext1 w
  change ind S w * ind S w = _
  rw [ind_apply]; split_ifs <;> simp

def pr {A : Type} [Ring A] [Algebra (FiniteAdeles₈ K) A] (S : Set (RamanujanSelberg.Pl K)) : A →* A where
  toFun x := ind S • (x - 1) + 1
  map_one' := by simp
  map_mul' x y := by
    rw [add_mul, mul_add, smul_mul_smul_comm, ind_mul_self, mul_one, one_mul, ← add_assoc, ← smul_add, ← smul_add]
    congr 2; noncomm_ring

abbrev part {A : Type} [Ring A] [Algebra (FiniteAdeles₈ K) A] (S : Set (RamanujanSelberg.Pl K)) : Aˣ →* Aˣ := Units.map (pr S)

def idele (w : RamanujanSelberg.Pl K) (x : (w.adicCompletion K)ˣ) : (FiniteAdeles₈ K)ˣ := (finitePlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal 1 x : GL (Fin 1) _)).det

variable (K N) in
abbrev AdelicMatrix : Type := Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)

variable (F N) in
abbrev Idx : Type := Σ v, (F v).Idx N

variable (𝒦) in
abbrev AllEmbeddings : Type := Σ v, Emb p (𝒦 v)

def tprod {𝒱 : Weight N} (t : ∀ v, Pole p ((F v).Idx N) → 𝒱.End (𝒦 v) R) (α : Pole p (Idx F N)) :
    Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) R :=
  .of fun x y => ∏ v, t v (subPole (fun i => (⟨v, i⟩ : Idx F N)) α) (fun σ => x ⟨v, σ⟩) fun σ => y ⟨v, σ⟩

variable (Q K 𝒦) in
structure Frame where
  π : ∀ v, FiniteAdeles₈ K →+* 𝒦 v
  cont : ∀ v, Continuous (π v)
  base : ∀ v (x : k), (π v (algebraMap K _ (algebraMap k K x)) : PadicAlgCl p) = Q.j (Q.σ x)
  emb : AllEmbeddings 𝒦 ≃ (K →+* ℂ)
  j_emb : ∀ σ x, Q.j (emb σ x) = σ.2 (π σ.1 (algebraMap K _ x))
  pl : P ↪ RamanujanSelberg.Pl K
  range_place : Set.range pl = (tame p K)ᶜ
  iso : ∀ v, (pl v).adicCompletion K ≃+* 𝒦 v
  homeo : ∀ v, IsHomeomorph (iso v)
  π_eq : ∀ v x, π v x = iso v (x (pl v))
  inc : ∀ v, (𝒦 v)ˣ →ₜ* (FiniteAdeles₈ K)ˣ
  inc_eq : ∀ v x, inc v x = idele (pl v) (x.map (iso v).symm.toMonoidHom)

namespace Frame
variable (X : Frame Q K 𝒦)

def rep (𝒱 : Weight N) : FiniteAdelicGeneralLinear₂ K N →* Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] :=
  𝒱.twist (fun σ : AllEmbeddings 𝒦 => (embIn ℂ_[p] σ.2).comp (X.π σ.1)) 1

variable (F) in
def mulMat (a a' : FiniteAdelicGeneralLinear₂ K N) : Matrix (Idx F N) (Idx F N) (Q2 p) :=
  blockDiagonal' fun v => (F v).mulMat (a.val.map (X.π v)) (a'.val.map (X.π v))

def act {V : Type} [AddCommGroup V] [Module (Z2 p) V] [TopologicalSpace V] (a a' : FiniteAdelicGeneralLinear₂ K N) (t : Pole p (Idx F N) → V) :
    Pole p (Idx F N) → V := 𝔈.op (X.mulMat F a a') t

end Frame

variable (p R) in
class IsRing [Algebra (Witt p) R] [Algebra (Z2 p) R] [TopologicalSpace R] : Prop where
  ring : IsTopologicalRing R
  coeff : IsCoeff p R
  linear : IsLinearTopology (Witt p) R
  agree : ∀ (x : Z2 p) (y : Witt p), ((x : PadicAlgCl p) : ℂ_[p]) = y → algebraMap _ R x = algebraMap _ R y

structure IsReg (𝔠 : Cut p) (S : Set (RamanujanSelberg.Pl K)) (φ : AdelicMatrix K N → R) : Prop where
  finite : S.Finite
  sub : S ⊆ tame p K
  smooth : IsLocallyConstant φ
  off_p : ∀ x, φ (pr (tame p K) x) = φ x
  compact : ∃ C, IsCompact C ∧ ∀ x, φ x ≠ 0 → pr (tame p K) x ∈ C
  unit : ∀ x, φ x ≠ 0 → IsUnit (pr S x)
  supp : ∃ q ∈ S, (𝔠.d : 𝓞 K) ∉ q.asIdeal
  freq : ∃ q' ∉ S, ∀ r : Fin N → FiniteAdeles₈ K, ind {q'} • r ≠ 0 →
    Kill 𝔠.c (.span K (.range fun y : Fin N → FiniteAdeles₈ K => vecMulVec y (ind {q'} • r))) φ

def IsRay (S : Set (RamanujanSelberg.Pl K)) (f : (FiniteAdeles₈ K)ˣ → R) : Prop := ∀ᶠ u in 𝓝 1, ∀ y, f (y * part S u) = f y

variable (p) in
structure IsTwist (S : Set (RamanujanSelberg.Pl K)) (χ : (FiniteAdeles₈ K)ˣ →* R) : Prop where
  global : ∀ x : Kˣ, χ (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1
  ray : IsRay S χ
  unr : ∀ y : (FiniteAdeles₈ K)ˣ, (∀ w, ‖y.val w‖ = 1) → χ (part (tame p K \ S) y) = 1

structure Frame.IsTest [Algebra (Z2 p) R] [TopologicalSpace R] (X : Frame Q K 𝒦) (L : Level K N R δ) (L' : Level K N R δ') (𝔠 : Cut p)
    (S : Set (RamanujanSelberg.Pl K)) (χ : (FiniteAdeles₈ K)ˣ →* R) (φ : AdelicMatrix K N → R) (t : Pole p (Idx F N) → Matrix δ' δ R) : Prop where
  reg : IsReg 𝔠 S φ
  twist : IsTwist p S χ
  null : Null t
  eqv : ∀ (u : L.U) (u' : L'.U) x α,
    (χ (part Sᶜ (u.1 * u'.1).det) * φ (u.1.val * x * u'.1.val)) • (L'.σ u' * X.act u.1 u'.1 t α * L.σ u) = φ x • t α

structure Frame.IsVec [Algebra (Z2 p) R] [TopologicalSpace R] (X : Frame Q K 𝒦) (L : Level K N R δ) (L' : Level K N R δ')
    (χ : (FiniteAdeles₈ K)ˣ →* R) (t : Pole p (Idx F N) → Matrix δ' δ R) : Prop where
  null : Null t
  eqv : ∀ (u : L.U) (u' : L'.U), part (tame p K) u.1 = 1 → part (tame p K) u'.1 = 1 →
    ∀ α, χ (u.1 * u'.1).det • (L'.σ u' * X.act u.1 u'.1 t α * L.σ u) = t α

variable (F N) in
structure Zeta (𝔭 : Periods Q) (X : Frame Q K 𝒦) where
  pos : 0 < N
  basis : Module.Basis (Idx F N) k (Matrix (Fin N) (Fin N) K)
  ρ : GL (Fin N) K × GL (Fin N) K →* GL (Idx F N) k
  ρ_eq : ∀ γ l, (ρ γ).val *ᵥ basis.equivFun l = basis.equivFun (γ.1.val * l * γ.2⁻¹.val)
  U : Submodule k (Idx F N → k)
  mem_U : ∀ l, basis.equivFun l ∈ U ↔ ∀ i, l i ⟨0, pos⟩ = 0
  κ : Cut p → List (FramedVertex k (Idx F N)) → ((Idx F N → k) → ℤ) → Pole p (Idx F N) → ℂ_[p]
  isKernel : ∀ 𝔠, Q.IsKernel 𝔠 𝔭.μ (κ 𝔠)
  fund : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N
  isFund : IsFund fund
  hasEigen : HasEigen fund

namespace Zeta
variable {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

def chart : Matrix (Idx F N) (Idx F N) (Q2 p) :=
  .of fun i j => (F i.1).vec ((Z.basis j).map fun x => X.π i.1 (algebraMap K _ x)) i.2

def vx (γ : GL (Fin N) K × GL (Fin N) K) : FramedVertex k (Idx F N) := Z.ρ γ • ⟨1, Z.U⟩

variable [Algebra (Witt p) R] (𝔠 : Cut p) (S : Set (RamanujanSelberg.Pl K)) (f : (FiniteAdeles₈ K)ˣ → R) (φ : AdelicMatrix K N → R)

def coef (τ : List (GL (Fin N) K × GL (Fin N) K)) (a a' : FiniteAdelicGeneralLinear₂ K N) (α : Pole p (Idx F N)) : R :=
  extend 𝔠 (subs FramedVertex.U (τ.map Z.vx))
    (fun ψ => algebraMap (Witt p) R <| Function.invFun Subtype.val <|
      M.pair (Z.κ 𝔠 (τ.map Z.vx) ψ) (𝔈.pull (X.mulMat F a⁻¹ a' * Z.chart) (.single α)))
    fun l => (fun x => ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => f (a'.det / a.det / y.det)) (pr S x) * φ x)
      (a⁻¹.val * (Z.basis.equivFun.symm l).map (algebraMap K (FiniteAdeles₈ K)) * a'.val)

variable [TopologicalSpace R]

def ker (t : Pole p (Idx F N) → Matrix δ' δ R) : Ker K N R δ δ' := fun τ a a' => ∑' α, Z.coef 𝔠 S f φ τ a a' α • t α

def op (t : Pole p (Idx F N) → Matrix δ' δ R) (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : AdelicCochain K N R δ' → AdelicCochain K N R δ :=
  cap (Z.fund U') (Z.ker 𝔠 S f φ t)

end Zeta
end ArtinSoluble.L.Op
