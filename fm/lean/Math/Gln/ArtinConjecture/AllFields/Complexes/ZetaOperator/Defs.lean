import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
open scoped TensorProduct
variable {p n q r : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K))

abbrev inc {Γ Γ' I A : Type} [AddCommGroup A] [Module R A] (Φ : Sys R Γ I A) (Ψ : Sys R Γ' I A) : Φ.Ch →ₗ[R] Ψ.Ch := Φ.map Ψ id id

variable (R) in
def mass : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] R := Sys.desc _ fun s f => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, f x.out else 0

variable (p n) in
def lat : Subgroup (GA K n) := (cong p K n).comap (part Sᶜ)

def Begins (a : GA K (n + 1)) (y : Mat K n (n + 1)) : Prop := idem S • a.val.submatrix id Fin.castSucc = idem S • y

def thetaKer (f : GA K (n + 1) → W) (z : Pt n (n + 1) K) : W := ∑ᶠ x : GA K (n + 1) ⧸ lat p (n + 1) S,
  if h : ∃ a : GA K (n + 1), a = x ∧ Begins S a (z.2 * z.1.val) then
    (X.orientationGenerator R z.1 h.choose * stdTest (idem Sᶜ • (h.choose⁻¹.val * z.2 * z.1.val))) • f h.choose else 0

def thetaLat (j : SubspaceFlagVertex K (n + 1)) (z : Pt n (n + 1) K) : Set (GA K n) :=
  let T (k : GA K (n + 1)) := {x : GA K n | ∃ u ∈ cong p K (n + 1), Begins S (X.emb j.g * u * k) (z.2 * x.val)}
  {x ∈ T (Classical.epsilon fun k => k ∈ cong 1 K (n + 1) ∧ (T k).Nonempty) | z.1⁻¹ * x ∈ lat p n S}

def thetaCo {M : Type} [AddCommGroup M] (c : Ker n (n + 1) K R) (η : List (SubspaceFlagVertex K n) → (GA K n → W) → M) (s : List (SubspaceFlagVertex K (n + 1))) (f : GA K (n + 1) → W) : M :=
  X.transfer (deg K * n * (n + 1)) c id (thetaLat X S) η s (thetaKer (R := R) X S f)

variable (K q) in
abbrev Chr : Type := (Af K)ˣ →* Multiplicative (ZMod q)

variable (R) in
def univ (τ : Chr q K) : (Af K)ˣ →* (Cyc R q)ˣ := ((MonoidAlgebra.of R _).comp τ).toHomUnits

variable (p) in
structure IsRetr (τ : Chr q K) : Prop where
  pow : ∃ e, q = p ^ (e + 1)
  smooth : IsLocallyConstant (τ ∘ part S)
  root : ∃ σ : Kˣ, σ ^ q = 1 ∧ τ (part S (princ σ)) = .ofAdd 1

def rk : ℕ := deg K + S.ncard - 1

structure IsBasis (u : Fin (r + 1) → Kˣ) (σ : Fin (r + 1)) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) : Prop where
  pow : ∃ e, q = p ^ (e + 1)
  pic : ∃ m, ¬ p ∣ m ∧ ∀ x : (Af K)ˣ, ∃ a, IsSUnit S (x ^ m * princ a)
  card : r = rk S
  unit : ∀ a, IsSUnit S (princ (u a))
  root : u σ ^ q = 1
  smooth : ∀ a, IsLocallyConstant (τ a ∘ part S)
  dual : ∀ a b, τ a (part S (princ (u b))) = .ofAdd (if a = b then 1 else 0)
  cls : ∀ a, IsClassFn S (ψ a)
  kummer : ∃ ζ : K, IsPrimitiveRoot ζ p ∧ ∀ a, ∀ v ∉ S,
    v.valuation K ((u a : K) ^ ((Ideal.absNorm v.asIdeal - 1) / p) - ζ ^ (ψ a (unif v)).toAdd.val) < 1

structure IsInv (τ : Chr q K) (ω : Fix R q (X.one S (univ R τ)).Ch) : Prop where
  deg : ω ∈ DifferentialGrading.X (rk S)
  cycle : d ω = 0
  inv : ∀ h : GA K 1, ∃ y, Fix.map (Sys.map _ _ id fun f a => f (a * part Sᶜ h)) ω = ω + d y

structure IsTop (τ : Chr q K) (ω : Fix R q (X.one S (univ R τ)).Ch) : Prop extends IsInv X S τ ω where
  gen : ∀ ω', IsInv X S τ ω' → ∃ (a : R) (y : _), ω' = a • ω + d y

variable (n R) in
structure Hyp (X : Side p K) (S : Set (Pl K)) where
  W : Type
  [group : AddCommGroup W]
  [module : Module R W]
  π : Submodule R (GA K n → W)
  𝓘 : Types

attribute [instance] Hyp.group Hyp.module

namespace Hyp
variable {X S} (H : Hyp n R X S) (χ : (Af K)ˣ →* Rˣ) (τ : Chr q K) (b : Bool) (B : Set Bool)

abbrev Ok : Prop := X.IsStep S H.π χ H.𝓘
abbrev low : OrdinaryCoefficientSystem n K R H.W := X.low S H.π H.𝓘
abbrev high : OrdinaryCoefficientSystem (n + 1) K R H.W := X.high S H.π χ H.𝓘 B
abbrev edge : OrdinaryCoefficientSystem (n + 1) K R H.W := X.ends S H.π χ H.𝓘 {b}
abbrev endMap : (H.edge χ b).Ch →ₗ[R] H.low.Ch ⊗[R] (X.one S χ).Ch := X.endMap S b H.π χ H.𝓘 {b}

def aug : (H.edge 1 b).Ch →ₗ[R] H.low.Ch := (TensorProduct.rid R _).toLinearMap ∘ₗ (mass R X S).lTensor _ ∘ₗ H.endMap 1 b

def theta (c : Ker n (n + 1) K R) : (H.high 1 .univ).Ch →ₗ[R] H.low.Ch := Sys.desc _ (thetaCo X S c (Sys.of _))

variable (q) in
def ext : Hyp n (Cyc R q) X S := ⟨Cyc R q ⊗[R] H.W, .span _ ((fun (f : GA K n → H.W) a => (1 : Cyc R q) ⊗ₜ[R] f a) '' H.π), H.𝓘⟩

variable (q) in
def upW : H.W →ₛₗ[algebraMap R (Cyc R q)] (H.ext q).W where
  toFun w := (1 : Cyc R q) ⊗ₜ[R] w
  map_add' := TensorProduct.tmul_add _
  map_smul' a w := (TensorProduct.tmul_smul a _ w).trans (algebraMap_smul (Cyc R q) a _).symm

variable (q) in
def augmentationCoefficientMap : (H.ext q).W →ₛₗ[(Cyc.aug R q).toRingHom] H.W := show Cyc R q ⊗[R] H.W →ₛₗ[(Cyc.aug R q).toRingHom] H.W from
  { toFun := TensorProduct.lift (LinearMap.lsmul R H.W ∘ₗ (Cyc.aug R q).toLinearMap)
    map_add' := map_add _
    map_smul' a w := by induction w <;> simp_all [TensorProduct.smul_tmul', mul_smul] }

def red : ((H.ext q).high (univ R τ) B).Ch →ₛₗ[(Cyc.aug R q).toRingHom] (H.high 1 B).Ch := change (H.augmentationCoefficientMap q) _ _

def times (ω : Fix R q (X.one S (univ R τ)).Ch) (x : H.low.Ch) : Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] (X.one S (univ R τ)).Ch) :=
  fun k => change (H.upW q) H.low (H.ext q).low (H.low.scale (fun i => (-1) ^ (k * i.natAbs)) x) ⊗ₜ ω k

def FromEnd (ω : Fix R q (X.one S (univ R τ)).Ch) (z : H.low.Ch → H.low.Ch) (f : H.low.Ch → Fix R q ((H.ext q).high (univ R τ) {b}).Ch) : Prop :=
  ∃ e : H.low.Ch →ₗ[R] Fix R q ((H.ext q).edge (univ R τ) b).Ch, IsHom (deg K * n + rk S : ℕ) e ∧
    Htpy R (deg K * n + rk S : ℕ) f (Fix.map (inc _ _) ∘ e) ∧ Htpy R (rk S) (Fix.map ((H.ext q).endMap _ b) ∘ e) (H.times τ ω ∘ z)

end ArtinAllFields.Zeta.Hyp
