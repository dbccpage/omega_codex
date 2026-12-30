import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszPowers
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing
variable {B R α α' β : Type} [CommRing B] [CommRing R]

variable (R) in
def mon : FreeMonoid α →* FreeAlgebra R α := FreeMonoid.lift (FreeAlgebra.ι R)

def chg (g : B →+* R) : FreeAlgebra B α →+* FreeAlgebra R α :=
  letI := g.toAlgebra; (FreeAlgebra.lift B (FreeAlgebra.ι R (X := α))).toRingHom

def form (ψ : B →+* R) (u : FreeMonoid α → R) : FreeAlgebra B α →ₛₗ[ψ] R :=
  letI := ψ.toAlgebra; let l := (FreeAlgebra.basisFreeMonoid B α).constr ℕ u; ⟨l.toAddHom, l.map_smul⟩

structure Mod (R α β : Type) [CommRing R] where
  H : ℤ → ModuleCat.{0} R
  Z : α → ∀ i, Module.End R (H i)
  T : β → ∀ i, Module.End R (H i)

namespace Mod
variable (M : Mod B α β)

abbrev E : Type := ∀ i, Module.End B (M.H i)

def act : FreeAlgebra B α →ₐ[B] M.E := FreeAlgebra.lift B M.Z

def ker : Submodule B (FreeAlgebra B α) := LinearMap.ker M.act.toLinearMap

protected structure Finite : Prop where
  finite : ∀ i, Module.Finite B (M.H i)
  bounded : ∃ b : ℤ, ∀ i, b < |i| → Subsingleton (M.H i)

abbrev comap (a : α' → α) : Mod B α' β := ⟨M.H, M.Z ∘ a, M.T⟩

def map (g : B →+* R) : Mod R α β :=
  letI := g.toAlgebra; ⟨fun i => .of R (TensorProduct B R (M.H i)), fun a i => (M.Z a i).baseChange R, fun b i => (M.T b i).baseChange R⟩

def Ext (M' : Mod R α β) (g : B →+* R) : Prop := letI := g.toAlgebra; ∃ e : ∀ i, TensorProduct B R (M.H i) ≃ₗ[R] M'.H i,
  (∀ a i, (e i).conj ((M.Z a i).baseChange R) = M'.Z a i) ∧ ∀ b i, (e i).conj ((M.T b i).baseChange R) = M'.T b i

variable {M} in
def Ext.hom {M' : Mod R α β} {g : B →+* R} (X : M.Ext M' g) : M.E →+* M'.E := letI := g.toAlgebra
  RingHom.pi fun i => (X.choose i).conjRingEquiv.toRingHom.comp ((Module.End.baseChangeHom B R (M.H i)).toRingHom.comp (Pi.evalRingHom _ i))

structure Line (j : ℤ) (ε : M.E) (I : Ideal B) : Prop where
  off : ∀ i ≠ j, ε i = 0
  top : ∃ ξ, ε j ξ = ξ ∧ (∀ h, ∃ r : B, ε j h = r • ξ) ∧ ∀ r : B, r • ξ = 0 ↔ r ∈ I

end Mod

section
variable {𝔼 : Type} [Ring 𝔼] [Algebra R 𝔼]

def Val (ε f : 𝔼) (r : R) : Prop := ε * f * ε = r • ε

structure IsCorner (z ε : 𝔼) : Prop where
  idem : ε * ε = ε
  left : ε * z = z
  right : z * ε = z
  inv : ∃ u, z * u = ε ∧ u * z = ε

variable (R) [IsLocalRing R]

def Small (z : 𝔼) : Prop := ∃ n : ℕ, z ^ n ∈ maximalIdeal R • (⊤ : Submodule R 𝔼)

structure IsFit (z ε : 𝔼) : Prop where
  idem : ε * ε = ε
  comm : Commute z ε
  inv : ∃ u, z * u = ε ∧ u * z = ε
  small : Small R (z * (1 - ε))
end

abbrev cst (y : (ℕ → B) →+* R) : B →+* R := y.comp (Pi.constRingHom ℕ B)

inductive Lim (y : (ℕ → B) →+* R) (K : Submodule B (FreeAlgebra B α)) : (ℕ → FreeAlgebra B α) → FreeAlgebra R α → Prop
  | term (c : ℕ → B) (b) : Lim y K (fun m => c m • b) (y c • chg (cst y) b)
  | null {f} : (∀ m, f m ∈ K) → Lim y K f 0
  | add {f f' F F'} : Lim y K f F → Lim y K f' F' → Lim y K (f + f') (F + F')

def andThen {R' : Type} [CommRing R'] (y : (ℕ → B) →+* R) (s : (ℕ → R) →+* R') : (ℕ → B) →+* R' :=
  s.comp (RingHom.pi fun n => y.comp (RingHom.pi fun m => Pi.evalRingHom _ (Nat.pair n m)))

def keep {G : Type*} (f : ℕ → G) (k : ℕ) : G := f k.unpair.2

def sharp {G : Type*} [Monoid G] (f : ℕ → G) (k : ℕ) : G := f k.unpair.2 ^ k.unpair.1

def Near [IsLocalRing B] (s : (ℕ → B) →+* R) : Prop :=
  ∀ a : ℕ → B, (∀ k : ℕ, ∀ᶠ n in ArtinSoluble.NatHyperfilter, a n ∈ maximalIdeal B ^ k) → s a = 0

def Perf (x : B →+* R) (Y : OperatorCalculus.Cx B) : Prop := ∀ i, ∃ r, OperatorCalculus.RankAt x (𝟙 Y) i r

def Moved [IsLocalRing B] (y : (ℕ → B) →+* R) : Prop := ∀ {A : Type} [CommRing A] (x : A →+* B) (Y : OperatorCalculus.Cx A),
  Perf ((residue B).comp x) Y → Perf (y.comp (x.compLeft ℕ)) (OperatorCalculus.pi fun _ : ℕ => Y)

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
