import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety Function

variable {k : Type} [Field k] (X : Variety k) {Y : Variety k} [X.Projective] [Y.Projective] (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]

namespace ClassSpace

def Chain : Type 1 := X.Rep R →₀ ℝ deriving AddCommGroup, Module ℝ

variable {X R} in
def chain (E : X.Rep R) : Chain X R := Finsupp.single E 1

variable {X R} in
structure Fits (p : Seminorm ℝ (Chain X R)) : Prop where
  junk {E : X.Rep R} : ¬E.IsSheaf → p (chain E) = 0
  le {E : X.Rep R} : E.Standard → p (chain E) ≤ E.size
  add {E F G : X.Rep R} : E.Short F G → E.IsSheaf → F.IsSheaf → G.IsSheaf → p (chain F - (chain E + chain G)) = 0

def seminorm : Seminorm ℝ (Chain X R) := sSup {p | Fits p}

instance : SeminormedAddCommGroup (Chain X R) := (seminorm X R).toSeminormedAddCommGroup
instance : NormedSpace ℝ (Chain X R) := ⟨fun c x => (map_smul_eq_mul (seminorm X R) c x).le⟩

structure Hull where
  carrier : Type 1
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  [complete : CompleteSpace carrier]
  incl : Chain X R →ₗᵢ[ℝ] carrier
  dense : DenseRange incl

instance : Nonempty (Hull X R) :=
  ⟨⟨UniformSpace.Completion (Chain X R), UniformSpace.Completion.toComplₗᵢ, UniformSpace.Completion.denseRange_coe⟩⟩

@[irreducible] def hull : Hull X R := Classical.arbitrary _

end ClassSpace

def ClassSpace : Type 1 := (ClassSpace.hull X R).carrier

instance : NormedAddCommGroup (ClassSpace X R) := (ClassSpace.hull X R).group
instance : NormedSpace ℝ (ClassSpace X R) := (ClassSpace.hull X R).space
instance : CompleteSpace (ClassSpace X R) := (ClassSpace.hull X R).complete

def ClassSpace.incl : ClassSpace.Chain X R →ₗᵢ[ℝ] ClassSpace X R := (ClassSpace.hull X R).incl

variable {X R}

@[irreducible] def _root_.RamanujanBound.Variety.Rep.cl (E : X.Rep R) : ClassSpace X R := ClassSpace.incl X R (ClassSpace.chain E)

namespace ClassSpace

@[irreducible] def lift {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (P : X.Rep R → Prop) (μ : X.Rep R → B) : ClassSpace X R →L[ℝ] B :=
  Classical.epsilon fun T => ∀ E, P E → T E.cl = μ E

theorem lift_cl {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {P : X.Rep R → Prop} {μ : X.Rep R → B}
    (h : ∃ T : ClassSpace X R →L[ℝ] B, ∀ E, P E → T E.cl = μ E) {E : X.Rep R} (p : P E) : lift P μ E.cl = μ E := by
  unfold lift; exact Classical.epsilon_spec h E p

variable (R) in
def ord (V : X.Mod) : ClassSpace X R := (V.times R R).cl

instance instOne : One (ClassSpace X R) := ⟨ord R X.O⟩

def twist (g : X.G) : ClassSpace X R →L[ℝ] ClassSpace X R := lift Rep.IsSheaf fun E => (E.twist g).cl

def chi : ClassSpace X R →L[ℝ] ℝ := lift Rep.IsSheaf fun E => E.chi 0

open Classical in
def push (f : Map Y X) : ClassSpace Y R →L[ℝ] ClassSpace X R :=
  if _ : f.Linear then lift (fun E => E.IsSheaf ∧ E.RegularFrom (f.deg X.pol) 0) fun E => ((E.H 0).push f).cl else 0

open Classical in
def pull (f : Map Y X) : ClassSpace X R →L[ℝ] ClassSpace Y R :=
  if _ : f.Linear then lift (fun E => E.IsSheaf ∧ f.Acyclic .univ E.toMod) fun E => (E.pull f).cl else 0

end ClassSpace
end GaussianCohomology
