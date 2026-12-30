import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField Metric

section
variable (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

class IsParameter (t : Ω) : Prop where
  transcendental : Transcendental k t
  isAlgebraic : Algebra.IsAlgebraic k⟮t⟯ Ω

def regular (t : Ω) (S : Set k) : Subalgebra k Ω where
  carrier := {x | ∀ c ∈ S, ∀ v : Place k Ω, (t - algebraMap k Ω c)⁻¹ ∉ v.ring → x ∈ v.ring}
  mul_mem' hx hy c hc v h := mul_mem (hx c hc v h) (hy c hc v h)
  add_mem' hx hy c hc v h := add_mem (hx c hc v h) (hy c hc v h)
  algebraMap_mem' a _ _ v _ := v.algebraMap_mem a

def polar (t : Ω) : Submodule k Ω :=
  (regular k t .univ).toSubmodule ⊓ (regular k t⁻¹ .univ).toSubmodule.comap (.mulLeft k t⁻¹)

structure IsCanonicalPencil [IsAlgClosed k] [CharZero k] [IsFunctionField k Ω] (t r : Ω) : Prop where
  transcendental : Transcendental k t
  ne_zero : r ≠ 0
  divisor_eq : canonicalDivisor k t = (principalDivisor k t)⁻ + principalDivisor k r

end

section
variable (k : Type) {Ω : Type} [NormedField k] [Field Ω] [Algebra k Ω] (t : Ω)

structure IsGaussValuation (v : AbsoluteValue Ω ℝ) : Prop where
  isNonarchimedean : IsNonarchimedean v
  map_algebraMap (c : k) : v (algebraMap k Ω c) = ‖c‖
  map_sub (c : k) : v (t - algebraMap k Ω c) = max 1 ‖c‖

def gaussNorm (x : Ω) : ℝ := ⨆ v : {v // IsGaussValuation k t v}, v.1 x

abbrev inside : Subalgebra k Ω := regular k t (closedBall 0 1)

abbrev outside : Subalgebra k Ω := regular k t⁻¹ (ball 0 1)

structure IsCompletion (B : Type) [NormedCommRing B] [CompleteSpace B] [Algebra Ω B] : Prop where
  norm_algebraMap (x : Ω) : ‖algebraMap Ω B x‖ = gaussNorm k t x
  denseRange : DenseRange (algebraMap Ω B)

end

structure IsCharacter {P A : Type} [Group P] [TopologicalSpace P] [Add A] [TopologicalSpace A]
    (M : Subgroup P) (β : P → A) : Prop where
  continuousOn : ContinuousOn β M
  map_mul : ∀ γ ∈ M, ∀ δ ∈ M, β (γ * δ) = β γ + β δ

structure IsDualBasis {ι P A : Type} [DecidableEq ι] [Group P] [TopologicalSpace P] [Ring A]
    [TopologicalSpace A] (M : Subgroup P) (e : ι → P) (β : ι → P → A) : Prop where
  closure_eq : closure (Subgroup.closure (Set.range e) : Set P) = M
  isCharacter (i : ι) : IsCharacter M (β i)
  apply_eq (i j : ι) : β i (e j) = if i = j then 1 else 0

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
