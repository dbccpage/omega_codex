import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
noncomputable section

section Any
variable {k : Type} [Field k] {X : Cv k}
open Classical in
def vl (W : Place k X.F) (f : X.F) : k := if h : ∃ c : k, Val W f c then h.choose else 0
def cl (W Z : Place k X.F) : J X :=
  (QuotientAddGroup.mk (⟨Finsupp.single W 1 - Finsupp.single Z 1, by
    rw [DegreeZeroDivisors₂, AddMonoidHom.mem_ker, map_sub]; simp⟩ : DegreeZeroDivisors₂ X) : DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))
structure Gd (Z : Place k X.F) (u y : X.F) : Prop where
  u0 : Val Z u 0
  y0 : Val Z y 0
  ne : u ≠ 0
  gen : ∀ f : X.F, ∃ p q : k[X][X], aevalAeval u y q ≠ 0 ∧ f * aevalAeval u y q = aevalAeval u y p
  eqn : ∃ G : k[X][X], aevalAeval u y G = 0 ∧ (derivative G).evalEval 0 0 ≠ 0
def HasFiniteIndexDivisibleFixed {Δ M : Type} [AddCommGroup M] (a : Δ → M →+ M) (l : ℕ) : Prop :=
  ∃ U : AddSubgroup M, (∀ x ∈ U, ∀ δ : Δ, a δ x = x) ∧ (∀ x ∈ U, ∃ y ∈ U, l • y = x) ∧
    ∃ S : Finset M, ∀ x : M, (∀ δ : Δ, a δ x = x) → ∃ s ∈ S, x - s ∈ U
end Any

section Nrm
variable {C : Type} [NontriviallyNormedField C] {X : Cv C}
structure IsChartAtPlace (u y : X.F) (pl : C → Place C X.F) : Prop where
  y0 : Val (pl 0) y 0
  par : ∀ᶠ a : C in 𝓝 0, Val (pl a) u a
  reg : ∀ f ∈ (pl 0).1, (∀ᶠ a : C in 𝓝 0, f ∈ (pl a).1) ∧
    ∃ d : C, HasStrictDerivAt (fun a : C => vl (pl a) f) d 0 ∧ (ord (pl 0) f = 1 → d ≠ 0)
  unq : ∃ δ : ℝ, 0 < δ ∧ ∀ (W : Place C X.F) (a b : C), Val W u a → Val W y b → ‖a‖ < δ → ‖b‖ < δ → W = pl a
def cs {I : Type} [Fintype I] (pl : I → C → Place C X.F) (a : I → C) : J X := ∑ i : I, cl (pl i (a i)) (pl i 0)
def Cvg (𝓕 : Filter ℕ) (W : ℕ → Place C X.F) (Z : Place C X.F) : Prop :=
  ∀ f ∈ Z.1, (∀ᶠ n : ℕ in 𝓕, f ∈ (W n).1) ∧ Tendsto (fun n : ℕ => vl (W n) f) 𝓕 (𝓝 (vl Z f))
end Nrm

def JacobianDivisibleCharZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (n : ℕ), 1 ≤ n →
  ∀ x : J X, ∃ y : J X, n • y = x
def TorsionCardCharZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (g n : ℕ), IsRiemannGenus k X.F g →
  (n : k) ≠ 0 → (Tor X n).ncard = n ^ (2 * g)

end
end AbsoluteGrothendieck.CurvePlaceCharts
