import Gln.AbcConjecture.NumberFields.Torelli.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

def HasResC (f : ℂ → ℂ) (c r : ℂ) : Prop :=
  Tendsto (fun s : ℝ => (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z) (𝓝[>] 0) (𝓝 r)

def planeResidue (f : ℂ → ℂ) (c : ℂ) : ℂ := limUnder (𝓝[>] (0 : ℝ)) fun s : ℝ => (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z

def divisorOfMultiset {X : Type} (T : Multiset X) : X →₀ ℤ := (T.map fun P => Finsupp.single P 1).sum

namespace Surf
variable (S : Surf)

def SurfaceContDiffAt (n : ℕ) (p q : ℤ) (a : S.C → ℂ) (P : S.C) : Prop := ContDiffAt ℝ n (S.rd p q a P) (S.pt P)

def AreaIntegrable (h : S.C → ℂ) : Prop := Integrable (S.dens h) S.area

def wt (P : S.C) : ℝ := ‖S.jac (S.loc (S.base P)) (chartAt ℂ (S.base P) P)‖ ^ 2

def meas (h : S.C → ℂ) : Measure S.C := S.area.withDensity fun P => ‖S.dens h P‖ₑ

def HasRes (a : S.C → ℂ) (P : S.C) (r : ℂ) : Prop := HasResC (S.rd 1 0 a P) (S.pt P) r

def res (a : S.C → ℂ) (P : S.C) : ℂ := planeResidue (S.rd 1 0 a P) (S.pt P)

def lap (u : S.C → ℂ) : S.C → ℂ := S.delBar₂ 1 (S.del 0 u)

def IsMeromorphicTensor (p : ℤ) (a : S.C → ℂ) : Prop := ∀ P, S.IsMeromorphicTensorAt p a P

def IsDiv (p : ℤ) (a : S.C → ℂ) (D : S.C →₀ ℤ) : Prop := S.IsMeromorphicTensor p a ∧ ∀ P, S.ord p a P = (D P : ℤ)

def Nice (p : ℤ) (a : S.C → ℂ) : Prop := S.IsMeromorphicTensor p a ∧ ∀ P, 0 ≤ S.ord p a P → S.HolAt p a P

def PoleAt (p : ℤ) (a : S.C → ℂ) (P : S.C) (m : ℂ → ℂ) : Prop := MeromorphicAt m (S.pt P) ∧
  ∃ u : ℂ → ℂ, ContDiffAt ℝ 1 u (S.pt P) ∧ S.rd p 0 a P =ᶠ[𝓝[≠] S.pt P] m + u

def LogFn (h : S.C → ℂ) (m : S.C →₀ ℂ) : Prop := ∀ P, ∃ u : ℂ → ℂ, ContDiffAt ℝ 2 u (S.pt P) ∧
  ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P ∨ m P = 0 → h (S.loc P z) = m P * (Real.log (‖z - S.pt P‖ ^ 2) : ℝ) + u z

structure IsIso (S' : Surf) (σ : S.C ≃ₜ S'.C) : Prop where
  fwd : ∀ ψ U, S.Param ψ U → S'.Param (σ ∘ ψ) U
  inv : ∀ ψ U, S'.Param ψ U → S.Param (σ.symm ∘ ψ) U

def back (S' : Surf) (σ : S.C → S'.C) (p q : ℤ) (a : S'.C → ℂ) (P : S.C) : ℂ := S'.pull p q a (σ ∘ S.loc P) (S.pt P)

end Surf

structure Places (F X : Type) [Field F] [Algebra ℂ F] where
  dv : F → X →₀ ℤ
  mul : ∀ f g, f ≠ 0 → g ≠ 0 → dv (f * g) = dv f + dv g
  add : ∀ f g P, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (dv f P) (dv g P) ≤ dv (f + g) P
  const : ∀ r : ℂ, dv (algebraMap ℂ F r) = 0
  val : ∀ f P, dv f P = 0 → ∃ r : ℂ, f = algebraMap ℂ F r ∨ 0 < dv (f - algebraMap ℂ F r) P
  deg : ∀ f, (dv f).degree = 0

namespace Places
variable {F X : Type} [Field F] [Algebra ℂ F] (V : Places F X)

def L (D : X →₀ ℤ) : Submodule ℂ F where
  carrier := {f | f = 0 ∨ 0 ≤ V.dv f + D}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    by_cases h : f + g = 0
    · exact Or.inl h
    by_cases h1 : f = 0
    · simpa [h1] using hg
    by_cases h2 : g = 0
    · simpa [h2] using hf
    refine Or.inr fun P => ?_
    have a := hf.resolve_left h1 P
    have b := hg.resolve_left h2 P
    have c := V.add f g P h1 h2 h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at a b ⊢
    omega
  smul_mem' := by
    intro r f hf
    by_cases h1 : f = 0
    · exact Or.inl (by simp [h1])
    by_cases h2 : r = 0
    · exact Or.inl (by simp [h2])
    refine Or.inr ?_
    rw [Algebra.smul_def, V.mul _ _ (by simpa using h2) h1, V.const, zero_add]
    exact hf.resolve_left h1

def l (D : X →₀ ℤ) : ℕ := Module.finrank ℂ (V.L D)

def PlacesRiemannRoch (g : ℕ) (K : X →₀ ℤ) : Prop := K.degree = 2 * g - 2 ∧ ∀ D, (V.l D : ℤ) = V.l (K - D) + D.degree + 1 - g

end Places

structure Surf.MeromorphicFunctionField₃ (S : Surf) where
  F : Type
  [field : Field F]
  [alg : Algebra ℂ F]
  V : Places F S.C
  r : F → S.C → ℂ
  nice : ∀ f, S.Nice 0 (r f)
  div : ∀ f, f ≠ 0 → S.IsDiv 0 (r f) (V.dv f)
  add : ∀ f g, r (f + g) =ᶠ[cofinite] r f + r g
  mul : ∀ f g, r (f * g) =ᶠ[cofinite] r f * r g
  const : ∀ a : ℂ, r (algebraMap ℂ F a) = fun _ => a
  onto : ∀ a, S.IsMeromorphicTensor 0 a → ∃ f, r f =ᶠ[cofinite] a

attribute [instance] Surf.MeromorphicFunctionField₃.field Surf.MeromorphicFunctionField₃.alg

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

structure Surf.Map (S : Surf) (Λ : AddSubgroup W) where
  lf : S.C → ℂ → W
  an : ∀ P, AnalyticAt ℂ (lf P) (S.pt P)
  glue : ∀ P, ∀ᶠ z in 𝓝 (S.pt P), lf P z - lf (S.loc P z) (S.pt (S.loc P z)) ∈ Λ

abbrev Surf.Map.curve {S : Surf} {Λ : AddSubgroup W} (m : S.Map Λ) : Curve Λ := ⟨S, m.lf, m.an, m.glue⟩

instance instDiscreteTopologySubtypeMemSubmoduleComplexAddSubgroupComapToAddMonoidHomSubtype {Λ : AddSubgroup W} [h : DiscreteTopology Λ] (K : Submodule ℂ W) :
    DiscreteTopology (Λ.comap K.subtype.toAddMonoidHom) :=
  DiscreteTopology.of_continuous_injective (β := Λ) (f := fun x => ⟨x.1.1, x.2⟩) (by fun_prop)
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun y : Λ => (y : W)) e))

def Level (Λ : AddSubgroup W) (n : ℕ) (s : W → ℂ) : Prop := (∃ χ, Sec Λ n χ s) ∧ Hol n s ∧ s ≠ 0

def hol (n : ℕ) (s : W → ℂ) (z : W) : ℂ := exp (π * n * (‖z‖ ^ 2 : ℝ) / 2) * s z

def logNormSqDeriv (n : ℕ) (s : W → ℂ) (v z : W) : ℂ := fderiv ℂ (hol n s) z v / hol n s z - π * n * ⟪z, v⟫_ℂ

namespace Curve
variable {Λ : AddSubgroup W} (c : Curve Λ)

abbrev toMap : c.toSurf.Map Λ := ⟨c.lf, c.an, c.glue⟩

abbrev push {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] (Λ' : AddSubgroup W') (T : W →L[ℂ] W')
    (h : ∀ l ∈ Λ, T l ∈ Λ') (e : W') : Curve Λ' where
  toSurf := c.toSurf
  lf P z := T (c.lf P z) + e
  an P := ((T.analyticAt _).comp (c.an P)).add analyticAt_const
  glue P := (c.glue P).mono fun z hz => by simpa using h _ hz

abbrev shift (e : W) : Curve Λ := c.push Λ (.id ℂ W) (fun _ h => h) e

abbrev neg : Curve Λ := c.push Λ (-.id ℂ W) (fun _ h => Λ.neg_mem h) 0

abbrev restrict (K : Submodule ℂ W) (h : Splits Λ K) : Curve (Λ.comap K.subtype.toAddMonoidHom) :=
  c.push _ K.orthogonalProjectionOnto h 0

def deg : ℂ := c.int c.mu

def Zeros (n : ℕ) (s : W → ℂ) (e : W) (Z : Multiset c.C) : Prop := ∀ P,
  analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P) = (open Classical in Z.count P : ℕ)

def sum (T : Multiset c.C) : W := (T.map c.x).sum

def aj (D : c.C →₀ ℤ) : W := D.sum fun P n => n • c.x P

def Emb : Prop := (∀ P Q, c.x P - c.x Q ∈ Λ → P = Q) ∧ ∀ P, c.vel P ≠ 0

end Curve

end AbcNumberFields.Torelli
