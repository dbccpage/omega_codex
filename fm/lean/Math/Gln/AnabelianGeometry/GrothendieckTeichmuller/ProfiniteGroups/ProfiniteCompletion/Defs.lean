import Mathlib

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ProfiniteGrp

def Hat (G : Type) [Group G] : Type := ProfiniteCompletion.completion (GrpCat.of G)

section
variable (G : Type) [Group G]
instance : Group (Hat G) := inferInstanceAs (Group (ProfiniteCompletion.completion (GrpCat.of G)))
instance : TopologicalSpace (Hat G) :=
  inferInstanceAs (TopologicalSpace (ProfiniteCompletion.completion (GrpCat.of G)))
instance : IsTopologicalGroup (Hat G) :=
  inferInstanceAs (IsTopologicalGroup (ProfiniteCompletion.completion (GrpCat.of G)))
instance : CompactSpace (Hat G) :=
  inferInstanceAs (CompactSpace (ProfiniteCompletion.completion (GrpCat.of G)))
instance : TotallyDisconnectedSpace (Hat G) :=
  inferInstanceAs (TotallyDisconnectedSpace (ProfiniteCompletion.completion (GrpCat.of G)))
instance : T2Space (Hat G) :=
  inferInstanceAs (T2Space (ProfiniteCompletion.completion (GrpCat.of G)))
end

def Hat.of {G : Type} [Group G] : G →* Hat G := (ProfiniteCompletion.eta (GrpCat.of G)).hom

section
variable {G : Type} [Group G] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

def Hat.lift (f : G →* P) : Hat G →ₜ* P :=
  (ProfiniteCompletion.lift (G := GrpCat.of G) (P := ProfiniteGrp.of P) (GrpCat.ofHom f)).hom

theorem Hat.lift_of (f : G →* P) (g : G) : Hat.lift f (Hat.of g) = f g :=
  congrArg (fun h => h.hom g)
    (ProfiniteCompletion.lift_eta (G := GrpCat.of G) (P := ProfiniteGrp.of P) (GrpCat.ofHom f))

theorem Hat.dense : DenseRange (Hat.of : G → Hat G) := ProfiniteCompletion.denseRange (GrpCat.of G)

abbrev ProfiniteInt₃ : Type := Hat (Multiplicative ℤ)

def zp (g : P) (m : ProfiniteInt₃) : P := Hat.lift (zpowersHom P g) m

def lp (g : P) (m : ProfiniteInt₃) : P := zp g m * zp g m * g

abbrev F2 : Type := Hat (FreeGroup (Fin 2))
def fx : F2 := Hat.of (FreeGroup.of 0)
def fy : F2 := Hat.of (FreeGroup.of 1)

def ev (a b : P) : F2 →ₜ* P := Hat.lift (FreeGroup.lift ![a, b])
end

def artinBraidRelations (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {r | ∃ i j : Fin n, (i.1 + 1 = j.1 ∧
      r = .of i * .of j * .of i * (.of j * .of i * .of j)⁻¹) ∨
    (i.1 + 1 < j.1 ∧ r = .of i * .of j * (.of j * .of i)⁻¹)}

abbrev Br (n : ℕ) : Type := PresentedGroup (artinBraidRelations n)

def sg (i : Fin 3) : Hat (Br 3) := Hat.of (PresentedGroup.of i)
def x12 := sg 0 ^ 2
def x23 := sg 1 ^ 2
def pureBraidGenerator34 := sg 2 ^ 2
def x13 := sg 1 * x12 * (sg 1)⁻¹
def x24 := sg 2 * x23 * (sg 2)⁻¹

def act (m : ProfiniteInt₃) (f : F2) : F2 →ₜ* F2 := ev (lp fx m) (f⁻¹ * lp fy m * f)

structure IsGrothendieckTeichmullerPair (m : ProfiniteInt₃) (f : F2) : Prop where
  der : f ∈ (commutator F2).topologicalClosure
  two : f * ev fy fx f = 1
  three : ev (fx * fy)⁻¹ fx f * zp (fx * fy)⁻¹ m * ev fy (fx * fy)⁻¹ f * zp fy m * f * zp fx m = 1
  five : ev x12 (x23 * x24) f * ev (x13 * x23) pureBraidGenerator34 f =
    ev x23 pureBraidGenerator34 f * ev (x12 * x13) (x24 * pureBraidGenerator34) f * ev x12 x23 f
  bij : Function.Bijective (act m f)

abbrev RatFuncClosure₂ : Type := AlgebraicClosure (RatFunc ℚ)
abbrev RatFuncAbsoluteGaloisGroup : Type := RatFuncClosure₂ ≃ₐ[RatFunc ℚ] RatFuncClosure₂
def tt : RatFuncClosure₂ := algebraMap (RatFunc ℚ) RatFuncClosure₂ RatFunc.X
abbrev Qb : Type := algebraicClosure ℚ RatFuncClosure₂

def GeometricGaloisGroup₂ : Subgroup RatFuncAbsoluteGaloisGroup where
  carrier := {a | ∀ c : Qb, a c = c}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb c => by simp [ha c, hb c]
  inv_mem' := fun {a} ha c => by
    have := ha c
    exact (AlgEquiv.symm_apply_eq a).2 this.symm

def Ine (V : ValuationSubring RatFuncClosure₂) : Set GeometricGaloisGroup₂ :=
  {a | ∀ v ∈ V, V.valuation (a.1 v - v) < 1}

def Geo (V : ValuationSubring RatFuncClosure₂) : Prop := ∀ c : Qb, (c : RatFuncClosure₂) ∈ V

def InertiaOutsideCusps : Subgroup GeometricGaloisGroup₂ :=
  (Subgroup.closure (⋃ V ∈ {V : ValuationSubring RatFuncClosure₂ | Geo V ∧ V.valuation tt = 1 ∧
    V.valuation (1 - tt) = 1}, Ine V)).topologicalClosure

def Gen (j : Qb →+* ℂ) (π : GeometricGaloisGroup₂ →ₜ* F2) (u : RatFuncClosure₂) (g : F2) : Prop :=
  (∃ V : ValuationSubring RatFuncClosure₂, Geo V ∧ V.valuation u < 1 ∧ π '' Ine V = Set.range (zp g)) ∧
  ∀ a : GeometricGaloisGroup₂, π a = g → ∀ (N : ℕ) (r : RatFuncClosure₂) (z : Qb), 0 < N → r ^ N = u →
    j z = Complex.exp (2 * Real.pi * Complex.I / N) → a.1 r = z * r

def Ind (π : GeometricGaloisGroup₂ →ₜ* F2) (σ : Qb ≃ₐ[ℚ] Qb) (e : F2 → F2) : Prop :=
  ∃ a : RatFuncAbsoluteGaloisGroup, (∀ c : Qb, a c = σ c) ∧ ∀ g g' : GeometricGaloisGroup₂, g'.1 = a * g.1 * a⁻¹ → π g' = e (π g)

structure Mark (j : Qb →+* ℂ) (π : GeometricGaloisGroup₂ →ₜ* F2) : Prop where
  onto : Function.Surjective π
  ker : π.toMonoidHom.ker = InertiaOutsideCusps
  zero : Gen j π tt fx
  one : Gen j π (1 - tt) fy
  cj : ∀ σ : Qb ≃ₐ[ℚ] Qb, (∀ c, j (σ c) = starRingEnd ℂ (j c)) → Ind π σ (ev fx⁻¹ fy⁻¹)

def Main : Prop :=
  ∀ j : Qb →+* ℂ, ∃ π : GeometricGaloisGroup₂ →ₜ* F2, Mark j π ∧
    (∀ σ, ∃! s : ProfiniteInt₃ × F2, IsGrothendieckTeichmullerPair s.1 s.2 ∧ Ind π σ (act s.1 s.2)) ∧
    (∀ m f, IsGrothendieckTeichmullerPair m f → ∃! σ, Ind π σ (act m f))

end PadicSections.GrothendieckTeichmullerTheory
