import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]

variable (p C) in
structure Witt where
  Λ : Type
  [ring : CommRing Λ]
  [domain : IsDomain Λ]
  [isDiscreteValuationRingWitt : IsDiscreteValuationRing Λ]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [pComplete : PComplete p Λ]
  ι : Λ →+* C
  point : IsPoint ι
  unr : ∀ u ∈ Unr p, ∃ a, ι a = algebraMap (PadicAlgCl p) C u
attribute [instance] Witt.ring Witt.domain Witt.isDiscreteValuationRingWitt Witt.complete Witt.pComplete

namespace Site
variable (S)

def gal (b : S.β) (χ : S.X) : (S.K b.1)ˣ →ₜ* Aˣ := Blk.twist (onUnits (S.ψ b)) (onUnits (S.π b.1)) χ

def gap (b : S.β) (σ : Emb p (S.K b.1)) : ℕ := (S.top - S.wt b (side σ)).toNat

def δ (b : S.β) : (S.K b.1)ˣ →ₜ* Aˣ := onUnits (S.ψ b) * ∏ σ, emb A σ ^ S.gap b σ

abbrev Block (b : S.β) (χ : S.X) : Type := Blk.H (Blk.twist (S.δ b) (onUnits (S.π b.1)) χ)

set_option linter.unusedSectionVars false in
theorem shift (b : S.β) (χ : S.X) : Shift (S.gap b) (Blk.twist (S.δ b) (onUnits (S.π b.1)) χ) (S.gal b χ) := fun u => by
  let e : ((S.K b.1)ˣ →ₜ* Aˣ) →* A := ⟨⟨fun f => f u, rfl⟩, fun _ _ => rfl⟩
  show e (_ * _ * _) = e (_ * _) * _
  simp only [map_mul, map_prod, map_pow]
  exact mul_right_comm ..

def cls (b : S.β) (χ : S.X) (w : S.H b.1 → A) : Blk.H (S.gal b χ) := ofGal _ fun g _ => w g

structure Frames where
  F : ∀ u, Frame (S.K u)
  B : ∀ u, Blk.Bd (F u)

variable {S} in
def Frames.blocks (F : S.Frames) : S.Blocks where
  hi b χ := .span A {w | w ∈ S.Z b χ ∧ ∃ x, (F.F b.1).shift (S.shift b χ) x = S.cls b χ w}
  half s b χ := .span A {w | w ∈ S.Z b χ ∧ S.cls b χ w ∈ Submodule.span A ((F.B b.1).h (S.gal b χ) '' cmType (S.K b.1) s)}
  hi_le _ _ := Submodule.span_le.2 fun _ h => h.1
  half_le _ _ _ := Submodule.span_le.2 fun _ h => h.1

structure Below (S' : Site p C A ν) : Prop where
  le : S.K S.v ≤ S'.K S'.v
  ψ : ∀ j (g : S.H S.v) (g' : S'.H S'.v), g.1 = g'.1 → S'.ψ (S'.v, j) g' = S.ψ (S.v, j) g
  wt : ∀ j, S'.wt (S'.v, j) = S.wt (S.v, j)
  top : S'.top = S.top
  up : S'.up = S.up

end Site

variable (p A ν) in
structure Lift where
  U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A
  l : ν → Per p ℂ_[p]
  X : Matrix ν ν (Per p A)

namespace Lift
variable (L : Lift p A ν)

variable (S) in
structure Adapted : Prop where
  rep : S.IsRep L.U
  algebraic : Algebraic p C {a | ∃ (g : S.H S.v) (i j : ν), L.U g i j = a}
  l_ne : ∀ j, L.l j ≠ 0
  l_eq : ∀ j (w : weil (S.K S.v)), w.1 • L.l j = ((∏ σ : Emb p (S.K S.v), σ (recip w) ^ S.gap (S.v, j) σ : PadicAlgCl p) : ℂ_[p]) • L.l j
  period : ∀ (w : weil (S.K S.v)) i j, (S.δ (S.v, j) (recip w) : A) • L.X i j = ∑ k, L.U (Blk.gal w.1) i k • w.1 • L.X k j
  red_eq : ∀ i j, L.X i j - (if i = j then Per.map (isHom_scalarMap p A) (L.l j) else 0) ∈
    (RingHom.ker (IsJet.r (C := C) (A := A))).map (algebraMap A (Per p A))
  off : ∀ i j, i ∉ S.up ∨ j ∉ S.up → L.X i j = (if i = j then Per.map (isHom_scalarMap p A) (L.l j) else 0) ∧
    ∀ g : S.H S.v, L.U g i j = if i = j then (S.ψ (S.v, j) g : A) else 0

variable (S) in
def Maps (χ : S.H S.v → C) (w c : ν → S.H S.v → A) : Prop :=
  ∃ (x : weil (S.K S.v) → ν → Per p A) (s t : ν → Per p A), Continuous x ∧ ∀ g i,
    (∀ h, x (g * h) i = x g i + (χ (weilToGalois g) • (S.δ (S.v, i) (recip g) : A)) • g.1 • x h i) ∧
    Per.map (isHom_scalarMap p A) (L.l i) * x g i =
      algebraMap A _ (w i (weilToGalois g)) + ((χ (weilToGalois g) • (S.ψ (S.v, i) (weilToGalois g) : A)) • g.1 • s i - s i) ∧
    ∑ j, L.X i j * x g j = algebraMap A _ (c i (weilToGalois g)) + (∑ j, (χ (weilToGalois g) • L.U (Blk.gal g.1) i j) • g.1 • t j - t i)

def IsMap (N : S.Comp L.U) : Prop := ∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) →
  L.Maps S (fun g => χ (S.π S.v g)) (fun j => w (S.v, j)) (fun j => N.m χ w (S.v, j)) ∧ ∀ b : S.β, b.1 ≠ S.v → N.m χ w b = w b

end Lift

variable (C) in
structure Layer (ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) where
  S : Site p C A ν
  F : S.Frames
  M : S.Comp ρ

variable {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

def Layer.Descends (K K' : Layer C ρ) (i : ν) (χ : K.S.X) (χ' : K'.S.X) : Prop :=
  ∀ (L : Lift p A ν) (N : K.S.Comp L.U) (N' : K'.S.Comp L.U) (T : Stage C A ν), L.Adapted K.S → L.IsMap N → L.IsMap N' →
    K.M.Std N T.π T.I → K'.M.Std N' T.π T.I → (∀ (g : K.S.H K.S.v) i j, T.μ ((T.π * ρ g - L.U g * T.π) i j) = 0) →
    K'.F.blocks.Vanish K'.M N' T i χ' → K.F.blocks.Vanish K.M N T i χ

end ArtinSoluble.L.Crys
