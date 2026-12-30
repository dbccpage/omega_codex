import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.PeriodFamilyDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

section
variable {R R' : Type} [NormedCommRing R] [NormedCommRing R']

def twist (W : ContinuousWeilRep K R n) (δ : Kˣ →ₜ* Rˣ) : ContinuousWeilRep K R n where
  toFun w := (δ (recip w) : R) • W w
  map_one' := by simp
  map_mul' v w := by simp [smul_smul, mul_comm]
  continuous_toFun := (Units.continuous_val.comp (δ.continuous.comp recip.continuous)).smul W.continuous
omit [FiniteDimensional ℚ_[p] K] in
@[simp] theorem twist_apply (W : ContinuousWeilRep K R n) (δ w) : twist W δ w = (δ (recip w) : R) • W w := rfl

def mapRep (f : R →+* R') (h : Continuous f) (W : ContinuousWeilRep K R n) : ContinuousWeilRep K R' n :=
  .comp ⟨f.mapMatrix.toMonoidHom, continuous_id.matrix_map h⟩ W
omit [FiniteDimensional ℚ_[p] K] in
@[simp] theorem mapRep_apply (f : R →+* R') (h) (W : ContinuousWeilRep K R n) (w) : mapRep f h W w = (W w).map f := rfl
end

def OfType (δ : Kˣ →ₜ* Cˣ) (m : Emb p K → ℤ) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → (δ u : C) = algebraMap _ C (mono m u)

def IsTri (W : ContinuousWeilRep K C n) (P : (Kˣ →ₜ* Cˣ) → Prop) : Prop :=
  ∃ b : n ↪ ℤ, (∀ w, (W w).BlockTriangular b) ∧ ∀ i, ∃ δ, P δ ∧ ∀ w, W w i i = δ (recip w)

def Solv (W : ContinuousWeilRep K C n) (P : (Kˣ →ₜ* Cˣ) → Prop) : Prop :=
  ∃ (W' : ContinuousWeilRep K C n) (X : Matrix n n C), IsUnit X ∧ IsTri W' P ∧ ∀ w, X * W w = W' w * X

abbrev IsAlg (W : ContinuousWeilRep K C n) : Prop := Solv W fun δ => ∃ m, OfType δ m

structure IsShortExactSequence (V : ContinuousWeilRep K C ν) (U : ContinuousWeilRep K C n) (U' : ContinuousWeilRep K C n') (X : Matrix n ν C) (Y : Matrix n' n C) : Prop where
  left : ∀ w, X * V w = U w * X
  right : ∀ w, Y * U w = U' w * Y
  inj : Function.Injective X.mulVec
  exact : Function.Exact X.mulVec Y.mulVec
  surj : Function.Surjective Y.mulVec

def app {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Algebra C R] (X : Matrix n' n C) (c : weil K → n → Per p R) :
    weil K → n' → Per p R := fun w i => ∑ j, algebraMap C R (X i j) • c w j

structure Def (K : PField p) (C S ν : Type) [NormedField C] [CommRing S] [Algebra C S] [Fintype ν] [DecidableEq ν] where
  U : MatRep K.fixingSubgroup ν S
  cts : ∀ i j, IsCts C (U · i j)
  r : S →ₐ[C] C

namespace Def
variable (D : Def K C S ν)
def V : MatRep K.fixingSubgroup ν C := D.U.map D.r.toRingHom
def res : ContinuousWeilRep K C ν := .comp ⟨D.V, continuous_matrix fun i j => D.cts i j D.r.toLinearMap⟩ weilToGalois
def on (μ : S →ₐ[C] Matrix ι ι C) : ContinuousWeilRep K C (ν × ι) :=
  .comp ⟨((Matrix.compRingEquiv ν ι C).toRingHom.comp μ.toRingHom.mapMatrix).toMonoidHom.comp D.U,
    continuous_matrix fun i j => D.cts i.1 j.1 (Matrix.entryLinearMap C C i.2 j.2 ∘ₗ μ.toLinearMap)⟩ weilToGalois
def red (b : Module.Basis ι C S) : Matrix ν (ν × ι) C := .of fun i j => if i = j.1 then D.r (b j.2) else 0
end Def

variable [HasQuad K]

def IsFar (χ : Kˣ →ₜ* Cˣ) : Prop := ∀ δ m, OfType δ m →
  Cut (ofChar (δ * χ)) 0 ∧ ∀ t, Module.finrank C (pos (ofChar (δ * χ)) 0 t) = (cmType K t).card

variable (K C) in
structure Germ (t : Bool) where
  R : Type
  [i₁ : NormedCommRing R] [i₂ : NormedAlgebra (PadicAlgCl p) R] [i₃ : NormedAlgebra C R] [i₄ : IsScalarTower (PadicAlgCl p) C R]
  [i₅ : NormOneClass R] [i₆ : IsUltrametricDist R] [i₇ : CompleteSpace R]
  χ : Kˣ →ₜ* Rˣ
  rigid : ∀ σ ∈ cmType K t, wt χ σ = 0
  jet : R →ₐ[C] PowerSeries C
  cont : ∀ k, Continuous fun r => (jet r).coeff k
  one : ∀ u, (jet (χ u)).constantCoeff = 1
  far : Set (R →A[C] C)
  bdd : ∀ f ∈ far, ∀ r, ‖f r‖ ≤ ‖r‖
  isFar : ∀ f ∈ far, IsFar (push f.toRingHom f.continuous χ)
  dense : ∀ r, (∀ f ∈ far, f r = 0) → r = 0

namespace Germ
attribute [instance] i₁ i₂ i₃ i₄ i₅ i₆ i₇
variable {t : Bool} (G : Germ K C t) (W : ContinuousWeilRep K C n)

def centre : G.R →A[C] C where
  toRingHom := PowerSeries.constantCoeff.comp G.jet.toRingHom
  commutes' a := by simp
  cont := (G.cont 0).congr fun _ => by simp
def dir (u : Kˣ) : C := (G.jet (G.χ u)).coeff 1
def rep : ContinuousWeilRep K G.R n := twist (mapRep (algebraMap C G.R) (continuous_algebraMap _ _) W) G.χ
def fib (f : G.R →A[C] C) : ContinuousWeilRep K C n := twist W (push f.toRingHom f.continuous G.χ)

theorem isLin (f : G.R →A[C] C) : IsLin p f.toRingHom := fun a => (f.toAlgHom.restrictScalars (PadicAlgCl p)).commutes a
def ev (f : G.R →A[C] C) (c : weil K → n → Per p G.R) : weil K → n → Per p C :=
  fun w i => Per.map ((G.isLin f).isHom f.continuous) (c w i)

def InPos (c : weil K → n → Per p G.R) : Prop := c ∈ Z1 (G.rep W) ∧ ∀ f ∈ G.far, cls _ (G.ev f c) ∈ pos (G.fib W f) 0 t

def Lead (o : ℕ) (c : weil K → n → Per p G.R) (v : weil K → n → Per p C) : Prop :=
  (c, v) ∈ AddSubmonoid.closure {x | ∃ r, PowerSeries.X ^ o ∣ G.jet r ∧ ∃ y ∈ Z1 (G.rep W), x = (r • y, (G.jet r).coeff o • G.ev G.centre y)}

def Good (o : ℕ) (D : Def K C S ν) (δ : Kˣ →ₜ* Cˣ) : Prop :=
  ∃ (k : ℕ) (b : Module.Basis (Fin k) C S) (c : cmType K t × ν → weil K → ν × Fin k → Per p G.R)
    (v : cmType K t × ν → weil K → ν × Fin k → Per p C),
    (∀ j, G.InPos (twist (D.on (Algebra.leftMulMatrix b)) δ) (c j) ∧ G.Lead (twist (D.on (Algebra.leftMulMatrix b)) δ) o (c j) (v j)) ∧
    LinearIndependent C fun j => cls (twist D.res δ) (app (D.red b) (v j))

def Onto (U : ContinuousWeilRep K C n) (U' : ContinuousWeilRep K C n') (Y : Matrix n' n C) : Prop :=
  ∀ c, G.InPos U' c → ∃ b z, G.centre b ≠ 0 ∧ G.InPos U z ∧ app Y z = b • c

def Mid (V : ContinuousWeilRep K C ν) (U : ContinuousWeilRep K C n) (X : Matrix n ν C) : Prop :=
  ∀ c, G.InPos U c → ∀ v ∈ Z1 V, cls U (G.ev G.centre c) = cls U (app X v) →
    ∃ o y v', G.InPos V y ∧ G.Lead V o y v' ∧ cls V v' = cls V v

end Germ
end ArtinAllFields.EF.LocalAtP
