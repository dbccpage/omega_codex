import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Kron (IsDist)
export ArtinSoluble.L.Op (Witt)

section
variable {X Z B R ι : Type} [TopologicalSpace X] [CommRing B] [CommRing R]

structure IsCont (I : Ideal B) (f : X → B) : Prop where
  compact : HasCompactSupport f
  smooth : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ f)

def adic (I : Ideal B) (m : Set X → B) (f : X → B) : B := Classical.epsilon fun y => ∀ e, Ideal.Quotient.mk (I ^ e) y = integ m (Ideal.Quotient.mk (I ^ e) ∘ f)

structure IsUnitDist [CommGroup Z] [TopologicalSpace Z] (κ : Set Z → B) : Prop where
  dist : IsDist .univ κ
  inv : ∃ κ' : Set Z → B, IsDist .univ κ' ∧ ∀ U, IsClopen U → (integ κ fun z => κ' ((z * ·) ⁻¹' U)) = U.indicator 1 1

def HasAdicSumModPowers {I : Ideal R} {T : R} (x : ι → Bdry I T) (y : Bdry I T) : Prop :=
  ∀ e j : ℕ, ∀ᶠ s in atTop, ∃ r, y - ∑ i ∈ s, x i - algebraMap R _ (T ^ j * r) ∈ Bdry.ideal I T ^ e
end

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}

def triv (N : ℕ) [NeZero N] : Weight N where
  wt i := -(i : ℕ)
  anti a b h := by have : (a : ℕ) < b := h; dsimp only; omega
  low := 1 - N
  isLeast := by
    have := NeZero.pos N
    exact ⟨⟨⟨N - 1, by omega⟩, by dsimp only; omega⟩, by rintro _ ⟨j, rfl⟩; have := j.2; dsimp only; omega⟩
  d := Unit
  poly := 1
  poly_one R _ := by simp
  poly_mul R _ g h := by simp
  indep := by simp [Fintype.linearIndependent_iff]
  hw _ := 0
  highestWeightEq := by simp
  homog _ _ := by simp [MvPolynomial.isHomogeneous_one]
  vec := 1
  vec_ne := one_ne_zero
  poly_vec R _ g _ := by simp

def cyc (x : K) : ℤ_[p] := invFun (fun z : ℤ_[p] => (z : ℚ_[p])) (Algebra.norm ℚ_[p] x / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation)

variable (K a b) in
def radInt : Set (Matrix (Fin a) (Fin b) K) := {m | ∀ r c, ‖m r c‖ ≤ 1}

def RadInv {B : Type} (f : GL (Fin (a + b)) K → B) : Prop := ∀ m ∈ radInt K a b, ∀ g, f (rad m * g) = f g

def cterm {B : Type} [AddCommGroup B] [Module (Z2 p) B] (f : GL (Fin (a + b)) K → B) (l : GL (Fin a) K × GL (Fin b) K) : B :=
  toUnramifiedQuadraticIntegers (cyc l.2.val.det ^ a) • cosetSum (radInt K a b) fun m => f (rad m * levi l)

variable (N) in
structure DominantFunction where
  Ψ : GL (Fin N) K → ℂ_[p]
  cc : IsCc Ψ
  (P R : MvPolynomial (F.Idx N) ℂ_[p])

variable {F} in
def evalAt (P : MvPolynomial (F.Idx N) ℂ_[p]) (x : Fin F.a → SquareMatrix₁₃ N ℂ_[p]) : ℂ_[p] := P.eval fun i => x i.1 i.2.1 i.2.2

variable {F} in
def DominantFunction.vec (T : DominantFunction F N) : Pole p (F.Idx N) → ℂ_[p] :=
  F.cls s (ext0 T.Ψ) (fun x => evalAt T.R fun i => F.coord s (F.emb (!s, i)) x) T.P

variable {F} in
structure DominantFunction.Inv (T : DominantFunction F (a + b)) : Prop where
  Ψ : RadInv T.Ψ
  P : ∀ (m : Fin F.a → Matrix (Fin a) (Fin b) ℂ_[p]) (u : Fin F.a → SquareMatrix₁₃ (a + b) ℂ_[p]), evalAt T.P (fun i => (tri 1 (m i))ᵀ * u i) = evalAt T.P u
  R : ∀ (m : Fin F.a → Matrix (Fin a) (Fin b) ℂ_[p]) (x : Fin F.a → SquareMatrix₁₃ (a + b) ℂ_[p]), evalAt T.R (fun i => tri 1 (m i) * x i) = evalAt T.R x

def IsTerm (t : Pole p (F.Idx (a + b)) → ℂ_[p]) (t' : Pole p (F.Idx a) × Pole p (F.Idx b) → ℂ_[p]) : Prop :=
  ∃ (T : DominantFunction F (a + b)) (ι : Type) (_ : Fintype ι) (T₁ : ι → DominantFunction F a) (T₂ : ι → DominantFunction F b), T.Inv ∧ t = T.vec s ∧
    (∀ β, t' β = ∑ n, (T₁ n).vec s β.1 * (T₂ n).vec s β.2) ∧ ∀ l (u x : Fin F.a → SquareMatrix₁₃ a ℂ_[p] × SquareMatrix₁₃ b ℂ_[p]),
      (cosetSum (radInt K a b) fun m => T.Ψ (rad m * levi l)) / (p : ℂ_[p]) ^ (a * (Algebra.norm ℚ_[p] l.2.val.det).valuation) *
        (evalAt T.P (fun i => tri (u i) 0) * ∏ i, (u i).1.det ^ b) * (evalAt T.R (fun i => tri (x i) 0) * ∏ i, (x i).2.det ^ a) =
      ∑ n, (T₁ n).Ψ l.1 * (T₂ n).Ψ l.2 * (evalAt (T₁ n).P (Prod.fst ∘ u) * evalAt (T₂ n).P (Prod.snd ∘ u)) *
        (evalAt (T₁ n).R (Prod.fst ∘ x) * evalAt (T₂ n).R (Prod.snd ∘ x))

def IsRow (β : Pole p (F.Idx a) × Pole p (F.Idx b)) (D : Pole p (F.Idx (a + b)) → Witt p) : Prop := ∀ t t', IsTerm F s t t' → ∑' α, D α * t α = t' β

variable [hp : Fact (7 ≤ p)] [NeZero N] [NeZero a] [NeZero b]

variable (N) in
def vecs : Vectors F (triv N) := (nonempty_vectors hp.1 F _).some

variable (p) in
class Agree (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ] [Algebra (Witt p) Λ] : Prop where
  out : ∀ (x : Z2 p) (y : Witt p), ((x : PadicAlgCl p) : ℂ_[p]) = y → algebraMap _ Λ x = algebraMap _ Λ y

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

structure IsMeas (μ : Pole p (F.Idx N) → Set (GL (Fin N) K) → E.𝔸 Λ) : Prop where
  dist : ∀ α, IsDist .univ (μ α)
  junk : ∀ α U, ¬ Kron.IsTest .univ U → μ α U = 0
  null : ∀ U, ∃ c, Bdry.Null c (μ · U)
  eq : ∀ (f : lat K Λ (triv N)) α, integ (μ α) (algebraMap Λ (E.𝔸 Λ) ∘ f.1) = (vecs F N).a S Λ s f α
  act : ∀ (g h : GL (Fin N) K) U, ∃ c, ∀ β, Sums c (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • μ α U)
    (E.univ Λ (S.π (g * h).det)⁻¹ * μ β ((g * · * h) ⁻¹' U))

def meas : Pole p (F.Idx N) → Set (GL (Fin N) K) → E.𝔸 Λ := Classical.epsilon (IsMeas F s S Λ)

def mu (f : GL (Fin N) K → E.𝔸 Λ) (α : Pole p (F.Idx N)) : E.𝔸 Λ := adic (E.𝕀 Λ) (meas F s S Λ α) f

variable [Algebra (Witt p) Λ] (a b)

structure IsKappa (κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ) : Prop extends IsUnitDist κ where
  junk : ∀ U, ¬ IsClopen U → κ U = 0
  eq : ∀ (β : Pole p (F.Idx a) × Pole p (F.Idx b)) D, IsRow F s β D → ∀ f, IsCont (E.𝕀 Λ) f → RadInv f →
    HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (D α) • mu F s S Λ f α)
      (adic (E.𝕀 Λ) κ fun z => mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ => cterm f (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1)

def kappa : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ := Classical.epsilon (IsKappa F s a b S Λ)

end ArtinAllFields.EF.Op
