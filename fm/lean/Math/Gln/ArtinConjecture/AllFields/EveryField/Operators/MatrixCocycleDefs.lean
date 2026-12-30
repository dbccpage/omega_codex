import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Defs
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble (PComplete IsFiniteZpModule Qb)
open ArtinSoluble.L (PField Edge)
open ArtinSoluble.L.Loc (Curve Model Z2 subPole)
open ArtinSoluble.L.Op (Quad Periods Idx)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}

variable (F N) in
abbrev Dual : Type := Pole p (Idx F N) → Witt p

def toW (x : ℂ_[p]) : Witt p := invFun Subtype.val x

def poleAt (v : P) (α : Pole p (Idx F N)) : Pole p ((F v).Idx N) := subPole (fun i => (⟨v, i⟩ : Idx F N)) α

def Const (s : Bool) (D : Dual F (a + b)) (D' : Pole p (Idx F a) × Pole p (Idx F b) → Witt p) : Prop :=
  ∀ (t : ∀ v, Pole p ((F v).Idx (a + b)) → ℂ_[p]) (t' : ∀ v, Pole p ((F v).Idx a) × Pole p ((F v).Idx b) → ℂ_[p]), (∀ v, IsTerm (F v) s (t v) (t' v)) →
    ∑' α, D α * ∏ v, t v (poleAt v α) = ∑' β, D' β * ∏ v, t' v (poleAt v β.1, poleAt v β.2)

variable (Q K F) in
structure Stage where
  𝔭 : Periods Q
  s : Bool
  μ : (k → ℤ) → Pole p Unit → ℂ_[p]
  eis : Q.IsEis s (𝔭.Ω s) μ
  X : ArtinSoluble.L.Op.Frame Q K 𝒦
  j : ℕ
  prime : j.Prime
  coprime : ¬ p ∣ j
  e : AddChar ℚ (Witt p)
  ker_e : ∀ x, e x = 1 ↔ ¬ j ∣ x.den
  basis : ∀ N, Module.Basis (Idx F N) k (SquareMatrix₁₃ N K)
  κ : ∀ N, List (ArtinSoluble.L.Op.FramedVertex k (Idx F N)) → ((Idx F N → k) → ℤ) → Pole p (Idx F N) → ℂ_[p]
  isKernel : ∀ N ≠ 0, Q.IsKernel ⟨j, j, dvd_rfl, coprime⟩ μ (κ N)
  ρ : ∀ N, GeneralLinearOver K N × GeneralLinearOver K N →* GL (Idx F N) k
  ρ_eq : ∀ N γ l, (ρ N γ).val *ᵥ (basis N).equivFun l = (basis N).equivFun (γ.2.val * l * γ.1⁻¹.val)

namespace Stage
variable (𝔰 : Stage Q K F)

abbrev cut : ArtinSoluble.L.Op.Cut p := ⟨𝔰.j, 𝔰.j, dvd_rfl, 𝔰.coprime⟩

variable (N) in
def chart : Matrix (Idx F N) (Idx F N) (ArtinSoluble.L.Loc.Q2 p) := .of fun i j => (F i.1).vec ((𝔰.basis N j).map fun x => 𝔰.X.π i.1 (algebraMap K _ x)) i.2

def curveCocycle (t : List (MatrixSiteVertex k K N)) (φ : SquareMatrix₁₃ N K → Witt p) : Dual F N := fun α => ArtinSoluble.L.Op.extend 𝔰.cut (ArtinSoluble.L.Op.subs Prod.snd t) (fun ψ => toW <|
  ArtinSoluble.C.Rec.M.pair (𝔰.κ N (t.map fun v => ⟨𝔰.ρ N v.1, v.2.map (𝔰.basis N).equivFun.toLinearMap⟩) (ψ ∘ (𝔰.basis N).equivFun.symm))
    (𝔈.pull (𝔰.chart N) (.single α))) φ

def act (γ : GeneralLinearOver K N × GeneralLinearOver K N) (D : Dual F N) : Dual F N := fun α =>
  toW (ArtinSoluble.C.Rec.M.pair (Subtype.val ∘ D) (𝔈.pull (𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹)) (.single α)))

def flag (φ : SquareMatrix₁₃ N K → Witt p) : List (MatrixSiteVertex k K N) → Dual F N := susp (·.2 = ⊤) (𝔰.curveCocycle · φ)

def opened (φ : SquareMatrix₁₃ (a + b) K → Witt p) (t : List (MatrixSiteVertex k K (a + b))) : Dual F (a + b) :=
  𝔰.flag φ (t.map fun v => (v.1, if v.2 = above k ∅ then ⊥ else if v.2 = above k .univ then ⊤ else v.2))

def pt (l ξ : SquareMatrix₁₃ N K) : Mat K N N :=
  idem (wild p K) • 1 + idem (wild 𝔰.j K) • ξ⁻¹.map (algebraMap K (Af K)) + idem (wild (p * 𝔰.j) K)ᶜ • l.map (algebraMap K (Af K))

def fourier (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) : Witt p := Classical.epsilon fun w => ∀ᶠ m : ℕ in atTop, (w : ℂ_[p]) =
  ∑ c : Dir K N N → Fin (𝔰.j ^ (2 * m)),
    let ξ : SquareMatrix₁₃ N K := ∑ d, ((c d : ℕ) / (𝔰.j : ℚ) ^ m) • single d.1 d.2.1 (integralBasis K d.2.2)
    if 𝔰.pt l ξ ∈ Y then
      (𝔰.j : ℂ_[p]) ^ (N * padicValRat 𝔰.j (Algebra.norm ℚ ξ.det) - m * Fintype.card (Dir K N N)) * 𝔰.e (Algebra.trace ℚ K (ξ * l).trace) else 0

structure IsMatrixCocycle₂ (J : List (MatrixSiteVertex k K N) → Set (Mat K N N) → Dual F N) : Prop where
  deg : ∀ t, t.length ≠ dimX K N + 1 → J t = 0
  dist : ∀ t, Kron.IsDist (dom p 𝔰.j K N) (J t)
  supp : ∀ t Y, Kron.IsTest (dom p 𝔰.j K N) Y → (∀ y ∈ Y ∩ supp p 𝔰.j ∅ t, idem (wild p K) • (y - 1) ≠ 0) → J t Y = 0
  sym : ∀ γ t Y, Kron.IsTest (dom p 𝔰.j K N) Y → J (t.map (MatrixSiteVertex.act γ)) (move (wild p K)ᶜ γ '' Y) = 𝔰.act γ (J t Y)
  closed : ∀ t Y, Kron.IsTest (dom p 𝔰.j K N) Y → cob (J · Y) t = 0
  eq : ∀ t Y, Kron.IsTest (dom p 𝔰.j K N) Y → t.Pairwise (·.2 ≤ ·.2) → (∀ v ∈ t, v.2 = ⊥ ∨ v.2 = ⊤ ∨ GoodOn p 𝔰.j v.2 Y) →
    J t Y = 𝔰.flag (𝔰.fourier Y) t

variable (N) in
def J : List (MatrixSiteVertex k K N) → Set (Mat K N N) → Dual F N := Classical.epsilon 𝔰.IsMatrixCocycle₂

def box (Y : Set (Mat K N N)) (U : ∀ v, Set (GL (Fin N) (𝒦 v))) : Set (Mat K N N) :=
  {y | idem (wild p K)ᶜ • (y - 1) + 1 ∈ Y ∧ ∀ v, ∃ g ∈ U v, y.map (𝔰.X.π v) = g.val}

def cen (z : P → (Z2 p)ˣ) : (Af K)ˣ := ∏ v, 𝔰.X.inc v ((z v).map (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers (F v)).toMonoidHom)

end Stage

variable (p) in
def ratTerm {M : Type} [AddCommGroup M] (n : ℕ) (φ : SquareMatrix₁₃ (a + b) K → M) (l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : M :=
  cosetSum {w : Matrix (Fin a) (Fin b) K | ∀ r c, ∃ (i : ℕ) (x : 𝓞 K), p ^ i * w r c = n * x} fun w => φ (tri l w)

variable (Λ A : Type) {ι M : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing A] [Algebra Λ A] [AddCommGroup M] [Module Λ M]

def FSum (x : ι → M) (y : M) : Prop := ∃ B : Submodule Λ M, B.FG ∧ ∀ n : ℕ, ∀ᶠ s in atTop, y - ∑ i ∈ s, x i ∈ maximalIdeal Λ ^ n • B

structure Bd [Algebra (Witt p) Λ] (L : PField p) where
  (G Λ₀ : Type)
  [group : CommGroup G] [top : TopologicalSpace G] [fin : IsFiniteZpModule p G] [ring : CommRing Λ₀] [loc : IsLocalRing Λ₀] [noeth : IsNoetherianRing Λ₀]
  [compl : IsAdicComplete (maximalIdeal Λ₀) Λ₀] [pc : PComplete p Λ₀] [alg2 : Algebra (Z2 p) Λ₀] [algW : Algebra (Witt p) Λ₀] [agree : Agree p Λ₀]
  E : Edge p G
  S : ArtinSoluble.L.Vec.Site L E
  φ : E.𝔸 Λ₀ →+* A
  φ₀ : ArtinSoluble.Iwasawa Λ₀ G →+* Λ
  φ_eq : ∀ x, φ (algebraMap _ _ x) = algebraMap Λ A (φ₀ x)
  φ₀_witt : ∀ w : Witt p, φ₀ (algebraMap Λ₀ _ (algebraMap _ Λ₀ w)) = algebraMap _ Λ w
  small : φ₀ (E.T Λ₀) ∈ maximalIdeal Λ
  nil : ∃ e : ℕ, E.𝕀 Λ₀ ^ e ≤ RingHom.ker φ

attribute [instance] Bd.group Bd.top Bd.fin Bd.ring Bd.loc Bd.noeth Bd.compl Bd.pc Bd.alg2 Bd.algW Bd.agree
variable {Λ A} [Algebra (Witt p) Λ] [Fact (7 ≤ p)] [NeZero N] [NeZero a] [NeZero b] {L : PField p} [FiniteDimensional ℚ_[p] L]

def Bd.char (𝔟 : Bd Λ A L) : Lˣ →* Aˣ := (Units.map 𝔟.φ.toMonoidHom).comp ((𝔟.E.univ 𝔟.Λ₀).comp 𝔟.S.π.toMonoidHom)

def Bd.mu [Module A M] (𝔟 : Bd Λ A L) (F : Model 𝔈 L) (s : Bool) (χ : Lˣ → Aˣ) (f : GL (Fin N) L → M) (α : Pole p (F.Idx N)) : M :=
  integ (𝔟.φ ∘ meas F s 𝔟.S 𝔟.Λ₀ α) fun g => (𝔟.char g.det / χ g.det).val • f g

variable (F a b) in
def kappaAll (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (s : Bool) : Set (P → (Z2 p)ˣ × (Z2 p)ˣ) → A := Classical.epsilon fun κ => Kron.IsDist .univ κ ∧
  ∀ U : P → Set _, (∀ v, IsClopen (U v)) → κ (Set.univ.pi U) = ∏ v, (𝔟 v).φ (kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ (U v))

variable (Λ A) in
structure Stage.Twist (𝔰 : Stage Q K F) where
  𝔟 : ∀ v, Bd Λ A (𝒦 v)
  ψ : (Af K)ˣ →* Aˣ
  unit : ∀ v (u : (𝒦 v)ˣ), ‖(u : 𝒦 v)‖ = 1 → ψ (𝔰.X.inc v u) = (𝔟 v).char u

namespace Stage.Twist
variable {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A)

abbrev s (_ : 𝔰.Twist Λ A) : Bool := 𝔰.s

def χ : Kˣ →* A := (Units.coeHom A).comp (τ.ψ⁻¹.comp ((part (wild p K)).comp princ))

structure IsPre (c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A) : Prop extends (site p 𝔰.j k N τ.χ ∅).IsCocycle (dimX K N) c where
  box : ∀ t Y (U : ∀ v, Set (GL (Fin N) (𝒦 v))), Kron.IsTest (dom p 𝔰.j K N) Y → (∀ v, Kron.IsTest .univ (U v)) →
    FSum Λ (fun α => algebraMap _ Λ (𝔰.J N t Y α) • ∏ v, (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((U v).indicator fun _ => (1 : A)) (poleAt v α)) (c t (𝔰.box Y U))

structure IsLift (c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A) : Prop extends (site p 𝔰.j k N τ.χ (wild p K)).IsCocycle (dimX K N) c where
  pre : ∃ c₀, τ.IsPre c₀ ∧ (site p 𝔰.j k N τ.χ ∅).IsExact (c - c₀)

variable (a b) in
def κ (u : Witt p) (U : Set ((Af K)ˣ × (Af K)ˣ)) : A :=
  algebraMap _ Λ u • kappaAll F a b τ.𝔟 τ.s ((fun z => (𝔰.cen (Prod.fst ∘ z), 𝔰.cen (Prod.snd ∘ z))) ⁻¹' U)

end ArtinAllFields.EF.Op.Stage.Twist
