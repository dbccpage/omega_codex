import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.KummerFormulaStatement

namespace AbsoluteGrothendieck.WildCyclicCovers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial BoundedContinuousFunction
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

structure ElementaryCurveFacts : Prop where
  cl : CurvePicardCorrespondences.ClassStatement
  pull : CurvePicardCorrespondences.PullbackProperties
  act : CurvePicardCorrespondences.ActionOnCurveDatum
  push : CurvePicardCorrespondences.DivisorNormProperties
  corA : CurvePicardCorrespondences.AutAndFrobeniusAreCorrespondences
  vl : CurvePicardCorrespondences.RationalTateModuleProperties
  mod : CurvePicardCorrespondences.CurveModelFixingElements
  corT : CurvePicardCorrespondences.ConjugateCorrespondence
  reg : CurvePicardCorrespondences.RegularityStatement
  pic : ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k), GoodReductionLogForms.PicardGroupStatement X
  semilinearPreservesOrders : ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k), GoodReductionLogForms.SemilinearPreservesPlaceOrders X
  kaehlerForms₂ : ∀ (q : ℕ) [Fact q.Prime] (Y : Cv (Fb q)), GoodReductionLogForms.KaehlerFormsPositiveChar q Y
  car : ∀ (q : ℕ) [Fact q.Prime] (Y : Cv (Fb q)), GoodReductionLogForms.CartanOrCartierStatement q Y
  cartierStableLogFormBasis : ∀ (q : ℕ) [Fact q.Prime] (Y : Cv (Fb q)), GoodReductionLogForms.CartierStableLogFormBasisExists q Y

section Tate
variable (q : ℕ) [Fact q.Prime]
abbrev ClosedUnitDisc : Type := {a : ℂ_[q] // ‖a‖ ≤ 1}
def sB : ClosedUnitDisc q →ᵇ ℂ_[q] :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a : ClosedUnitDisc q => a.1) continuous_subtype_val 1 fun a : ClosedUnitDisc q => a.2
def TateAlgebra₂ : Subalgebra ℂ_[q] (ClosedUnitDisc q →ᵇ ℂ_[q]) := (Algebra.adjoin ℂ_[q] {sB q}).topologicalClosure
def sT : TateAlgebra₂ q := ⟨sB q, Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin rfl)⟩
variable {q}
def evT (φ : TateAlgebra₂ q) (a : ClosedUnitDisc q) : ℂ_[q] := (φ : ClosedUnitDisc q →ᵇ ℂ_[q]) a
structure IsResidueMapComplexPadic (rs : ℂ_[q] → Fb q) : Prop where
  add : ∀ a b : ℂ_[q], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → rs (a + b) = rs a + rs b
  mul : ∀ a b : ℂ_[q], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → rs (a * b) = rs a * rs b
  one : rs 1 = 1
  zero : ∀ a : ℂ_[q], ‖a‖ ≤ 1 → (rs a = 0 ↔ ‖a‖ < 1)
  onto : ∀ d : Fb q, ∃ a : ℂ_[q], ‖a‖ ≤ 1 ∧ rs a = d
def IsRed (rs : ℂ_[q] → Fb q) (φ : TateAlgebra₂ q) (p : (Fb q)[X]) : Prop :=
  ‖φ‖ ≤ 1 ∧ ∀ a : ClosedUnitDisc q, rs (evT φ a) = p.eval (rs a.1)
def jc {K : Type} [Field K] (j : K →+* Qb q) : K →+* ℂ_[q] := (algebraMap (Qb q) ℂ_[q]).comp j
end Tate

structure ASC (q : ℕ) [Fact q.Prime] where
  C : Cv (Fb q)
  s : C.F
  e : C.F
  inf : Place (Fb q) C.F
  eq : e ^ q - e = s ^ 2
  tr : Transcendental (Fb q) s
  gen : IntermediateField.adjoin (Fb q) {s, e} = ⊤
  pole : s ∉ inf.1
def ASC.IsPlaceAtPoint₂ {q : ℕ} [Fact q.Prime] (A : ASC q) (W : Place (Fb q) A.C.F) (a b : Fb q) : Prop := Val W A.s a ∧ Val W A.e b
def IsFr {q : ℕ} [Fact q.Prime] (C : Cv (Fb q)) (n : ℕ) (π : RingAut C.F) : Prop :=
  Semi (X := C) (Y := C) (fun c : Fb q => c ^ q ^ n) π ∧ ∀ y : C.F, ∃ m : ℕ, 1 ≤ m ∧ (π ^ m) y = y

section Aff
variable {K κ : Type} [Field K] [Field κ] {Y : Cv K} {C : Cv κ}
open Classical in
def rdD (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F) (inf : Place κ C.F) (D : Dv K Y.F) : Dv κ C.F :=
  Finsupp.mapDomain red (D.filter fun P : Place K Y.F => P ∈ A) -
    Finsupp.single inf (deg (D.filter fun P : Place K Y.F => P ∈ A))
def Aff (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F) (inf : Place κ C.F) : Prop :=
  (∀ W : Place κ C.F, W ≠ inf ↔ ∃ P ∈ A, red P = W) ∧
    ∀ (h : Y.F) (D : Dv K Y.F), IsDiv Y h D → ∃ hb : C.F, IsDiv C hb (rdD A red inf D)
def IsClassReduction (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F) (inf : Place κ C.F) (ρ : J Y →+ J C) : Prop :=
  ∀ (x : J Y) (D : Dv K Y.F), Rep x D → Rep (ρ x) (rdD A red inf D)
def Mov (σ : RingAut Y.F) (π : RingAut C.F) (A A' : Set (Place K Y.F)) (red red' : Place K Y.F → Place κ C.F) : Prop :=
  ∀ P P' : Place K Y.F, Tr σ P P' → (P ∈ A ↔ P' ∈ A') ∧ (P ∈ A → Tr π (red P) (red' P'))
end Aff

section Disc
variable {K : Type} [Field K] {q : ℕ} [Fact q.Prime]
structure OpenDiscChart (X : Cv K) (j : K →+* Qb q) where
  u : X.F
  pl : K → Place K X.F
  unif : ∀ a : K, ‖j a‖ < 1 → IsUnif (pl a) (u - algebraMap K X.F a)
  tay : ∀ h : X.F, (∀ a : K, ‖j a‖ < 1 → h ∈ (pl a).1) → ∃ M : ℝ, ∀ (a₀ : K) (n : ℕ), ‖j a₀‖ < 1 → ∃ p : K[X],
    ∀ a c : K, ‖j a‖ < 1 → Val (pl a) h c → ‖j (c - p.eval a)‖ ≤ M * ‖j (a - a₀)‖ ^ n
  stab : ∃ T : Finset X.F, ∀ (τ : K ≃+* K) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → Dec j τ →
    (∀ t ∈ T, σ t = t) → ∀ a : K, ‖j a‖ < 1 → Tr σ (pl a) (pl (τ a))
structure WildClosedDisc {X : Cv K} {j : K →+* Qb q} (N : ℕ) (ζ : K) (f : X.F) where
  D : OpenDiscChart X j
  t : X.F
  z : ℂ_[q]
  ρ : ℂ_[q]
  β : ℂ_[q]
  hz : ‖z‖ < 1
  hρ : ρ ≠ 0 ∧ ‖ρ‖ < 1
  hβ : β ≠ 0
  ht : t ≠ 0
  unit : ∀ a : K, ‖j a‖ < 1 → ord (D.pl a) (f * t ^ N) = 0
  sq : ∃ ε : ℝ, ε < 1 ∧ ∀ a c : K, ‖jc j a - z‖ ≤ ‖ρ‖ → Val (D.pl a) (f * t ^ N) c →
    ‖jc j c / β ^ N - 1 - ((N / q : ℕ) : ℂ_[q]) * jc j (ζ - 1) ^ q * ((jc j a - z) / ρ) ^ 2‖ ≤
      ε * ‖((N / q : ℕ) : ℂ_[q]) * jc j (ζ - 1) ^ q‖
variable {X : Cv K} {j : K →+* Qb q} {N : ℕ} {ζ : K} {f : X.F}
def WildClosedDisc.LiesOnSheetOverPoint (w : WildClosedDisc (j := j) N ζ f) {Y : Cv K} (i : X.F →ₐ[K] Y.F) (y : Y.F) (ξ : K) (P : Place K Y.F) (a c : K) : Prop :=
  ‖jc j a - w.z‖ ≤ ‖w.ρ‖ ∧ P.1.comap i.toRingHom = (w.D.pl a).1 ∧ Val P (i w.t * y) c ∧
    ‖jc j c - jc j ξ * w.β‖ ≤ ‖jc j (ζ - 1) * w.β‖
def WildClosedDisc.CoverSheet (w : WildClosedDisc (j := j) N ζ f) {Y : Cv K} (i : X.F →ₐ[K] Y.F) (y : Y.F) (ξ : K) : Set (Place K Y.F) :=
  {P | ∃ a c : K, w.LiesOnSheetOverPoint i y ξ P a c}
def WildClosedDisc.IsSheetReduction (w : WildClosedDisc (j := j) N ζ f) {Y : Cv K} (i : X.F →ₐ[K] Y.F) (y : Y.F) (ξ : K) (rs : ℂ_[q] → Fb q) (A : ASC q)
    (red : Place K Y.F → Place (Fb q) A.C.F) : Prop := ∀ (P : Place K Y.F) (a c : K), w.LiesOnSheetOverPoint i y ξ P a c →
  A.IsPlaceAtPoint₂ (red P) (rs ((jc j a - w.z) / w.ρ)) (rs ((jc j c / (jc j ξ * w.β) - 1) / jc j (ζ - 1)))
structure El (X : Cv K) (j : K →+* Qb q) (N : ℕ) (f : X.F) where
  τ : ℂ_[q] ≃+* ℂ_[q]
  τK : K ≃+* K
  σ : RingAut X.F
  h : X.F
  ext : ∀ c : K, τ (jc j c) = jc j (τK c)
  iso : ∀ c : ℂ_[q], ‖τ c‖ = ‖c‖
  ine : ∀ c : ℂ_[q], ‖c‖ ≤ 1 → ‖τ c - c‖ < 1
  mu : ∀ ξ : K, ξ ^ N = 1 → τK ξ = ξ
  semi : Semi (X := X) (Y := X) τK σ
  kummerClassFixed : σ f = f * h ^ N
structure El.PreservesDiscWithCharacter (g : El X j N f) (w : WildClosedDisc (j := j) N ζ f) (δ : K) : Prop where
  co : g.σ w.D.u = w.D.u
  tr : ∀ a : K, ‖j a‖ < 1 → Tr g.σ (w.D.pl a) (w.D.pl (g.τK a))
  cen : ‖g.τ w.z - w.z‖ < ‖w.ρ‖
  rad : ‖g.τ w.ρ - w.ρ‖ < ‖w.ρ‖
  pow : δ ^ N = 1
  chr : ∀ a c : K, ‖jc j a - w.z‖ ≤ ‖w.ρ‖ → Val (w.D.pl a) (g.h * g.σ w.t / w.t) c →
    ‖jc j c * w.β - jc j δ * g.τ w.β‖ < ‖jc j (ζ - 1) * w.β‖
def Dsj {ι : Type} (w : ι → WildClosedDisc (j := j) N ζ f) : Prop := ∀ (i i' : ι) (a a' : K), i ≠ i' →
  ‖jc j a - (w i).z‖ ≤ ‖(w i).ρ‖ → ‖jc j a' - (w i').z‖ ≤ ‖(w i').ρ‖ → (w i).D.pl a ≠ (w i').D.pl a'
end Disc

section Cov
variable {K : Type} [Field K]
structure Cy (X : Cv K) (N : ℕ) (x : J X) (f : X.F) (ω : K) where
  Y : Cv K
  i : X.F →ₐ[K] Y.F
  y : Y.F
  σ : RingAut Y.F
  addOrderOf_x : addOrderOf x = N
  dv : ∃ E : Dv K X.F, Rep x E ∧ IsDiv X f (N • E)
  pw : y ^ N = i f
  gen : IntermediateField.adjoin K (Set.range i ∪ {y}) = ⊤
  co : i (algebraMap (RatFunc K) X.F RatFunc.X) = algebraMap (RatFunc K) Y.F RatFunc.X
  deck : Deck i y ω σ
  prim : IsPrimitiveRoot ω N
def Cy.Lift {X : Cv K} {N : ℕ} {x : J X} {f : X.F} {ω : K} (c : Cy X N x f ω) (σ₀ : RingAut X.F) (h : X.F)
    (s : RingAut c.Y.F) : Prop := (∀ a : X.F, s (c.i a) = c.i (σ₀ a)) ∧ s c.y = c.i h * c.y
variable (l : ℕ) [Fact l.Prime]
def rationalTateModuleAction {Y : Cv K} (σ : RingAut Y.F) : Module.End ℚ_[l] (RationalTateModule l (J Y)) := RationalTateModuleMap l (aJ σ)
def Prim {Y : Cv K} (N : ℕ) (σ : RingAut Y.F) : Submodule ℚ_[l] (RationalTateModule l (J Y)) :=
  LinearMap.ker (aeval (rationalTateModuleAction l σ) (cyclotomic N ℚ_[l]))
structure Spl {Y : Cv K} (N : ℕ) (σ : RingAut Y.F) {ι P : Type} (s : P → RingAut Y.F) (a : ι → P → ℕ)
    (W : ι → Submodule ℚ_[l] (RationalTateModule l (J Y))) : Prop where
  ind : iSupIndep W
  sup : ⨆ i : ι, W i = Prim l N σ
  summandsStable : ∀ i : ι, ∀ w ∈ W i, rationalTateModuleAction l σ w ∈ W i
  act : ∀ (i : ι) (g : P), ∀ w ∈ W i, rationalTateModuleAction l (s g) w = (rationalTateModuleAction l σ ^ a i g) w
  rk : ∀ i : ι, Module.finrank ℚ_[l] (W i) < 2 * Nat.totient N
end Cov

section Zer
variable {K : Type} [Field K] {q : ℕ} [Fact q.Prime] [Algebra K ℂ_[q]] {G : Type} [Group G]
def Cmp (S : CurveWithActionReduction K q G) (R : GoodReductionLogForms.GoodReductionData₂ S.XC S.Y) : Prop := (∀ f : S.XC.F, f ∈ R.O ↔ f ∈ S.RC.O) ∧
  ∀ (f : S.XC.F) (h : f ∈ R.O) (h' : f ∈ S.RC.O), R.r ⟨f, h⟩ = S.RC.r ⟨f, h'⟩
structure SimpleZerosData (S : CurveWithActionReduction K q G) (R : GoodReductionLogForms.GoodReductionData₂ S.XC S.Y) (n m : ℕ) (ζ : K) (δ : ℝ) (x : J S.X) where
  φ : RationalTateModule q (J S.XC)
  ω : S.XC.F
  u : Fin n → S.X.F
  Z : Fin n → Place ℂ_[q] S.XC.F
  z : Fin n → ℂ_[q]
  c : Fin n → ℂ_[q]
  ρ : Fin n → ℂ_[q]
  al : R.IsDlogOfTateClass q φ ω
  le : R.FLe 1 ω
  cls : pull (X := S.X) (Z := S.XC) S.ι x = φ.at ((q : ℚ_[q]) ^ m)⁻¹
  inj : Function.Injective Z
  co : ∀ i : Fin n, R.IsDiscCoordinate (R.red (Z i)) (S.ι (u i))
  val : ∀ i : Fin n, Val (Z i) (S.ι (u i)) (z i)
  zero : ∀ i : Fin n, Val (Z i) (ω / dx ℂ_[q] S.XC.F (S.ι (u i))) 0
  der : ∀ i : Fin n, Val (Z i)
    (dx ℂ_[q] S.XC.F (ω / dx ℂ_[q] S.XC.F (S.ι (u i))) / dx ℂ_[q] S.XC.F (S.ι (u i))) (c i)
  big : ∀ i : Fin n, δ ≤ ‖c i‖
  rad : ∀ i : Fin n, ρ i ^ 2 * c i = 2 * ((q : ℂ_[q]) ^ (m - 1) * (algebraMap K ℂ_[q] ζ - 1) ^ q)
structure SimpleZerosData.Fix {S : CurveWithActionReduction K q G} {R : GoodReductionLogForms.GoodReductionData₂ S.XC S.Y} {n m : ℕ} {ζ : K} {δ : ℝ} {x : J S.X} (d : SimpleZerosData S R n m ζ δ x)
    (L : J S.X) (τK : K ≃+* K) (τ : ℂ_[q] ≃+* ℂ_[q]) (σ : RingAut S.X.F) (σC : RingAut S.XC.F) : Prop where
  semi : Semi (X := S.X) (Y := S.X) τK σ
  iso : R.Iso τ σC
  ext : ∀ f : S.X.F, σC (S.ι f) = S.ι (σ f)
  fx : aJ σ x = x
  fL : aJ σ L = L
  fu : ∀ i : Fin n, σ (d.u i) = d.u i
  fZ : ∀ i : Fin n, Tr σC (d.Z i) (d.Z i)
  fρ : ∀ i : Fin n, τ (d.ρ i) = d.ρ i
end Zer

end
end AbsoluteGrothendieck.WildCyclicCovers
