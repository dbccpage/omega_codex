import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs

namespace AbsoluteGrothendieck.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def N3AtEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) : Prop := ∃ (g n : ℕ) (α β : Fin g → V) (y : Fin n → V),
    MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y ∧ 3 ≤ n
variable (p)

def AbelRelationAnyGenusAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → N3AtEveryPrime X M.V →
    (∀ XX, z.Reps XX →
      ∃ (n : ℕ) (la : Fin n → ℂ_[p]) (μ : Fin n → M.B), ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (la c * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)) ∧
    (z.Level → ∀ y, z.IsVisible₂ y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∀ y' : Fin (M.d + 1) → z.G.CC, y' ≠ 0 → Spec p y y' → ∑ j, z.G.θ j * y' j = 0 → z.IsVisible₂ y' ∧ Spec p y' y) ∧
      ∀ XX, z.Reps XX → ∀ u : L0.Rat p y, (u : z.G.CC) ∉ z.G.C' → ∃ f : Fin (M.d + 1) → L0.Rat p y,
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), y' ≠ 0 →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∑ j, z.G.θ j * y' j = 0 → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (f j) * D k (φ u))

def ChowFormAnyGenusAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → N3AtEveryPrime X M.V →
    z.Level → ∃ δ Ch, δ < M.R ∧ IsChowAtEveryPrime p z δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChowAtEveryPrime p z δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin (M.d + 1) → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, z.IsVisible₂ y ∧ ∀ y' : Fin (M.d + 1) → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin (M.d + 1) → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y'))
variable {p}

def IsClassOfPointAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  z.Cl x ∧ IsPtAtEveryPrime T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
    ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
      ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
        (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)

def yBAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (w : Fin M.R → PowerSeries z.G.CC) (i : Fin M.h) : z.G.CC :=
  ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i)
variable (p)

def TowerHasBranchPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → ∃ T : PreAtEveryPrime A, T.Tower ∧ T.Br

end

end AbsoluteGrothendieck.L1
