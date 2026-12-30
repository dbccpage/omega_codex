import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def N3 (X : Ctx p) (V : Subgroup X.F) : Prop := ∃ (g n : ℕ) (α β : Fin g → V) (y : Fin n → V),
    MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y ∧ 3 ≤ n
variable (p)

def AbelRelationAnyGenus : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → N3 X M.V →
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

def ChowFormAnyGenus : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → N3 X M.V →
    z.Level → ∃ δ Ch, δ < M.R ∧ IsChow p z δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChow p z δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin (M.d + 1) → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, z.IsVisible₂ y ∧ ∀ y' : Fin (M.d + 1) → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin (M.d + 1) → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y'))

def CuspClassesSimpleDistinct : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N0 →
    ∃ (y : X.F) (M : Mod X) (z : Pt M) (q : ℕ) (f : Fin (q + 1) → X.F)
      (α : Fin (q + 1) → Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ z.Alg A ∧ (∀ u ∈ U, ∀ v ∈ M.V, u * v * u⁻¹ ∈ M.V) ∧
      (∀ u ∈ U, M.ab (u * y * u⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHomomorphisms A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      f 0 = 1 ∧ (∀ i, f i ∈ U) ∧ (∀ u ∈ U, ∃! i, u * (f i)⁻¹ ∈ M.V) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ i, z.m (∑ j, z.G.θ j * z.G.io (α i j)) = 1 ∧
        ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V,
          v * X.ρ σ (f i * y * (f i)⁻¹) * v⁻¹ ∈ Cyc (f i * y * (f i)⁻¹) → ∀ j, form (z.c j) (M.ab v) =
            α i j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α i j) ∧
      (∀ i i', Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) (∑ j, z.G.θ j * z.G.io (α i' j)) → i = i') ∧
      ∀ x, z.Cl x → z.eta x = 0 → ∃ i, Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) x

variable {p}
def IsClassOfPoint {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : Mod X} (z : Pt M) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  z.Cl x ∧ IsPt T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
    ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
      ∃ e : T.E, (e : ArithSemidirectProduct₂ A).left ∈ M.V ∧ (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
        (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂ A).left)
def yB {X : Ctx p} {M : Mod X} (z : Pt M) (w : Fin M.R → PowerSeries z.G.CC) (i : Fin M.h) : z.G.CC :=
  ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i)
variable (p)

def PointClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F),
    Gens T.toPre0 M.V B U → z.Grp U → IsClassOfPoint T.toPre0 z B U io x q →
    ∀ k, ∃ w ∈ z.K x, ∀ i, yB z w i = - z.eta x i k

def TowerHasBranchPoint : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → ∃ T : Pre A, T.Tower ∧ T.Br

end
end AbsoluteGrothendieck.L1
