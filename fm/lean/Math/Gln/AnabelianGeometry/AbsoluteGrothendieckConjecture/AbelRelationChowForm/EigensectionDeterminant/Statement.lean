import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def solvesRegularSingularOde {K : Type} [Field K] (aa : PowerSeries K) (R : ℕ) (c : K) (y : PowerSeries K) : Prop :=
  PowerSeries.X * PowerSeries.derivative (R := K) y + aa * y =
    (PowerSeries.C (R : K) + PowerSeries.C c * PowerSeries.X) * y

def odeSolutionOrder : Prop := ∀ (K : Type) [Field K] [CharZero K] (aa y : PowerSeries K) (R : ℕ) (c : K),
    solvesRegularSingularOde aa R c y →
    (y ≠ 0 → ∃ k : ℕ, (k : K) + PowerSeries.constantCoeff aa = R ∧ PowerSeries.coeff k y ≠ 0 ∧
      ∀ n < k, PowerSeries.coeff n y = 0) ∧
    ∀ k : ℕ, (k : K) + PowerSeries.constantCoeff aa = R → PowerSeries.coeff k y = 0 → y = 0

variable {p}
def isCharacterTwist {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (r : ℝ) (ψ : AddChar (Fin h → ℤ_[p]) CC) (f f' : PowerSeries CC) : Prop :=
  ∃ T g, Rep β r f T g ∧ f' = ∑ a ∈ T, PowerSeries.C (ψ a) * (es (β a) * g a)
variable (p)

def characterTwistRingHom : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC),
    (∀ a, ‖io a‖ = ‖a‖) → (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ → ∃ r0 : ℝ, ∀ r, r0 ≤ r → 0 < r →
      (∀ f f1 f2, isCharacterTwist β r ψ f f1 → isCharacterTwist β r ψ f f2 → f1 = f2) ∧
      (∀ f f' g g', isCharacterTwist β r ψ f f' → isCharacterTwist β r ψ g g' →
        isCharacterTwist β r ψ (f + g) (f' + g') ∧ isCharacterTwist β r ψ (f * g) (f' * g'))

variable {p}
def classCocycleSumErase {X : Ctx p} {M : Mod X} (z : Pt M) (x : Fin M.R → z.G.CC) (i0 : Fin M.R) :
    z.G.De → M.B :=
  fun σ => ∑ i ∈ Finset.univ.erase i0, z.P (x i) σ
variable (p)

def etaClassSum : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (x : Fin M.R → z.G.CC)
    (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R), EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ XX, z.Reps XX → z.G.IsContinuousHomOnOpenSubgroup (classCocycleSumErase z x i0) ∧
      ∀ i k, z.G.hy (classCocycleSumErase z x i0) i k = ∑ x' ∈ XX, (z.m x' : z.G.CC) * z.eta x' i k

def leadingCoeffEquivariant : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) →
    ∀ (x : Fin M.R → z.G.CC) (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R),
    EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → (∀ a, ψ a ∈ z.G.C') →
    ∃ c : z.G.CC, c ≠ 0 ∧
      (∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) → σ.1 c = ψ (classCocycleSumErase z x i0 σ) * c) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧ c ∈ L ∧
        ∀ k, D k c = -(val z.β ψ (gg k) * c)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
