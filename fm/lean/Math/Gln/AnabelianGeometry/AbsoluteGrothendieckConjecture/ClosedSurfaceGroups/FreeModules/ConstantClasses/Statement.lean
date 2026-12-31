import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PlaneData

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LeafBaseExists : Prop := MarkedGroupDataExist p → EmbeddingStatement p → BaseStatement p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M), Nonempty (Src z)

def TateBoundNoTwistedInvariants : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ), IsOpen (H : Set s.Γ) →
    s.TateBoundCyclotomicPowers H ∧ ∀ y : s.G.CC, (∀ σ ∈ H, s.ck σ * σ • y = y) → y = 0

def LeafBaseProperties : Prop := FunAuxiliaryStatement p → IndependenceStatement p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ),
    IsOpen (H : Set s.Γ) → s.S.De ≤ H → s.BaseProperties H

def Onp_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ), s.BaseProperties H → s.OnP

def Ona_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ) (b : s.BaseProperties H), s.OnP →
    ∀ n : ℕ, (∀ f : padicComplexPowerSeries p M.h, (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] M.h r) →
      (s.pb H b).A n s.G.FF (s.onP f)) ∧
    ∀ f : padicIntMvPowerSeries p M.h, (s.pb H b).A n s.G.FF (s.iwasawaToPlane f) ∧ (s.pb H b).gn n (s.iwasawaToPlane f) ≤ 1

def Grp_Cut : Prop := FunAuxiliaryStatement p → IndependenceStatement p → EtaEmbeddingNaturality p → BaseChangeStatement p → ClassesOfPoint p →
    ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (x : z.G.CC), z.RepresentsMarkedClass x → z.eta x = 0 →
    ∀ W : Subgroup (padicInertiaSubgroup p), IsOpen (W : Set (padicInertiaSubgroup p)) →
    ∃ (H : Subgroup s.Γ) (κ : s.Γ → M.B), IsOpen (H : Set s.Γ) ∧ s.S.De ≤ H ∧ (∀ σ ∈ H, s.O.res σ ∈ W) ∧
      s.φ x ∈ s.G.FF ∧ (∀ σ ∈ H, s.β (κ σ) = s.ck σ * σ • s.φ x - s.φ x) ∧ ∀ σ ∈ s.S.De, κ σ = 0

def Dth_Cut : Prop := ThetaEigenvalueOnJets p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) t u,
    isLogHodgeTateDecomposition p M.d M.e s.c s.up t u → ∀ r : Fin M.R,
      ∑ i, M.T i r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ i)) - 1) =
        senDerivation₂ p M.d M.e s.c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ r)))

def Norm_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ) (b : s.BaseProperties H),
    (s.pb H b).Norm

open Classical in
def PlaneSplittingProjectorBound : Prop := LeafExists p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z) (H : Subgroup s.Γ) (b : s.BaseProperties H),
    s.OnP → (∃ C : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC), (1 - s.T) * s.T = (PowerSeries.X : IteratedPowerSeries s.G.CC) • C) ∧
    ∀ x : s.G.CC, ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset s.G.CC), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (xs : Fin N → s.G.CC),
      (∀ j, xs j ∈ XX ∧ (∀ r, (s.pb H b).A n ⊤ (w j r)) ∧ IsThetaEigenvector s.T (xs j) (w j)) ∧
      (∀ k : Fin M.R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧ ∀ r, s.T r k = ∑ j, f j * w j r) ∧
      ∀ k : Fin M.R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧
        (∀ r, (if r = k then (PowerSeries.X : IteratedPowerSeries s.G.CC) else 0) = ∑ j, f j * w j r) ∧
        ∀ r, (s.pb H b).sp n (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j * w j r) ≤ CE * (p : ℝ) ^ n

def Jets_Cut : Prop := ThetaEigenvalueOnJets p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z), s.OnP →
    ∃ W : Subgroup (padicInertiaSubgroup p), IsOpen (W : Set (padicInertiaSubgroup p)) ∧ ∀ H : Subgroup s.Γ, IsOpen (H : Set s.Γ) → s.BaseProperties H →
    (∀ σ ∈ H, s.O.res σ ∈ W) → ∀ k : ℕ, ∃ H' : Subgroup H, H'.FiniteIndex ∧ (k = 1 → H' = ⊤) ∧
    ∃ (N : ℕ) (v : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (w : Fin N → ℕ),
      (∀ σ ∈ H', ∀ l r, Deg k (((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r' => s.a2 σ (v l r')) r -
        kC (s.ck σ ^ w l) * v l r)) ∧
      (∀ l r, Deg k (ThP s.T (v l) r - (w l : IteratedPowerSeries s.G.CC) * v l r)) ∧
      ∀ u : Fin M.R → IteratedPowerSeries s.G.CC, ∃ c : Fin N → s.G.CC, ∀ r, Deg k (u r - ∑ l, kC (c l) * v l r)

def Lft_Cut : Prop := ThetaEigenvalueOnJets p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (_ : Src z),
    (∀ y : M.V, M.ab (y : X.F) = 0 → ∀ φ ∈ AbsoluteGrothendieck.SenOperatorTraceBound.HomsOfWeight₂ p X.ρ M.V 1, φ y = 0) →
    ∃ L : Matrix (Fin M.R) (Fin M.h) ℂ_[p],
      L * (Matrix.of fun (i : Fin M.h) (r : Fin M.R) => GaussFieldAbelConverse.zc p (M.ab (M.b r) i)) *
        M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p])) =
        M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ActionCommutesWithBoundary : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (s : Src z), ∀ u ∈ s.act.G, ∀ r : Fin M.R,
    ∑ i, s.U u i r * (th p (s.δ i) - 1) = openActionSubst p s.act u (th p (s.δ r) - 1)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

end Gen

section Src
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

def thetaZero₂ : s.G.CC := s.G.θ (Fin.castAdd M.e 0)
def upsilonCoord (l : Fin s.S.e) : s.G.CC := s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))
def substitutionScalars (n : ℕ) : Fin s.S.g → s.G.CC :=
  Fin.cons ((p : s.G.CC) ^ n * thetaZero₂ s) fun l => (p : s.G.CC) ^ n * s.S.vr' l * upsilonCoord s l
def rho (n : ℕ) : s.S.Ainf →+* IteratedPowerSeries s.G.CC := leafRingToPlane s.S (substitutionScalars s n)
def planeRestrictionSeries (n : ℕ) : s.S.PS →+* IteratedPowerSeries s.G.CC := leafSeriesToPlane s.S (substitutionScalars s n)
def scaledLatticeVector₂ (n : ℕ) (b : M.B) : padicRationalSpace p s.S.h := ((p ^ n : ℕ) : ℚ_[p])⁻¹ • fun i => toV p b (Fin.cast s.O.hh i)
end Src

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho
end
