import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.ConstantClassPlane Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel (wg)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure IsMarkedOneCuspModuleAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V) : Prop where
  top : M.V = ⊤
  mark : MarkSys p α β y
  cusp : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y
  rad : (y 0 : X.P.F) ∈ AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x
  sec : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.P.ρ (y 0 : X.P.F)
  one : X.P.n = 1
  bas : ∃ e : Fin M.FreeModuleRank₂ ≃ Fin g ⊕ Fin g, ∀ r : Fin M.FreeModuleRank₂, M.up.b r = Sum.elim α β (e r)
  full : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0

def cuPAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z.up) (y : X.P.F) : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC :=
  fun r : Fin M.FreeModuleRank₂ => s.iwasawaToPlane (M.D y r)
variable (p)

def Form_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z.up) (H : Subgroup s.Γ), s.IsPlaneBase H → s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V), IsMarkedOneCuspModuleAtEveryPrime M g α β y →
    ∃ Bz : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h),
      (∀ v v' : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC, dP s.β s.γ s.δ v = 0 → dP s.β s.γ s.δ v' = 0 →
        (bP (Bz.map s.iwasawaToPlane) v v' = - io2 (bP (Bz.map s.iwasawaToPlane) v' v) ∧ bP (Bz.map s.iwasawaToPlane) v (cuPAtEveryPrime s (y 0)) = 0) ∧
        PlaneEulerOperator (bP (Bz.map s.iwasawaToPlane) v v') + bP (Bz.map s.iwasawaToPlane) v v' =
          bP (Bz.map s.iwasawaToPlane) (ThP s.CorrectedPlaneSenMatrix v) v' + bP (Bz.map s.iwasawaToPlane) v (ThP s.CorrectedPlaneSenMatrix v')) ∧
      ∀ q : Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂), ∃ a : Fin M.FreeModuleRank₂ → Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h,
        ∀ v : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC, dP s.β s.γ s.δ v = 0 →
          bP (Bz.map s.iwasawaToPlane) v (fun r : Fin M.FreeModuleRank₂ => s.iwasawaToPlane ((∑ i : Fin M.FreeModuleRank₂, ∑ l : Fin M.FreeModuleRank₂,
            a i l • ClosedSurfaceClasses.kos p s.δ i l) r)) = wg (cuPAtEveryPrime s (y 0)) v q

def CuspVectorLinearTermPairingAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z.up) (H : Subgroup s.Γ), s.IsPlaneBase H → s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V), IsMarkedOneCuspModuleAtEveryPrime M g α β y →
    (∃ (S : Finset M.B) (nn : Fin M.FreeModuleRank₂ → M.B → ℤ_[p]),
      (∀ r : Fin M.FreeModuleRank₂, cuPAtEveryPrime s (y 0) r = ∑ a ∈ S, kC (s.G.io (GaussFieldAbelConverse.zc p (nn r a))) * ex (s.β a) (s.γ a)) ∧
      (∀ r : Fin M.FreeModuleRank₂, ∑ a ∈ S, nn r a = 0) ∧
      (LinearIndependent ℤ_[p] fun (i : Fin M.h) (r : Fin M.FreeModuleRank₂) => ∑ a ∈ S, nn r a * a i) ∧
      ∀ i j : Fin M.h, ∑ r : Fin M.FreeModuleRank₂, (s.δ r i * ∑ a ∈ S, nn r a * a j + s.δ r j * ∑ a ∈ S, nn r a * a i) = 0) ∧
    (s.γ = 0 ∨ ∑ r : Fin M.FreeModuleRank₂, s.β (s.δ r) * co (cuPAtEveryPrime s (y 0) r) 0 1 ≠ 0) ∧
    ((∀ i : Fin M.h, ∑ r : Fin M.FreeModuleRank₂, s.G.io (GaussFieldAbelConverse.zc p (s.δ r i)) * co (cuPAtEveryPrime s (y 0) r) 1 0 = 0) →
      ∀ r : Fin M.FreeModuleRank₂, co (cuPAtEveryPrime s (y 0) r) 0 1 = 0)

def Org_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z.up) (H : Subgroup s.Γ), s.IsPlaneBase H → s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V), IsMarkedOneCuspModuleAtEveryPrime M g α β y →
    ∀ (T0 : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) s.G.CC) (Δ : Matrix (Fin M.h) (Fin M.FreeModuleRank₂) s.G.CC),
    T0 = s.CorrectedPlaneSenMatrix.map (fun f : IteratedPowerSeries s.G.CC => co f 0 0) →
    Δ = (Matrix.of fun (i : Fin M.h) (r : Fin M.FreeModuleRank₂) => s.G.io (GaussFieldAbelConverse.zc p (s.δ r i))) →
    T0 * T0 = T0 ∧
    (∃ (L : Matrix (Fin M.FreeModuleRank₂) (Fin M.h) s.G.CC) (TB : Matrix (Fin M.h) (Fin M.h) s.G.CC),
      L * Δ * T0 = T0 ∧ Δ * T0 = TB * Δ) ∧
    ThP s.T (cuPAtEveryPrime s (y 0)) = cuPAtEveryPrime s (y 0) ∧
    (∀ v : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC, dP s.β s.γ s.δ (ThP s.T v) = PlaneEulerOperator (dP s.β s.γ s.δ v)) ∧
    ∀ σ : s.Γ, ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r : Fin M.FreeModuleRank₂ => s.a2 σ (cuPAtEveryPrime s (y 0) r)) =
      (kC (s.ck σ) : IteratedPowerSeries s.G.CC) • cuPAtEveryPrime s (y 0)

def Jets_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z.up), s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V), IsMarkedOneCuspModuleAtEveryPrime M g α β y →
    ∃ (W : Subgroup (padicInertiaSubgroup p)) (la : s.G.CC) (lg1 : s.Γ → s.G.CC), IsOpen (W : Set (padicInertiaSubgroup p)) ∧ la ∈ s.G.FF ∧
    s.onP (OpenSubgroupModule.lg p M.lam) = kC la * PowerSeries.C PowerSeries.X ∧
    ∀ H : Subgroup s.Γ, IsOpen (H : Set s.Γ) → s.IsPlaneBase H → (∀ σ ∈ H, s.O.res σ ∈ W) →
    (∀ σ ∈ H, σ • la = la) ∧ (∀ σ ∈ H, ∀ τ ∈ H, lg1 (σ * τ) = lg1 σ + σ • lg1 τ) ∧
    ∀ k : ℕ, ∃ H' : Subgroup H, H'.FiniteIndex ∧ (k ≤ 2 → H' = ⊤) ∧
    ∃ (N : ℕ) (v : Fin N → Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC) (w : Fin N → ℕ) (y0 : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC)
      (Y : H → Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC),
      (∀ σ ∈ H', ∀ (l : Fin N) (q : Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂)), Deg k (wg (cuPAtEveryPrime s (y 0)) ((ex 0 (lg1 σ) : IteratedPowerSeries s.G.CC) •
        ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r : Fin M.FreeModuleRank₂ => s.a2 σ (v l r)) -
        s.a2 σ (dP s.β s.γ s.δ (v l)) • Y σ - (kC (s.ck σ ^ w l) : IteratedPowerSeries s.G.CC) • v l) q)) ∧
      (∀ (l : Fin N) (q : Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂)), Deg k (wg (cuPAtEveryPrime s (y 0))
        (ThP s.CorrectedPlaneSenMatrix (v l) - dP s.β s.γ s.δ (v l) • y0 - (w l : IteratedPowerSeries s.G.CC) • v l) q)) ∧
      ∀ u : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC, ∃ c : Fin N → s.G.CC, ∀ q : Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂),
        Deg k (wg (cuPAtEveryPrime s (y 0)) (u - ∑ l : Fin N, (kC (c l) : IteratedPowerSeries s.G.CC) • v l) q)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
