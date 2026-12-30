import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
section
variable {p Q a b} {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ1 : G1 →* MulAut Q} {ρ : H0 →* MulAut Q}
  {T : BranchedGaloisCover (Qb p) Q} {r : G1 →* RingAut T.KK} {B : Finset T.KK}
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem loc_chi (ha : CurveSurfaceGroup.Act p ρ1 ρ) (hs : IsContinuousActionFixing p T ρ1 r B)
    (h : ∀ σ ∈ padicInertiaSubgroup p, ∀ τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (padicCyclotomicChar σ : ℤ_[p]ˣ)) : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b := by
  intro σ l l' hl hl'
  let s : G1 := ⟨σ.1.1, (ha.2.2.1 σ.1).1 σ.2⟩
  have := h σ.1.1 σ.1.2 _ _ (hs.1 s) l l' hl hl'
  rw [ha.2.2.2 σ s rfl] at this
  exact this
theorem liesOver_of_subset {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {T : BranchedGaloisCover k Q} {σ τ κ} {B B' : Finset T.KK} (h : T.LiesOverWithActionFixing σ τ κ B)
    (hB : B' ⊆ B) : T.LiesOverWithActionFixing σ τ κ B' := ⟨h.1, h.2.1, fun z hz => h.2.2 z (hB hz)⟩
theorem loc_sc {B' : Finset T.KK} (hs : IsContinuousActionFixing p T ρ1 r B) (hB : B' ⊆ B) : IsContinuousActionFixing p T ρ1 r B' :=
  ⟨fun σ => liesOver_of_subset (hs.1 σ) hB, hs.2⟩
end
theorem loc_sol (hG : GaloisSubtowerOfLevelFamily p k Q a b) (hR : LowGenusTowerIsFull p k Q a b) (h : IsOddProPSurfaceGroup p a b) {T : BranchedGaloisCover k Q} {Y} (hY : T.Fam g Y) :
    T.Sol g (⨆ V, Y V) := by
  obtain ⟨T1, θ, h1, h2, h3⟩ := hG h T Y hY
  exact ⟨T1, θ, hR h T1 h3, h1, h2⟩
theorem loc_of (hC : CyclotomicActionOnSurfaceTower p Q a b) (hS : SurfaceTowerSectionProperty p Q a b) (hF : formFamilyNatural p Q a b) (hG : GaloisSubtowerOfLevelFamily p (Qb p) Q a b) (hR : LowGenusTowerIsFull p (Qb p) Q a b) :
    PadicSurfaceTowerHasSolution p Q a b := by
  intro h T hT hM
  obtain ⟨B, hB⟩ := hC h T hT hM
  obtain ⟨G1, H0, ρ1, ρ, r, -, ha, hs, h1, h2, h3⟩ := hS h T B ⊤ hT isOpen_univ
  obtain ⟨Y, hY, -⟩ := hF h G1 H0 ρ1 ρ ha h1 h2 h3 (loc_chi ha hs hB) T r (loc_sc hs (Finset.empty_subset _))
  exact ⟨_, loc_sol p _ Q a b hG hR h hY⟩
end ProPGrothendieck
