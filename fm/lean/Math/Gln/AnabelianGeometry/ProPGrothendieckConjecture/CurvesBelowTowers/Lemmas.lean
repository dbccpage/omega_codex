import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
theorem actsOnSecondHomologyBy_iff_of_conj_compatible {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (p : ℕ) [Fact p.Prime] [Group Q]
    [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (h : Ge L →* Q) (hs : Function.Surjective h) (hN : (Ge L).Normal)
    (s : Ω ≃ₐ[L] Ω) (κ : MulAut Q) (hκ : ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = κ (h x)) (u : ℤ_[p]) :
    ActsOnSecondHomologyBy₂ L p a b h s u ↔ ActsOnSecondHomologyBy p (tp a) (tp b) κ u := by
  constructor
  · intro H l l' hl hl'
    let f : ∀ l : Q → ℤ_[p], IsHom p ⊤ l → Q →* Multiplicative ℤ_[p] := fun l hl =>
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) fun x y => by
        rw [hl.2 x trivial y trivial, ofAdd_add]
    have hc : ∀ l hl, Continuous (f l hl) := fun l hl => by
      have : Continuous l := by simpa using hl.1
      exact continuous_ofAdd.comp this
    exact H κ hκ (f l hl) (f l' hl') (hc _ hl) (hc _ hl')
  · intro H c hc l m hl hm
    obtain rfl : c = κ := funext fun q => by
      obtain ⟨x, rfl⟩ := hs q
      rw [← hc x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, hκ x _ rfl]
    have f : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → IsHom p ⊤ fun x => (l x).toAdd := fun l hl =>
      ⟨(continuous_toAdd.comp hl).continuousOn, fun x _ y _ => by simp⟩
    exact H _ _ (f l hl) (f m hm)
theorem surfaceQuotientTowerComparison_of_galoisActsOnTower (hR : CurvesBelowTowersStatements.QuotientHasTower) (hL : RestrictionToConstantsOpenSurjective) (hO : GaloisActsOnTower) : SurfaceQuotientTowerComparison := by
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h _ hC _ hQ _ _
  obtain ⟨-, -, hN, hl, -⟩ := hL K Ω L C hC
  refine ⟨(hR p K Ω L C hC Q h hQ).1, hl, fun T e hT s => ?_⟩
  obtain ⟨σ, τ, κ, h1, h2, -, h4⟩ := hO K Ω L C hC Q h T e hQ.2.1 hQ.2.2.2 hT s
  exact ⟨σ, τ, κ, h1, h2, actsOnSecondHomologyBy_iff_of_conj_compatible L p a b h hQ.2.1 hN s κ h4⟩
end ProPGrothendieck
