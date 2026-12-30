import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.BoundedOrder
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section C2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r}
  {Ph : Type} [Field Ph] (π : RationalSeriesSubring₂ S →+* Ph)

theorem rationalOnDiscSubring_le : RationalOnDiscSubring S ≤ RationalSeriesSubring₂ S := inf_le_right
theorem rationalOffDiscSubring_le : RationalOffDiscSubring S ≤ RationalSeriesSubring₂ S := inf_le_right

def OnDiscSubringRangeMap : RationalOnDiscSubring S →+* (π.comp (Subring.inclusion rationalOnDiscSubring_le)).range := (π.comp (Subring.inclusion rationalOnDiscSubring_le)).rangeRestrict
def OffDiscSubringMap : RationalOffDiscSubring S →+* Ph := π.comp (Subring.inclusion rationalOffDiscSubring_le)

theorem onDiscSubringRangeMap_surjective : Function.Surjective (OnDiscSubringRangeMap π) := RingHom.rangeRestrict_surjective _

variable {T L : Type} [Field L] (ev : T → RationalOnDiscSubring S →+* L)

theorem ker_onDiscSubringRangeMap_le_ker_eval (hf : ∀ t (x x' : RationalOnDiscSubring S), π ⟨x.1, x.2.2⟩ = π ⟨x'.1, x'.2.2⟩ → ev t x = ev t x') (t : T) :
    RingHom.ker (OnDiscSubringRangeMap π) ≤ RingHom.ker (ev t) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have h0 : π ⟨x.1, x.2.2⟩ = π ⟨(0 : RationalOnDiscSubring S).1, (0 : RationalOnDiscSubring S).2.2⟩ := by
    have h1 : π ⟨x.1, x.2.2⟩ = 0 := congrArg Subtype.val hx
    have h2 : π ⟨(0 : RationalOnDiscSubring S).1, (0 : RationalOnDiscSubring S).2.2⟩ = 0 := by
      rw [show (⟨(0 : RationalOnDiscSubring S).1, (0 : RationalOnDiscSubring S).2.2⟩ : RationalSeriesSubring₂ S) = 0 from Subtype.ext rfl, map_zero]
    rw [h1, h2]
  rw [hf t x 0 h0, map_zero]

def DiscRangeEvaluation (hf : ∀ t (x x' : RationalOnDiscSubring S), π ⟨x.1, x.2.2⟩ = π ⟨x'.1, x'.2.2⟩ → ev t x = ev t x') (t : T) :
    (π.comp (Subring.inclusion rationalOnDiscSubring_le)).range →+* L :=
  (OnDiscSubringRangeMap π).liftOfSurjective (onDiscSubringRangeMap_surjective π) ⟨ev t, ker_onDiscSubringRangeMap_le_ker_eval π ev hf t⟩

theorem discRangeEvaluation_rangeMap (hf : ∀ t (x x' : RationalOnDiscSubring S), π ⟨x.1, x.2.2⟩ = π ⟨x'.1, x'.2.2⟩ → ev t x = ev t x') (t : T) (x : RationalOnDiscSubring S) :
    DiscRangeEvaluation π ev hf t (OnDiscSubringRangeMap π x) = ev t x :=
  RingHom.liftOfSurjective_comp_apply _ (onDiscSubringRangeMap_surjective π) ⟨ev t, ker_onDiscSubringRangeMap_le_ker_eval π ev hf t⟩ x
end C2
end PadicSections.G.LocalCurveModels.Q
