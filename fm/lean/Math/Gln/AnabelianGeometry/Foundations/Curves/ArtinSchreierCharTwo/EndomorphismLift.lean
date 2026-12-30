import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.LiftEndomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

theorem artinSchreierCoordY_isAlgebraic [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (hp : 2 ≤ p) :
    IsAlgebraic (IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))))
      (artinSchreierCoordY K p f) := by
  let c : IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))) :=
    ⟨_, of_mem_adjoin_artinSchreierCoordZ f⟩
  refine ⟨X ^ p - X - C c, (monic_X_pow_sub_X_sub_C p hp c).ne_zero, ?_⟩
  rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
  change artinSchreierCoordY K p f ^ p - artinSchreierCoordY K p f - AdjoinRoot.of _ f = 0
  rw [artinSchreierCoordY_pow_sub, sub_self]

theorem isAlgebraic_adjoin_artinSchreierCoordZ [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (hp : 2 ≤ p) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))))
      (AdjoinRoot (artinSchreierPolyRatFunc K p f)) := by
  set L' := IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f)))
  have hle : IntermediateField.adjoin K ({artinSchreierCoordZ K p f, artinSchreierCoordY K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))) ≤
      (algebraicClosure L' (AdjoinRoot (artinSchreierPolyRatFunc K p f))).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨artinSchreierCoordZ K p f, IntermediateField.subset_adjoin K _ rfl⟩ : L'))
    · exact mem_algebraicClosure_iff.mpr (artinSchreierCoordY_isAlgebraic hp)
  rw [artinSchreier_adjoin_coords_eq_top] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hle IntermediateField.mem_top)⟩

theorem isFunField_artinSchreier [IsAlgClosed K] [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (hp : 2 ≤ p) :
    IsFunField K (AdjoinRoot (artinSchreierPolyRatFunc K p f)) := by
  classical
  refine ⟨⟨{artinSchreierCoordZ K p f, artinSchreierCoordY K p f}, ?_⟩, ⟨artinSchreierCoordZ K p f, transcendental_artinSchreierCoordZ, isAlgebraic_adjoin_artinSchreierCoordZ hp⟩, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]; exact artinSchreier_adjoin_coords_eq_top
  · intro a ha
    exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one K a
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral)))

theorem exists_isGenus_artinSchreier [IsAlgClosed K] [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (hp : 2 ≤ p) :
    ∃ g : ℕ, IsGenus K (AdjoinRoot (artinSchreierPolyRatFunc K p f)) g :=
  (PadicSections.V.CBaseT_base K _ (isFunField_artinSchreier hp)).1

theorem artinSchreier_ringHom_ext {M : Type} [CommRing M] (u v : AdjoinRoot (artinSchreierPolyRatFunc K p f) →+* M)
    (h1 : ∀ r, u (AdjoinRoot.of _ r) = v (AdjoinRoot.of _ r))
    (h2 : u (artinSchreierCoordY K p f) = v (artinSchreierCoordY K p f)) : u = v := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro c; exact h1 c
  · exact h2

theorem eval_artinSchreierPolyRatFunc_comp (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierPolyRatFunc K p f)) :
    (artinSchreierPolyRatFunc K p f).eval₂ ((AdjoinRoot.of _).comp α) w = w ^ p - w - AdjoinRoot.of _ (α f) := by
  have key : ∀ (i : RatFunc K →+* AdjoinRoot (artinSchreierPolyRatFunc K p f)) (w : AdjoinRoot (artinSchreierPolyRatFunc K p f)) (a : RatFunc K),
      (X ^ p - X - C a).eval₂ i w = w ^ p - w - i a := by
    intro i w a; rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  exact key _ w _

def artinSchreierLiftHom (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierPolyRatFunc K p f))
    (h : w ^ p - w = AdjoinRoot.of _ (α f)) :
    AdjoinRoot (artinSchreierPolyRatFunc K p f) →+* AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp α) w (by rw [eval_artinSchreierPolyRatFunc_comp, h, sub_self])

theorem artinSchreierLiftHom_of (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierPolyRatFunc K p f)) (h) (r : RatFunc K) :
    artinSchreierLiftHom α w h (AdjoinRoot.of _ r) = AdjoinRoot.of _ (α r) := by
  unfold artinSchreierLiftHom; rw [AdjoinRoot.lift_of]; rfl

theorem artinSchreierLiftHom_y (α : RatFunc K →+* RatFunc K) (w : AdjoinRoot (artinSchreierPolyRatFunc K p f)) (h) :
    artinSchreierLiftHom α w h (artinSchreierCoordY K p f) = w := by
  unfold artinSchreierLiftHom artinSchreierCoordY; rw [AdjoinRoot.lift_root]

theorem artinSchreierLiftHom_comp (α β γ : RatFunc K →+* RatFunc K) (w v u : AdjoinRoot (artinSchreierPolyRatFunc K p f)) (hw hv hu)
    (hαβ : γ = α.comp β) (hu' : u = artinSchreierLiftHom α w hw v) :
    artinSchreierLiftHom γ u hu = (artinSchreierLiftHom α w hw).comp (artinSchreierLiftHom β v hv) :=
  artinSchreier_ringHom_ext _ _ (fun r => by
      rw [RingHom.comp_apply, artinSchreierLiftHom_of, artinSchreierLiftHom_of, artinSchreierLiftHom_of, hαβ, RingHom.comp_apply])
    (by rw [RingHom.comp_apply, artinSchreierLiftHom_y, artinSchreierLiftHom_y, hu'])

theorem artinSchreierLiftHom_id (w : AdjoinRoot (artinSchreierPolyRatFunc K p f)) (h) (hw : w = artinSchreierCoordY K p f) :
    artinSchreierLiftHom (RingHom.id _) w h = RingHom.id _ :=
  artinSchreier_ringHom_ext _ _ (fun r => by rw [artinSchreierLiftHom_of]; rfl) (by rw [artinSchreierLiftHom_y, hw]; rfl)

end G
end PadicSections
