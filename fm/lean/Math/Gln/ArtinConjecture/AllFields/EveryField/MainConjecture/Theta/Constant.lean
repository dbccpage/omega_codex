import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
noncomputable section
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble.L.Op (Witt)
open Ch ArtinAllFields.Cx Sh Sh.ExactFreeChains
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical

section
variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra (Witt p) A]

def Im : Type := Witt p ⧸ RingHom.ker (algebraMap (Witt p) A)
instance : CommRing (Im p A) := inferInstanceAs (CommRing (Witt p ⧸ RingHom.ker (algebraMap (Witt p) A)))
instance : Algebra (Witt p) (Im p A) := inferInstanceAs (Algebra (Witt p) (Witt p ⧸ RingHom.ker (algebraMap (Witt p) A)))
instance : Algebra ℤ_[p] (Im p A) := ((algebraMap (Witt p) _).comp (padicIntHom p _)).toAlgebra
def Im.ι : Im p A →+* A := RingHom.kerLift _

theorem Im.ι_comp : (ι p A).comp (algebraMap (Witt p) _) = algebraMap _ _ := rfl
variable {p A}
theorem Im.nil (h : IsNilpotent (p : A)) : IsNilpotent (p : Im p A) := 
  have inj : Function.Injective (ι p A) := RingHom.kerLift_injective _
  h.imp fun _ e => inj (by rw [map_pow, map_natCast, e, map_zero])
theorem Im.comp_ι {φ : A →+* A} (h : ∀ w : Witt p, φ (algebraMap _ _ w) = algebraMap _ _ w) : φ.comp (ι p A) = ι p A := RingHom.ext (Quot.ind h)
end

theorem over_push {p N : ℕ} [Fact p.Prime] {K R A B : Type} [Field K] [NumberField K] [CommRing R] [CommRing A] [CommRing B] {X : Side p K} {L}
    (Z : Oper N R X L) {ι : R →+* A} {φ : A →+* B} {ψ} (e : φ.comp ι = ψ) : (Z.push ι L).Over φ (Z.push ψ L) := (Oper.over_iff_chainMap_over _ _).2 fun C C' w k x => by
  have : RingHomCompTriple ι φ ψ := ⟨e⟩
  obtain ⟨D, u, h⟩ := exists_res ι (subset_refl L) C
  obtain ⟨x, rfl⟩ := h.bijective.2 x
  replace h := h.isChange
  have c : IsChange (w.comp u : _ →ₛₗ[ψ] _) (sy D) (sy C') := ⟨rfl, fun _ _ => rfl, fun s f m => k.sub s _ (h.sub s f m), fun s f m => k.null s _ (h.null s f m)⟩
  have q (x : (sy D).Ch) : change w (sy C) (sy C') (change u (sy D) (sy C) x) = change (w.comp u : _ →ₛₗ[ψ] _) (sy D) (sy C') x := by
    induction x using Sys.Ch.ind <;> first
      | (have m : _ ∈ (sy D).sub _ := ‹_›; rw [h.of m, c.of m, k.of (h.sub _ _ m)]; rfl)
      | simp only [map_add, map_zero, *]
  rw [q, Oper.ov_ch_push_ch ψ subset_rfl Z D C' _ c, Oper.ov_ch_push_ch ι subset_rfl Z D C u h, q]

end ArtinAllFields.EF.MC.Th
