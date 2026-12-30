import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}

theorem swap {A : Type} [CommRing A] [Algebra C A] (q : C⟦X⟧ →ₐ[C] A) :
    ∃ Φ : PowerSeries (PowerSeries C) →+* PowerSeries A, ∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n) := by
  refine ⟨{
    toFun := fun s => PowerSeries.mk fun n => q (PowerSeries.mk fun k => (s.coeff k).coeff n)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_ }, ?spec⟩
  · refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      refine (congrArg q ?_).trans (map_one q)
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_one]
      split_ifs <;> simp
    · refine (congrArg q ?_).trans (map_zero q)
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
      split_ifs <;> simp [PowerSeries.coeff_one, hn]
  · intro a b
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    simp only [← map_mul, ← map_sum]
    refine congrArg q (PowerSeries.ext fun k => ?_)
    simp only [map_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact Finset.sum_comm
  · refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, map_zero]
    refine (congrArg q ?_).trans (map_zero q)
    refine PowerSeries.ext fun k => ?_
    simp
  · intro a b
    refine PowerSeries.ext fun n => ?_
    simp only [map_add, PowerSeries.coeff_mk]
    rw [← map_add]
    refine congrArg q (PowerSeries.ext fun k => ?_)
    simp
  · intro s n
    change PowerSeries.coeff n (PowerSeries.mk fun n => q (PowerSeries.mk fun k => (s.coeff k).coeff n)) = _
    rw [PowerSeries.coeff_mk]

end ArtinAllFieldsProofs.PowerSeriesAlongArc
