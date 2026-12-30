import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.PuiseuxLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem puiseux {R B : Type} [CommRing R] [CommRing B] [IsDomain B] (C : CompleteFieldOverPadicComplex p) (s : R →+* B) (hs : s.Finite)
    (α : R →+* C⟦X⟧) (hk : RingHom.ker s ≤ RingHom.ker α) :
    ∃ (e : ℕ) (φ : C⟦X⟧ →+* C⟦X⟧) (β : B →+* C⟦X⟧), 0 < e ∧
      (∀ f n, PowerSeries.coeff (e * n) (φ f) = PowerSeries.coeff n f) ∧ (∀ f m, ¬ e ∣ m → PowerSeries.coeff m (φ f) = 0) ∧
      β.comp s = φ.comp α := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  obtain ⟨e, he, β, hβ⟩ := PuiseuxLift.lift_arc s hs α hk
  refine ⟨e, NewtonPuiseuxRoot.ex e he, β, Nat.pos_of_ne_zero he, ?_, ?_, hβ⟩
  · intro f n
    rw [NewtonPuiseuxRoot.coeff_ex, if_pos (dvd_mul_right e n),
      Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero he)]
  · intro f m hm
    rw [NewtonPuiseuxRoot.coeff_ex, if_neg hm]

end ArtinAllFieldsProofs.ArcExistence
