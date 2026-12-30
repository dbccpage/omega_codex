import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ForMathlib.Compatibility.MemLp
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

theorem boundaryScalars_isDiscreteValuationRing_charZero (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] :
    IsDiscreteValuationRing (𝕆 R) ∧ CharZero (𝕆 R) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have inj : Function.Injective (algebraMap R (𝕆 R)) := fun a b h => by
    have := congrArg (MC.𝕆.coeff (R := R) 0) h
    simp only [← MC.𝕆.of_C, MC.𝕆.coeff_of] at this
    simpa using this
  have hm : maximalIdeal (𝕆 R) = Ideal.span {algebraMap R (𝕆 R) ϖ} := by
    rw [MC.𝕆.maximalIdeal_eq, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  have hne : algebraMap R (𝕆 R) ϖ ≠ 0 := (map_ne_zero_iff _ inj).2 hϖ.ne_zero
  have nf : ¬ IsField (𝕆 R) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact hne
  have hp : (maximalIdeal (𝕆 R)).IsPrincipal := ⟨⟨_, hm⟩⟩
  exact ⟨((IsDiscreteValuationRing.TFAE (𝕆 R) nf).out 1 5).2 hp, charZero_of_injective_algebraMap inj⟩

end ArtinAllFieldsProofs.ArcExistence
