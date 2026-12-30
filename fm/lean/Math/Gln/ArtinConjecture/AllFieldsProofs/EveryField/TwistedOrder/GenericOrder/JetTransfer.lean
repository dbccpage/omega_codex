import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.JetCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.CharacterExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


theorem spreadA_char_A (pt : IsPt p ι) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G}
    {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)} {a₂ : 𝒯₂.G →* Rˣ}
    (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) :
    ∃ A : Chars 𝒯₂.G C, ∀ g, (A g : C) = restrictToBase ι (a₂ g) :=
  exists_chars_coe_eq_comp (G := 𝒯₂.G) (restrictToBase ι) (by
    obtain ⟨M, ρ, h0, h1, hb⟩ := pt.point
    refine ⟨M, ρ, h0, h1, fun k a ha => hb k _ ?_⟩
    have hle : (maximalIdeal R).map (algebraMap R (𝕆 R)) ≤ maximalIdeal (𝕆 R) := Ideal.map_le_iff_le_comap.2 fun y hy => by
      show _ ∈ maximalIdeal (𝕆 R)
      rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      exact fun h => hy (isUnit_of_map_unit (algebraMap R (𝕆 R)) y h)
    have hm := Ideal.mem_map_of_mem (algebraMap R (𝕆 R)) ha
    rw [Ideal.map_pow] at hm
    exact Ideal.pow_right_mono hle k hm) a₂ P.small

theorem spreadA_good_eq {𝒯₂ : An.Torus u.K} {e : ℤ} {k : ℕ} {γ : Path 𝒯 t C m} {γ' : Path 𝒯 t C (m · - e)}
    (dir : γ'.toDir = γ.toDir) {T' : F.Lev} {a₂ : 𝒯₂.G →* Rˣ} {f f' : Chars 𝒯₂.G C → C}
    {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    (rel : ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ')
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    spreadGood (X := X) (S := S) k γ' q f' =
      {r | ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r) * ((γ'.χ * γ.χ⁻¹).comp (q r) * A))} := by
  ext r
  simp only [spreadGood, Set.mem_ofPred_eq]
  rw [spreadA_jet_transfer dir rel (q r) ((γ'.χ * γ.χ⁻¹).comp (q r) * A)]
  intro g
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul, hA]
  have hi : γ.χ⁻¹ (q r g) = (γ.χ (q r g))⁻¹ := rfl
  rw [hi]
  have h1 := Units.mul_inv (γ.χ (q r g))
  linear_combination ((γ'.χ (q r g) : C.C) * restrictToBase ι ↑(a₂ g)) * h1

end ArtinAllFieldsProofs.RetractionTameTwist
