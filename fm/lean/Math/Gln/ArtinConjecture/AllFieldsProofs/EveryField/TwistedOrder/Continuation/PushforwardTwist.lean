import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Selmer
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

theorem push_tw {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    (π : G →ₜ* H) (χ : G →* Rˣ) (χ₂ : H →* Rˣ) (e : ∀ g, χ g = χ₂ (π g)) (one : ∀ g, (χ₂ g).1 - 1 ∈ maximalIdeal R) (Φ : MC.𝔸 R G) :
    Iwasawa.push _ π (tw χ Φ) = tw χ₂ (Iwasawa.push _ π Φ) := by
  have one₁ : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R := fun g => by rw [e]; exact one _
  let η₁ : G →* (𝔸 R G)ˣ := (Units.map (algebraMap R (𝔸 R G)).toMonoidHom).comp χ * Iwasawa.univChar _ G
  let η₂ : H →* (𝔸 R H)ˣ := (Units.map (algebraMap R (𝔸 R H)).toMonoidHom).comp χ₂ * Iwasawa.univChar _ H
  have s₁ : Pt.Small p η₁ := TupleFiniteness.small_tw' one₁
  have s₂ : Pt.Small p η₂ := TupleFiniteness.small_tw' one
  have h₁ : tw χ = Pt.ofChr (algebraMap (𝕆 R) (𝔸 R G)) η₁ := rfl
  have h₂ : tw χ₂ = Pt.ofChr (algebraMap (𝕆 R) (𝔸 R H)) η₂ := rfl
  have hR : (Pt.ofChr (algebraMap (𝕆 R) (𝔸 R H)) η₂).pull π = Pt.ofChr (algebraMap (𝕆 R) (𝔸 R H)) (η₂.comp π.toMonoidHom) :=
    Pt.ofChr_pull π _ s₂
  have hL : (Pt.ofChr (algebraMap (𝕆 R) (𝔸 R G)) η₁).map (Iwasawa.push (𝕆 R) π).toRingHom =
      Pt.ofChr (algebraMap (𝕆 R) (𝔸 R H)) (η₂.comp π.toMonoidHom) := by
    have s₃ : Pt.Small p ⇑(η₂.comp π.toMonoidHom) := by
      obtain ⟨J, c, hp, h⟩ := s₂
      exact ⟨J, c, hp, fun a => by rw [MonoidHom.comp_apply]; exact h _⟩
    refine Pt.ofChr_eq (algebraMap (𝕆 R) (𝔸 R H)) s₃ (y := (Pt.ofChr (algebraMap (𝕆 R) (𝔸 R G)) η₁).map (Iwasawa.push (𝕆 R) π).toRingHom)
      (fun a => ?_) (fun g => ?_)
    · rw [Pt.map_apply, Pt.ofChr_algebraMap]
      exact (Iwasawa.push (𝕆 R) π).commutes a
    · rw [Pt.map_apply, Pt.ofChr_of _ s₁]
      have eu : ∀ {K : Type} [CommGroup K] [TopologicalSpace K] (k : K), ((Iwasawa.univChar (𝕆 R) K k : (𝔸 R K)ˣ) : 𝔸 R K) = Iwasawa.of _ k :=
        fun _ => rfl
      show (Iwasawa.push (𝕆 R) π) (algebraMap R (𝔸 R G) (χ g) * ((Iwasawa.univChar (𝕆 R) G g : (𝔸 R G)ˣ) : 𝔸 R G)) =
        algebraMap R (𝔸 R H) (χ₂ (π g)) * ((Iwasawa.univChar (𝕆 R) H (π g) : (𝔸 R H)ˣ) : 𝔸 R H)
      rw [eu, eu, map_mul, Iwasawa.push_of, e, IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R G),
        IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R H), AlgHom.commutes]
  calc Iwasawa.push _ π (tw χ Φ) = (Pt.ofChr (algebraMap (𝕆 R) (𝔸 R G)) η₁).map (Iwasawa.push (𝕆 R) π).toRingHom Φ := by rw [h₁]; rfl
    _ = (Pt.ofChr (algebraMap (𝕆 R) (𝔸 R H)) η₂).pull π Φ := by rw [hL, hR]
    _ = tw χ₂ (Iwasawa.push _ π Φ) := by rw [h₂]; rfl

end ArtinAllFieldsProofs.RetractionTameTwist
