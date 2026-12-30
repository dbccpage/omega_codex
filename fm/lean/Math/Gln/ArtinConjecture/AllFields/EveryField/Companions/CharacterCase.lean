import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.JetContinuation
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem mild_one {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ} (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) :
    Mild t S M ![k] (determinantAtP u (.ofChar χ)) (fun T (r : Retr 𝒯 X T) => β * r.xi t j (.ofChar χ) (algebraMap _ _) c) ι := by
  have key : ∀ {n e : ℕ} {U v : C⟦X⟧}, IsUnit U → e ≤ n → PowerSeries.constantCoeff v ≠ 0 →
      ¬ (PowerSeries.X : C⟦X⟧) ^ (n + 1) ∣ U * PowerSeries.X ^ e * v := by
    intro n e U v hU hen hv hd
    have h1 : (PowerSeries.X : C⟦X⟧) ^ (e + 1) ∣ U * PowerSeries.X ^ e * v := (pow_dvd_pow _ (by omega)).trans hd
    rw [mul_assoc, hU.dvd_mul_left, pow_succ] at h1
    have hX : (PowerSeries.X : C⟦X⟧) ^ e ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    exact hv (PowerSeries.X_dvd_iff.mp ((mul_dvd_mul_iff_left hX).mp h1))
  intro m hi np γ
  obtain ⟨c', e, he, hh, H⟩ := ArtinAllFieldsProofs.RankOneLaplace.cont_jet h hδ wt ex pt hi np γ
  have irr : Submodule.span C (Set.range ((MatRep.ofChar χ).map
      ((PowerSeries.constantCoeff.comp (γ.tay pt.point)).comp (algebraMap R (Iwasawa (𝕆 R) 𝒯.G))))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun A => ?_
    have hA : A = A () () • ((MatRep.ofChar χ).map
        ((PowerSeries.constantCoeff.comp (γ.tay pt.point)).comp (algebraMap R (Iwasawa (𝕆 R) 𝒯.G)))) 1 := by
      rw [map_one]; ext a b; cases a; cases b; simp
    rw [hA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  have h2 := often_xi t j h hh (Field.toIsField C) irr
  filter_upwards [h2, eventually_deepLE_mods (X := X) (S := S) (Q := S)] with T hT hdeep
  filter_upwards [hT] with r hr
  obtain ⟨g, f, U, hext, hg, hU, hjet⟩ := H T hdeep r
  refine ⟨g, f, hext, hg, ?_⟩
  rw [hjet]
  refine key hU he ?_
  rw [Retr.map_xi]
  exact hr

end ArtinAllFields.EF.Companions₂
