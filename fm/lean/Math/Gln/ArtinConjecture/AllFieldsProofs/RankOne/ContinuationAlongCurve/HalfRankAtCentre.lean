import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CentreConditions.TaylorPointRegular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem half_centre {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) {Fr : Blk.Frame u.K} {e} (he : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e)
    {fs} (hf : IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs) {P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) C⟦X⟧} {Q : Matrix (Half u) (Half u) C⟦X⟧} {e₀ : ℕ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (eq : (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt.point χ')).val (e χ' (rig u t a, ()))) = smithProd P (PowerSeries.X ^ e₀) Q) :
    IsHalf (.ofChar χ) (PowerSeries.constantCoeff.comp (γ.tay pt.point))
        (fun i => (lastForms (fun l => (fs l).map (γ.tay pt.point)) P⁻¹ i).map PowerSeries.constantCoeff) ∧
      Regular (atU (γ.tay pt.point)) (locTw 𝒯.π (cpt (.ofChar χ) u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) := by
  classical
  have reg2 := ArtinAllFieldsProofs.RegularTaylorPoint.regular_tay (χ := χ) pt hi γ o hV
  refine ⟨?_, reg2⟩
  have hφ₀ : PowerSeries.constantCoeff.comp (γ.tay pt.point) = ev pt.point γ.χ := by
    ext a
    exact γ.jet_zero (Torus.holOn_ev pt.point a)
  refine ⟨?_, ?_, ?_⟩
  · exact ArtinAllFieldsProofs.RegularTaylorPoint.regular_comp reg2 PowerSeries.constantCoeff
      (fun x hx => PowerSeries.isUnit_iff_constantCoeff.2 hx) (fun y => PowerSeries.C y) (fun y => by simp)
  · have e1 : (fun i => (lastForms (fun l => (fs l).map (γ.tay pt.point)) P⁻¹ i).map PowerSeries.constantCoeff)
        = lastForms (fun l => (fs l).map (ev pt.point γ.χ)) (P⁻¹.map PowerSeries.constantCoeff) := by
      funext i
      rw [ArtinAllFieldsProofs.RegularTaylorPoint.lastForms_map]
      congr 1
      funext l
      rw [ArtinAllFieldsProofs.RegularTaylorPoint.map_map', hφ₀]
    rw [e1, hφ₀]
    refine ArtinAllFieldsProofs.RegularTaylorPoint.isCond_lastForms hf.indep ?_
    have hu := (Matrix.isUnit_nonsing_inv_det P hP).map PowerSeries.constantCoeff
    rwa [RingHom.map_det] at hu
  · obtain ⟨g, hg, hn⟩ := γ.moves pt.point np
    refine ⟨g, hg, fun n hn0 => ?_⟩
    have := (hn n hn0).map PowerSeries.constantCoeff
    simpa using this
end ArtinAllFieldsProofs.RankOneLaplace
