import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.LocalCharacterRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.SmallnessDeeperModuli
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.CohomologyCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.XiHolomorphic
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.JetLaplaceSum
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.ElementaryDivisors
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.LaplaceSumSmithForm
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalfRankAtCentre
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.FarTwistContinuationProof
set_option autoImplicit false
set_option maxSynthPendingDepth 3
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
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {ν : Type} [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem _root_.ArtinAllFieldsProofs.RankOneLaplace.cont_jet {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) :
    ∃ (c' : Half u × Unit → Form u.K.fixingSubgroup Unit C⟦X⟧) (e : ℕ), e ≤ collisionCount t m ![k] ∧
      IsHalf (.ofChar χ) (PowerSeries.constantCoeff.comp (γ.tay pt.point)) (fun i => (c' i).map PowerSeries.constantCoeff) ∧
      ∀ T' : F.Lev, S.DeepLE T' → ∀ r : TameUnramifiedRetraction 𝒯 X S T', ∃ (g : Chars 𝒯.G C → C) (f : Chars 𝒯.G C → C) (U : C⟦X⟧),
        Ext t m M ![k] (determinantAtP u (.ofChar χ)) (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c) ι g f ∧ g γ.χ ≠ 0 ∧ IsUnit U ∧
        γ.jet f = U * PowerSeries.X ^ e * r.1.xi t j (.ofChar χ) (γ.tay pt.point) c' := by
  obtain ⟨V, o, hV⟩ := ArtinAllFieldsProofs.RankOneLaplace.exists_V h wt pt
  obtain ⟨Fr, e, he, H⟩ := ArtinAllFieldsProofs.RankOneLaplace.far_cont' h hδ wt ex pt hi np γ o hV
  obtain ⟨fs, hf⟩ := ArtinAllFieldsProofs.RankOneLaplace.exists_coord h hδ wt ex pt hi γ
  obtain ⟨P, Q, e₀, he₀, hP, hQ, eq⟩ := ArtinAllFieldsProofs.RankOneLaplace.elem h hδ wt ex pt hi γ o hV he hf
  obtain ⟨hhalf, hreg⟩ := ArtinAllFieldsProofs.RankOneLaplace.half_centre h hδ wt ex pt hi np γ o hV he hf hP hQ eq
  refine ⟨_, e₀, he₀, hhalf, fun T' hT' r => ?_⟩
  obtain ⟨g, w, hw, hw0, hg0, hext⟩ := H fs hf T' hT' r
  have hx := ArtinAllFieldsProofs.RankOneLaplace.holomorphicOn_xi (j := j) (.ofChar χ) r.1 pt.point fs he.hol
  refine ⟨g, _, γ.jet w * (P.det * Q.det), hext hx, hg0, ?_, ?_⟩
  · refine (IsUnit.mul ?_ (hP.mul hQ))
    rw [PowerSeries.isUnit_iff_constantCoeff, γ.jet_zero hw]
    exact hw0.isUnit
  · rw [γ.jet_mul hw hx, ArtinAllFieldsProofs.RankOneLaplace.jet_xi_eq_laplaceSum (.ofChar χ) r.1 pt.point γ fs he.hol, eq,
      ArtinAllFieldsProofs.RankOneLaplace.lap_smith (.ofChar χ) r.1 (ArtinAllFieldsProofs.RankOneLaplace.small_deep h.toSmall hT') _ hreg _ P Q hP]
    ring

end ArtinAllFields.EF.Companions₂
