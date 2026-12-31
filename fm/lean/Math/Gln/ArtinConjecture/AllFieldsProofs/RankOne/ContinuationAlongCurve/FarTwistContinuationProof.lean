import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.FarTwistContinuation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.FarTwistCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.ScalarSide
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Overconvergence
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.ScalarIdentity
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

theorem far_cont' {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) :
    ∃ (Fr : Blk.Frame u.K) (e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C), IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e ∧
      ∀ fs, IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs → ∀ T', S.DeepLE T' → ∀ r : TameUnramifiedRetraction 𝒯 X S T', ∃ g w : Chars 𝒯.G C → C,
        HolOn (𝒯.hyp t C m) w ∧ w γ.χ ≠ 0 ∧ g γ.χ ≠ 0 ∧
        (HolOn (𝒯.hyp t C m) (xiU t j (.ofChar χ) r.1 pt.point fs e) →
          Ext t m M ![k] (determinantAtP u (.ofChar χ)) (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c) ι g (w * xiU t j (.ofChar χ) r.1 pt.point fs e)) := by
  obtain ⟨b, l, c₀, hb, hs⟩ := far_scal h hδ wt ex pt hi
  have ov := fun T' dl (r : TameUnramifiedRetraction 𝒯 X S T') => far_over h hδ wt ex pt hi hs T' dl r
  obtain ⟨lh, hh, Fr, D, κ, Vv, bb, H, es, φ, sc, pair, hφ, hc, hβ⟩ := ex
  have hi' : High t m (fun _ : Unit => k) := fun σ hσ _ => hi σ hσ 0
  obtain ⟨e, ee, -⟩ := exists_exps (𝒯 := 𝒯) (Fr := Fr) o hi'
  refine ⟨Fr, e, ee, fun fs cf T' dl r => ?_⟩
  obtain ⟨g, w₁, hg, hw₁, g0, w₁0, hL⟩ :=
    far_coord (β := β) h hδ wt pt hi np γ o hV lh hh H es hc dl r ee fs cf
  obtain ⟨w₂, hw₂, w₂0, hS⟩ :=
    far_val (M := M) h hδ wt pt hi np γ o hV lh hh H es hc dl r sc pair hφ hβ hb hs (ov T' dl r)
  refine ⟨g, fun χ' => w₁ χ' * w₂ χ', hw₁.mul hw₂, mul_ne_zero w₁0 w₂0, g0, fun hx => ⟨hg, (hw₁.mul hw₂).mul hx, b, l, c₀, hb, hs, ov T' dl r, ?_⟩⟩
  filter_upwards [hL, hS] with y h1 ⟨δ', hδ', x, hx', h2⟩
  have h1' := h1 δ' hδ' x hx'
  rw [smul_eq_mul]
  simp only [Pi.mul_apply]
  linear_combination w₂ y.2 * h1' - g y.2 * h2


end ArtinAllFieldsProofs.RankOneLaplace
