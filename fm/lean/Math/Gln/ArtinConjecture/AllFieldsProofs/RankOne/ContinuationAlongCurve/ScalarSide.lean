import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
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

theorem far_scal {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) :
    ∃ (b : ℤ) (l : 𝒯.E.𝔸 (𝕆 R)) (c₀ : Vec.Pt u.K → C), (∀ σ ∈ cmType u.K t, b ≤ m σ) ∧ An.IsScal C M 𝒯.S t b ι l c₀ (An.ref (𝕆 R) ![k]) := by
  obtain ⟨l, c, hc⟩ := An.exists_isScal_reference (Λ := 𝕆 R) (C := C) (A := C) (F := M) (s := t) (S := 𝒯.S) (w := ![k]) (b := 1 - k)
    (fun i j hij => (lt_irrefl i (hij.trans_eq (Subsingleton.elim j i))).elim) (fun i => by fin_cases i; simp)
  refine ⟨1 - k, l, algebraMap _ C ∘ c, fun σ hσ => ?_, hc ι pt.toIsPt⟩
  have e := hi σ hσ 0
  simp only [Matrix.cons_val_zero] at e
  omega
end ArtinAllFieldsProofs.RankOneLaplace
