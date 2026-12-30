import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.UniversalTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.KrullClosedness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.PushforwardContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}


variable (t j) in
theorem zero_closed_d_of
    (hisRep : ∀ (r : Retr 𝒯 X T) (_ : Small T x), (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ (v : B.PrimesAboveP F.K),
      AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) :
    IsClosed {r : CyclotomicRetraction 𝒯 X S T | r.1.xi t j x f c = 0} := by
  cases isEmpty_or_nonempty (CyclotomicRetraction 𝒯 X S T) with
  | inl e =>
    convert isClosed_empty
    ext r; exact isEmptyElim r
  | inr hne =>
  obtain ⟨r₀⟩ := hne
  obtain ⟨s, a, l, H⟩ := Univ.xi_expand_d t j hisRep hhere haway hpos h k dp r₀
  let e := s.equivFin
  let g : Fin s.card → CyclotomicRetraction 𝒯 X S T → Iwasawa (𝕆 R) 𝒯.G := fun i r => inc R _ (Det.pu (PowerSeries R) r.1.φ (l (e.symm i)))
  have hset : {r : CyclotomicRetraction 𝒯 X S T | r.1.xi t j x f c = 0} = {r | ∑ i : Fin s.card, a (e.symm i) * f (g i r) = 0} := by
    ext r
    obtain ⟨w, hw⟩ := H r
    have hu : IsUnit (f (inc R _ (w : 𝕀 R 𝒯.G))) := (w.isUnit.map _).map _
    have hs : ∑ i : Fin s.card, a (e.symm i) * f (g i r) =
        ∑ q ∈ s, a q * f (inc R _ (Det.pu (PowerSeries R) r.1.φ (l q))) := by
      rw [← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    change r.1.xi t j x f c = 0 ↔ ∑ i : Fin s.card, a (e.symm i) * f (g i r) = 0
    rw [hw, hs, hu.mul_right_eq_zero]
  rw [hset]
  exact isClosed_sum_eq_zero f _ g fun i r m => ContPush.eventually_inc_pushforward_sub_mem_dRetr (l (e.symm i)) m r

end ArtinAllFieldsProofs.RetractionZeroLocus
