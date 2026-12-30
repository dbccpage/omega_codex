import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.IwasawaZeroSet
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.UniversalTwist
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

theorem zero_closed_of_univ (fld : IsField A) {Λu : Type} [CommRing Λu] (ev : TameUnramifiedRetraction 𝒯 X S T → Λu →+* 𝕀 R 𝒯.G)
    (hxi : ∃ (σ : Type) (s : Finset σ) (a : σ → A) (l : σ → Λu), ∀ r : TameUnramifiedRetraction 𝒯 X S T, ∃ w : (𝕀 R 𝒯.G)ˣ,
      r.1.xi t j x f c = f (inc R _ w) * ∑ g ∈ s, a g * f (inc R _ (ev r (l g))))
    (loc : ∀ (l : Λu) (n : ℕ) (r : TameUnramifiedRetraction 𝒯 X S T), ∀ᶠ r' in 𝓝 r, ev r' l - ev r l ∈ maximalIdeal (𝕀 R 𝒯.G) ^ n) :
    IsClosed {r : TameUnramifiedRetraction 𝒯 X S T | r.1.xi t j x f c = 0} := by
  let _ : Field A := fld.toField
  obtain ⟨σ, s, a, l, h⟩ := hxi
  have e : {r : TameUnramifiedRetraction 𝒯 X S T | r.1.xi t j x f c = 0} =
      {r : TameUnramifiedRetraction 𝒯 X S T | ∑ g ∈ s, a g * (f.comp (inc R _)) (ev r (l g)) = 0} := by
    ext r
    obtain ⟨w, hw⟩ := h r
    have hne : f (inc R _ w) ≠ 0 := (w.isUnit.map (f.comp (inc R _))).ne_zero
    simp only [Set.mem_ofPred_eq, hw, mul_eq_zero, hne, false_or, RingHom.comp_apply]
  rw [e]
  exact ClosedHSum.isClosed_sum (f.comp (inc R _)) s a (fun g r => ev r (l g)) fun g n r => loc (l g) n r

theorem zero_closed_of_loc
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (fld : IsField A) (dp : S.DeepLE T)
    (loc : ∀ (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : TameUnramifiedRetraction 𝒯 X S T), ∀ᶠ r' in 𝓝 r,
      Det.pu (PowerSeries R) r'.1.φ l - Det.pu (PowerSeries R) r.1.φ l ∈ maximalIdeal (𝕀 R 𝒯.G) ^ n) :
    IsClosed {r : TameUnramifiedRetraction 𝒯 X S T | r.1.xi t j x f c = 0} := by
  rcases isEmpty_or_nonempty (TameUnramifiedRetraction 𝒯 X S T) with hE | hN
  · convert isClosed_empty
    exact Set.eq_empty_of_isEmpty _
  obtain ⟨r₀⟩ := hN
  obtain ⟨s, a, l, H⟩ := Univ.xi_expand t j hisRep hhere haway hpos h k dp r₀
  exact zero_closed_of_univ fld (fun r => (Det.pu (PowerSeries R) r.1.φ : 𝕀 R T.LevelClassGroup →+* 𝕀 R 𝒯.G)) ⟨_, s, a, l, H⟩ loc

theorem zero_closed_of
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (fld : IsField A) (dp : S.DeepLE T) :
    IsClosed {r : TameUnramifiedRetraction 𝒯 X S T | r.1.xi t j x f c = 0} :=
  zero_closed_of_loc hisRep hhere haway hpos h k fld dp fun l n r => ContPush.eventually_pushforward_sub_mem_uRetr l n r

end ArtinAllFieldsProofs.RetractionZeroLocus
