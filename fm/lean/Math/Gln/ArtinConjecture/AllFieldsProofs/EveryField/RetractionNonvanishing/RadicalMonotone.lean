import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.CommonZerosStep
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
theorem radical_mono_t_of
    (hisRep : ∀ {T : F.Lev} (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ {T : F.Lev} (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (haway : ∀ {T : F.Lev} (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : ∀ {S : F.Lev}, Small S x → ∀ (v : B.PrimesAboveP F.K),
      AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    [IsLocalRing A] [IsNoetherianRing A] (h : Good X S x) (k : IsHalf x f c) {T T' : F.Lev} (dp : S.DeepLE T)
    (tk : tameKer X.set S.set T ≠ ⊤) (v : IsVisibleExtension X.set S.set T T') :
    Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.xi t j x f c) ≤
      (Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T' => r.1.xi t j x f c)).radical := by
  unfold IsVisibleExtension at v
  induction v with
  | refl => exact Ideal.le_radical
  | tail a b ih =>
    rename_i T₁ T₂
    have d₁ : T.DeepLE T₁ := Annihilation.deepLE_of_isVisibleExtension a
    have tk₁ : tameKer X.set S.set T₁ ≠ ⊤ := fun e =>
      tk (Annihilation.tameKer_top.2 (eq_bot_mono (Annihilation.tm_le_tm_of_le d₁.le) (Annihilation.tameKer_top.1 e)))
    exact ih.trans ((Ideal.radical_mono (step t j (fun r => hisRep r) (fun r => hhere r) (fun r => haway r)
      (fun hs => hpos hs) h k (Annihilation.deep_trans dp d₁) tk₁ b)).trans (Ideal.radical_idem _).le)

end ArtinAllFieldsProofs.RetractionZeroLocus
