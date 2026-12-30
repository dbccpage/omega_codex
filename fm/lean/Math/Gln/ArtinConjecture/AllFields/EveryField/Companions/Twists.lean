import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Main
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
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

theorem often_twist (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) (anti : StrictAnti w) {Θ : Sys F R} (pt : IsPt p ι) {ω : Rˣ} {b k} (low : ∀ i, 1 ≤ w i + b)
    (norm : ∀ T T' (l : T ≤ T'), X ⊔ S ≤ T → down l (Θ T') = euler x T T' * Θ T)
    (ct : ∀ T ≥ X ⊔ S, ∀ (𝒯 : An.Torus u.K) π, 𝒯.IsGlobalTwistAt T π → ∃ f, 𝒯.Continues (C := C) M t b (An.ref R w) ω (Iwasawa.push _ π (Θ T)) ⟨C, ι, pt⟩ f)
    (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (np : ∃ σ τ, m σ ≠ m τ) {γ : Path 𝒯 t C m} (dp : (X ⊔ S).DeepLE T) (ht : tameKer (Gal.wildLev F).set (Gal.wildLev F).set T ≠ ⊤) {r : Retr 𝒯 X T}
    (hr : ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 (X ⊔ S) g) (o : HasOrderLEAlong M w (algebraMap R _ ω) (r.edge t M w (Θ T)) ι γ k)
    {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g)) :
    Often 𝒯 (Gal.wildLev F) (X ⊔ S) fun T r => HasOrderLEAlong M (w · + e) (algebraMap R _ ω) (r.edge t M (w · + e) (tw (T.desc a) (Θ T))) ι γ' k :=
  ArtinAllFieldsProofs.RetractionTameTwist.often_twist_l1 h deep l1 f1 anti pt low norm ct hb np dp ht hr o has small loc dir eq

end ArtinAllFields.EF.Companions₂
