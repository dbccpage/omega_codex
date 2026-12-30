import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.CharacterCase
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W] {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Algebra (OO W) R] [Algebra (Z2 p) R]

theorem mild_rank_one (𝔬 : FieldChoices 𝔨 𝔫) {χ : D.K.G →* Rˣ} (h : Good 𝔬.X (𝔬.X ⊔ S) (.ofChar χ)) {Θ : Sys D.K R} {𝒯 : Torus u.K} {δ : 𝒯.G →* (𝕆 R)ˣ} (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (D.B.loc D.K.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (D.B.loc D.K.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact 𝔨.s (baseCoefficientHom ((MC.const W R).comp (Big.j u))) (𝔬.M u) δ k c β)
    (hx : ∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T,
      Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R ![k]) (Iwasawa.push _ r.φ (Θ T))) ∧
      ∃ e : (Iwasawa (𝕆 R) 𝒯.G)ˣ, r.edge 𝔨.s (𝔬.M u) ![k] (Θ T) = e • (β * r.xi 𝔨.s ((MC.const W R).comp (Big.j u)) (.ofChar χ) (algebraMap _ _) c))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom ((MC.const W R).comp (Big.j u))) ι) :
    (∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T, Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R ![k]) (Iwasawa.push _ r.φ (Θ T)))) ∧
      Mild 𝔨.s (𝔬.X ⊔ S) (𝔬.M u) ![k] (determinantAtP u (.ofChar χ)) (fun T (r : Retr 𝒯 𝔬.X T) => r.edge 𝔨.s (𝔬.M u) ![k] (Θ T)) ι := by
  refine ⟨fun T dp r => (hx T dp r).1, ?_⟩
  refine mild_of_unit pt.toIsPt (mild_one h hδ wt ex pt) fun T dp r => ?_
  obtain ⟨-, e, he⟩ := hx T dp r
  exact ⟨e.1, e.isUnit, by rw [he, Units.smul_def, Algebra.smul_def]⟩

end ArtinAllFieldsProofs.MildCentre
