import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Weights
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Gal
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {n : ℕ} {Λ : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ] {P : GPt F n Λ} {e : Eig (n + 1) S Λ} {𝔭 𝔰 : Ideal Λ}

variable (P e 𝔭 𝔰) in
structure OnSheet : Prop where
  f1 : F.F1
  deep : S.IsDeep
  large : S.Large
  rep : IsRep S P
  of : e.BelongsTo₂ P
  seed : IsSeedAt S P 𝔰
  prime : 𝔭.IsPrime
  le : 𝔭 ≤ 𝔰
  p_not : (p : Λ) ∉ 𝔭
  ind : ∀ j, ∃ 𝔯 : Ideal Λ, 𝔯.IsPrime ∧ 𝔭 ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j

variable [IsLocalRing A] [IsNoetherianRing A] (x : StageRingProduct R →+* A) (φ : A →+* Λ)

structure Classifies (y : Datum N (StageRingProduct R) S) (e : Eig N S Λ) (𝔮 : Ideal Λ) [𝔮.IsPrime] : Prop where
  ok : y.Ok
  lim : Pat.IsLim StageUltrafilter₃ x
  loc : IsLocalHom φ
  same : (y.map (φ.comp x)).Same e.toDatum
  versal : (y.map x).Versal ((algebraMap Λ 𝔮.ResidueField).comp φ)

namespace Num

theorem poor_top_and_poor_bot_of_parallel_weights [IsDomain Λ] [ArtinSoluble.CA.IsCNL A] [IsLocalHom φ] (inj : Function.Injective φ) (dp : S.IsDeep) (rep : IsRep S P) (of : e.BelongsTo₂ P) (r : D.MultiplicityLowerBound e ⊥)
    {𝔷 : Ideal A} [𝔷.IsPrime] (h0 : (p : A) ∉ 𝔷) (η : ∀ v i, e.η v i ∈ φ '' 𝔷) {k : F.Prime → Fin (n + 1) → ℤ} (sp : D.Spaced k)
    (gap : ∀ v, Wild v → ∀ i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷) : D.MultiplicitySumUpperBound ⊤ e ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e ⊥ :=
  ArtinAllFieldsProofs.ClassicalPointWeights.poor_of_weights_of_richPoorBalancedWeight D inj dp rep of r h0 η sp gap wt (PatchedCuspForms.richPoorBalW₂ D S n k)

end ArtinAllFields.EF.Sh.Num
