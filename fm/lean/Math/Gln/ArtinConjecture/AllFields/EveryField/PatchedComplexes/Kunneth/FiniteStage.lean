import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStageFaces
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedKunneth
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p M n n' : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} (b : Bool)
  [IsSt p R] [NeZero n] [NeZero n'] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} {δ₁ : Fin n → (Af K)ˣ →* Rˣ} {δ₂ : Fin n' → (Af K)ˣ →* Rˣ} (c : IsChar p S δ)
  (e₁ : δ ∘ Fin.castAdd n' = δ₁) (e₂ : δ ∘ Fin.natAdd n = δ₂)
include c e₁ e₂

theorem stage_ord : IsStage n n' X S b (Y := functionChainComplex X S (X.principalSeriesAt R S δ) (X.allow S (Face.types n n' {b})))
    (Y' := functionChainComplex X S (X.principalSeriesAt R S δ) (X.allow S (Face.types n n' ∅))) (Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id)) (·.on _ _)
    (·.on (X.principalSeriesAt R S δ₁) ∅) (·.on (X.principalSeriesAt R S δ₂) ∅) {z | HasCen X S (X.principalSeriesAt R S δ₁) {z}} {z | HasCen X S (X.principalSeriesAt R S δ₂) {z}} (Oper.HasBdAt b δ δ₁ δ₂) :=
  Row.stage_ord X b c e₁ e₂

variable {B : Blk (n + n') M K} (le : B.V ⊆ S) {V : RepCochainComplex R (GA K M)} {w : ℕ} (bd : Within w V) (md : ∀ k, IsMod B.V (V.X k))
include le bd md

theorem stage_left {B' : Blk n M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) :
    IsStage n n' X S b ((totMap (chainsRestrict X S (parRel X S δ B) (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b})))).app V)
      (fun T => (totMap (T.nat _ _)).app V) (fun T => (totMap (T.nat (parRel X S δ₁ B') ∅)).app V) (·.on (X.principalSeriesAt R S δ₂) ∅)
      {z | ∀ k, HasCen X S (indSub (parRel X S δ₁ B') (V.X k)) {z}} {z | HasCen X S (X.principalSeriesAt R S δ₂) {z}} :=
  Row.stage_left X b c e₁ e₂ le md hV ho

theorem stage_right {B' : Blk n' M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) :
    IsStage n n' X S b ((totMap (chainsRestrict X S (parRel X S δ B) (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b})))).app V)
      (fun T => (totMap (T.nat _ _)).app V) (·.on (X.principalSeriesAt R S δ₁) ∅) (fun T => (totMap (T.nat (parRel X S δ₂ B') ∅)).app V)
      {z | HasCen X S (X.principalSeriesAt R S δ₁) {z}} {z | ∀ k, HasCen X S (indSub (parRel X S δ₂ B') (V.X k)) {z}} :=
  Row.stage_right X b c e₁ e₂ le md hV ho

end ArtinAllFields.EF.Sh.PatchedKunneth
