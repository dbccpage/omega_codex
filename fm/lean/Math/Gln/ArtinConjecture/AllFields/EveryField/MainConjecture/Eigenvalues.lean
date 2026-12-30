import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Ratio
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Fixed
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {B : L.Base p} {𝔨 : GlobalChoices₂ B} {𝔫 : Sh.Num F} (𝔬 : FieldChoices 𝔨 𝔫) {Q : F.Lev} {O O' : Type} [CommRing O]

structure Numbers (δ : Fin (n + 1) → Q.H →* Oˣ) (P : Rep p n O) : Prop where
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F.G, ∀ i, δ i (Q.loc w g) = P.δ w g i
  roots : ∀ w ∈ Q, ∀ g ∈ w.D ⊓ F.G, (Gal.toMat P.t (P.x g)).charpoly = ∏ i, (.X - .C (δ i (Q.loc w g)).1)

section
variable [IsCNL O] [PComplete p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [CommRing O'] [IsCNL O'] [Algebra ℤ_[p] O'] [Algebra (Witt p) O']
  {δ : Fin (n + 1) → Q.H →* Oˣ} {x : MatRep F.G (Fin (n + 1)) O} {θ : Sys F O} (fx : ∀ w ∈ Q, w.IsFixed)
  (sm : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) (h : 𝔬.patchedTheta.IsEig δ x θ)
include fx sm h

theorem FieldChoices.isEig_map (f : O →+* O') [IsLocalHom f] (w : f.comp (algebraMap (Witt p) O) = algebraMap _ _) :
    𝔬.patchedTheta.IsEig (fun i => (Units.map f.toMonoidHom).comp (δ i)) (x.map f) fun S => measureRingMap f (θ S) :=
  have m := PComplete.mem_maximalIdeal p O
  (Th.isEig_zet_iff_isEig_raw 𝔬 (map_natCast f p ▸ map_nonunit f _ m)).2 (Th.isEig_map 𝔬 fx sm ((Th.isEig_zet_iff_isEig_raw 𝔬 m).1 h) f w)
theorem FieldChoices.hasPole : ∃ N, ∀ S, Mod (𝔬.X ⊔ Q) S → HasPole N (θ S) := Th.hasPole 𝔬 fx sm ((Th.isEig_zet_iff_isEig_raw 𝔬 (PComplete.mem_maximalIdeal p O)).1 h)
theorem FieldChoices.hasNorms : HasNorms (𝔬.X ⊔ Q) x θ := fun _ _ l a b => Th.down_of_steps x θ l fun _ _ l _ s t =>
  Th.step_fixed 𝔬 fx sm ((Th.isEig_zet_iff_isEig_raw 𝔬 (PComplete.mem_maximalIdeal p O)).1 h) (a.1.trans s) l fun w m => b.2 w (t m)
end

variable (𝔨 n) in
structure GlobalChoices₂.IsGround (𝔤 : Ground B K) : Prop where
  t : 𝔤.t = 𝔨.s
  mem_X : ∀ w, w ∈ 𝔤.X ↔ ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q
  values : ∀ F (h : F ≤ K) (𝔫 : Sh.Num F) (𝔬 : FieldChoices 𝔨 𝔫) (A O : Type) [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] [CommRing O] [IsCNL O] [PComplete p O]
    [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [Fits p O] (f : A →+* O) (Q : F.Lev) (P : Rep p n A) (δ : _ → Q.H →* Oˣ) θ, IsTuple Q P →
    Numbers δ (P.map f) → 𝔬.patchedTheta.IsEig δ ((P.map f).rep F) θ → HasValues B (𝔤.chr O h) 𝔤.X.set (𝔬.X ⊔ Q) ((P.map f).rep F) θ

variable (𝔨 n K) in
theorem GlobalChoices₂.exists_values [B.Over K.G] (h : IsFixedField K.G) : ∃ 𝔤 : Ground B K, 𝔨.IsGround n 𝔤 :=
  (Op.exists_ground n K 𝔨 h).imp fun _ ⟨t, m, v⟩ => ⟨t, m, fun F le 𝔫 𝔬 A O _ _ _ _ _ _ _ _ _ _ f Q P δ θ tu nb eig =>
    v F le 𝔫 𝔬 A O f Q P δ θ tu nb.wild ((Th.isEig_zet_iff_isEig_raw (𝔬 := 𝔬) (PComplete.mem_maximalIdeal p O)).1 eig)⟩

end ArtinAllFields.EF.MC
