import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.Reduction
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.GlobalUnit
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev frob tau)
open Pat (OO)
open scoped An
variable {p a b : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {X T : D.K.Lev} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K} {C : EF.Companions₂.CompleteFieldOverPadicComplex p}

variable (v) in
structure HasWt (d : (wildLev D.K).H →* Rˣ) (k : ℤ) : Prop where
  small : ∀ g, (d g).1 - 1 ∈ maximalIdeal R
  wt : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (d ((wildLev D.K).loc (D.B.place v.emb) (D.B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ k).1

theorem continues_unit [IsDomain R] [CharZero R] [Algebra (Z2 p) R] (𝔬 : FieldChoices 𝔨 𝔫) (j : Witt p →+* R) [IsLocalHom j] (z2 : ∀ z : Z2 p, algebraMap _ R z = j (algebraMap _ _ z))
    {x : An.BanachAlgebraPoint p R C} (hj : ∀ y, x.baseRingHom₂ (j y) = algebraMap ℂ_[p] x.A (y : ℂ_[p])) (r : EF.Companions₂.Retr 𝒯 X T) {w : Fin (a + 1) → ℤ} {w' : Fin (b + 1) → ℤ} {d d' : _ →* Rˣ}
    (hd : HasWt v d (∑ i, w i)) (hd' : HasWt v d' (∑ i, w' i)) (anti : StrictAnti (Fin.append w w')) {B : ℤ} (hb : ∀ i, 1 ≤ w' i + B) {ω ω' Θ Θ' f f'}
    (h : 𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R w) ω Θ x f) (h' : 𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R w') ω' Θ' x f')
    {κ} (hκ : κ = 𝔬.unit j a b d d' ∨ κ = 𝔬.unit j b a d' d) : ∃ e : (𝕆 R)ˣ,
    𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R (Fin.append w w')) (ω * ω') (Iwasawa.push _ r.φ (glob (wildLev D.K) T κ) * Θ * Θ') x (x.ι e.1 • (f * f')) := by
  obtain ⟨m, c, e⟩ := TrivialZeros₂.FaceUnit₂.push_glob_unit (w := w) (w' := w') 𝔬 j z2 r hd.small hd'.small hd.wt hd'.wt hκ
  exact TrivialZeros₂.FaceUnit₂.continues_of_core 𝔬 j z2 hj r anti hb h h' m c e

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
