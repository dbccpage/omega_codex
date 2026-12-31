import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.MeasureIdentity
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.BlockOrder
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev)
open scoped ArtinAllFields.EF.An
variable {p a b : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {X T : D.K.Lev} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K}

theorem push_glob_unit [IsDomain R] [CharZero R] [Algebra (Z2 p) R] (𝔬 : FieldChoices 𝔨 𝔫) (j : Witt p →+* R) [IsLocalHom j]
    (z2 : ∀ z : Z2 p, algebraMap _ R z = j (algebraMap _ _ z)) (r : EF.Companions₂.Retr 𝒯 X T) {w : Fin (a + 1) → ℤ} {w' : Fin (b + 1) → ℤ}
    {d d' : (wildLev D.K).H →* Rˣ}
    (sm : ∀ g, (d g).1 - 1 ∈ maximalIdeal R) (sm' : ∀ g, (d' g).1 - 1 ∈ maximalIdeal R)
    (wt : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (d ((wildLev D.K).loc (D.B.place v.emb) (D.B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ (∑ i, w i)).1)
    (wt' : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (d' ((wildLev D.K).loc (D.B.place v.emb) (D.B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ (∑ i, w' i)).1)
    {κ} (hκ : κ = 𝔬.unit j a b d d' ∨ κ = 𝔬.unit j b a d' d) :
    ∃ (m : An.Two.Maps 𝒯.an.E R 𝒯.an.d) (c : (𝕆 R)ˣ), letI := j.toAlgebra;
      Iwasawa.push _ r.φ (glob (wildLev D.K) T κ) = c.1 • 𝒯.an.atInf m (EF.Op.kappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.an.S R)
        (fun z => An.ref R w (Vec.cen (a + 1) (𝔬.M v) z.1) * An.ref R w' (Vec.cen (b + 1) (𝔬.M v) z.2))
        (fun z => (Vec.cen (a + 1) (𝔬.M v) z.1).det * (Vec.cen (b + 1) (𝔬.M v) z.2).det) := by
  rcases hκ with rfl | rfl
  · exact core_unit 𝔬 j z2 r sm sm' wt wt'
  · obtain ⟨u, hu⟩ := unit_swap 𝔬 j a b d d' sm sm'
    obtain ⟨m, c, e⟩ := core_unit (w := w) (w' := w') 𝔬 j z2 r sm sm' wt wt'
    refine ⟨m, Units.map (Int.castRingHom (𝕆 R)).toMonoidHom u * c, ?_⟩
    rw [hu, map_zsmul, map_zsmul, e, Units.val_mul, mul_smul]
    exact (Int.cast_smul_eq_zsmul (𝕆 R) (u : ℤ) _).symm

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
