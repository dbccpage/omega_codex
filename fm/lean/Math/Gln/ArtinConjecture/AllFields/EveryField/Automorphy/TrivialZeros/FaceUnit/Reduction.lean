import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Theta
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
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K} {C : EF.Companions₂.CompleteFieldOverPadicComplex p}

theorem continues_of_core [Algebra (Z2 p) R] (𝔬 : FieldChoices 𝔨 𝔫) (j : Witt p →+* R) (z2 : ∀ z : Z2 p, algebraMap _ R z = j (algebraMap _ _ z))
    {x : An.BanachAlgebraPoint p R C} (hj : ∀ y, x.baseRingHom₂ (j y) = algebraMap ℂ_[p] x.A (y : ℂ_[p])) (r : EF.Companions₂.Retr 𝒯 X T) {w : Fin (a + 1) → ℤ} {w' : Fin (b + 1) → ℤ}
    (anti : StrictAnti (Fin.append w w')) {B : ℤ} (hb : ∀ i, 1 ≤ w' i + B) {ω ω' Θ Θ' f f'}
    (h : 𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R w) ω Θ x f) (h' : 𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R w') ω' Θ' x f')
    {κ : 𝔸 R (wildLev D.K).H} (m : An.Two.Maps 𝒯.an.E R 𝒯.an.d) (c : (𝕆 R)ˣ)
    (core : letI := j.toAlgebra; Iwasawa.push _ r.φ (glob (wildLev D.K) T κ) = c.1 • 𝒯.an.atInf m (EF.Op.kappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.an.S R)
      (fun z => An.ref R w (Vec.cen (a + 1) (𝔬.M v) z.1) * An.ref R w' (Vec.cen (b + 1) (𝔬.M v) z.2))
      (fun z => (Vec.cen (a + 1) (𝔬.M v) z.1).det * (Vec.cen (b + 1) (𝔬.M v) z.2).det)) :
    ∃ e : (𝕆 R)ˣ, 𝒯.an.Continues (𝔬.M v) 𝔨.s B (An.ref R (Fin.append w w')) (ω * ω')
      (Iwasawa.push _ r.φ (glob (wildLev D.K) T κ) * Θ * Θ') x (x.ι e.1 • (f * f')) := by
  let _ := j.toAlgebra
  have : EF.Op.Agree p R := ⟨fun y y' e => (z2 y).trans (congrArg j (EF.Op.WittRing.agree.out y y' e))⟩
  have root := letI := 𝔬.alg; EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X v
  have hm := h.mul 𝔨.Q root hj h' anti hb m
  have hs := hm.smul m 1 c.1
  refine ⟨c, ?_⟩
  rw [core]
  convert hs using 1
  · rw [map_one, map_one, one_mul, smul_mul_assoc, smul_mul_assoc]
  · funext χ
    have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
    rw [show ev (x.ι.comp (𝕆.of R)) (1 : 𝕀 R 𝒯.an.G) χ = 1 by simpa using ev_algebraMap (p := p) (x.ι.comp (𝕆.of R)) 1 χ]
    simp [smul_eq_mul]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
