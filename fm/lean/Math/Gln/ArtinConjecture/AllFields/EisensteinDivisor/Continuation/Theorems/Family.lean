import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Existence
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Lemmas
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

namespace Spot
variable (H : Imports F Th n) {σ : Spot Th S j}
include H

theorem nonempty_family {S₀ : F.Lev} (le : S₀ ≤ S) (ready : Ready (n + 1) b S₀) {𝒜 : Base O (n + 1) b S₀} {ζ : 𝒜.A →+* ResidueField σ.B}
    (sends : 𝒜.Sends ζ (σ.δ.map (residue _))) (spans : (𝒜.P.map ζ).Spans) {v : F.Prime} (wild : Wild v)
    (indep : (𝒜.P.map ζ).Indep v) : Nonempty (σ.Family b) :=
  FamilyConstruction.nonempty H le ready.base ready.std sends spans indep

theorem Seed.exists_up (e : σ.Seed) (le : S ≤ T) (deep : T.IsDeep) (large : T.Large)
    (sep : ∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (frob w)) :
    ∃ (σ' : Spot Th T j) (e' : σ'.Seed), Nonempty (e.Up e') :=
  LevelRaising₂.exists_up ⟨H.one, H.two, σ.large, large, le⟩ e deep sep

variable {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed}

theorem Seed.Up.onto (U : e.Up e') : Function.Surjective U.onX ∧ e'.𝔪.map U.onX = e.𝔪 ∧ e'.𝔢 ≤ e.𝔢.comap U.onΛ :=
  LevelRaising₂.onto U ⟨H.one, H.two, σ.large, σ'.large, U.le⟩

theorem Seed.Up.map_u (U : e.Up e') (i) (a : S.U₀) : U.onX (e'.φ (σ'.u i (U.unit a))) = e.φ (σ.u i a) :=
  LevelRaising₂.map_u U i a

theorem Seed.Up.good (U : e.Up e') {𝔤 : Ideal σ.Λ} (h : σ.eis.Good 𝔤) :
    σ'.eis.Good (𝔤.comap U.onΛ) ∧ ∀ a, σ.eis.dL a ∉ 𝔤 → U.onΛ (σ'.eis.dL (U.unit a)) ∉ 𝔤 :=
  have W : LevelRaising₂.Two Th S T := ⟨H.one, H.two, σ.large, σ'.large, U.le⟩
  LevelRaising₂.good_of_span U W (LevelRaising₂.span_L U W).1 (LevelRaising₂.span_L U W).2 h

namespace Family
variable (fam : σ.Family b)

theorem exists_up (U : e.Up e') : ∃ (fam' : σ'.Family b) (h : fam'.A →+* fam.A), IsLocalHom h ∧ fam'.P.map h = fam.P ∧
    (∀ μ, U.onΛ (fam'.f μ) = fam.f (mapCoeff _ h (push _ (Fld.Lev.lower U.le) μ))) ∧
    ∀ y : Point σ.Λ, (p : σ.Λ) ∈ y.ker → fam'.corank (y.comap U.onΛ) = fam.corank y ∧
      ∀ Z, fam.VersalAt T y Z → fam'.VersalAt T (y.comap U.onΛ) Z :=
  FamilyConstruction.exists_up H fam U

theorem coord : IsCoord (Matrix.vecCons (p : σ.Λ) fun i => fam.f (algebraMap _ _ (fam.P.t i))) :=
  PlainPoints.coord fam H.one

variable {y : Point σ.Λ} [IsAlgClosed y.k] (hp : (p : σ.Λ) ∈ y.ker) (ht : ∀ i, fam.f (algebraMap _ _ (fam.P.t i)) ∉ y.ker)
include hp ht

theorem plain {F' : Fld E} (le : F' ≤ F) :
    Plain (F := F') ((fam.M.base (y.comap fam.f).k).comp (Fld.res le).toMonoidHom) :=
  PlainPoints.plain fam y.f ht le

theorem exists_larger_level_versalAt (free : ∀ v, ∀ i < j.succ, ¬ σ.coll v i ≤ y.ker.comap σ.π) : BaseChange₃.HoldsAtLargerLevel S fun T _ => T.IsDeep ∧ T.Large ∧
    (∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (frob w)) ∧ fam.VersalAt T y ∅ :=
  PlainPoints.exists_larger_level_versalAt_plain fam hp ht free

end Family
end Spot

end ArtinAllFields.EisensteinContinuation₃
