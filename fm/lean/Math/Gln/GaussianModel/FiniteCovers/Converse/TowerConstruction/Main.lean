import Gln.GaussianModel.FiniteCovers.Converse.NumberFieldTower
import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.GenusBound
import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.InfinitePlace
import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.SaturatedRealisation
import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.Tower
import Gln.GaussianModel.FiniteCovers.Entropy.Existence

namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.Motives Converse
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) {ι : QuaternionForms.WeilReal →ₜ* Z}

theorem exists_scene (i : IsInfinite S.E.toCover ι) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Scene L' Z),
    P.ι = ι.comp toWeil ∧ P.cls = S.T.cls ∧ P.T.galois = S.T.galois ∧ P.T.cls = S.T.cls ∧ P.T.inertia = S.T.inertia := by
  have := S.ground.large
  have := S.ground.readings
  obtain ⟨L', _, _, _, _, ⟨R⟩⟩ := Build.exists_saturated S.E.toCover
  have := Crossings.arith (GaloisCurveConstruction.arithmetic R)
  obtain ⟨θ, H⟩ := Build.exists_chooses R.curve (S.spread.ord_eq R)
  obtain ⟨G, off⟩ := Entropy.exists_gauss R.ext (fun _ _ _ => R.const) (Set.countable_iUnion fun w => (R.curve.factor w).countable)
  obtain ⟨gauss, _, _, _, lie, cont, e⟩ := Build.exists_gauss i
  exact ⟨L', _, _, _, {
    toLocal := Build.whole i, c := R.curve, arithmetic := GaloisCurveConstruction.arithmetic R, D := _, ord_eq := H.ord_eq, T := H.tower, G, off, gauss
    curve q lie := (H.exists_curve q lie).imp fun _ ⟨sharp, K, energy, sites, frob, good⟩ =>
      ⟨sharp, K, energy, sites, congrFun frob, fun p h => (good p).2 (Build.ae_unramified R lie h)⟩
    noDiffusion := Build.noDiffusion i R
    crossings := Build.crossings_le (SlidingFunctions.Curves.matches_galois S.spread S.E R)
    periods := .of_forall fun _ => Build.periods i R gauss
    support := Build.support i R gauss lie cont e
    regular := Build.ae_regular R.curve }, rfl, rfl, rfl, rfl, rfl⟩

end FiniteCoverTheory.Stage
