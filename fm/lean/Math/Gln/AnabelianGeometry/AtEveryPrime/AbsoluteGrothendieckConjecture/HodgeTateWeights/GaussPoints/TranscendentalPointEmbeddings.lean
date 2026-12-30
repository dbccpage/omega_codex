import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.TranscendentalPointEmbeddings
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X}

theorem dep_emb_atEveryPrime (T : R.Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n)
    (y : G.CC) (hy : y ∉ G.C') :
    ∃ io : Fin (Module.finrank (RatFunc (Qb p)) (T.M V)) → (T.KK →+* G.CC),
      (∀ m, OvQ G (io m) ∧ io m T.x = y) ∧ ∀ m m', (∀ z ∈ T.M V, io m z = io m' z) → m = m' := by
  classical
  obtain ⟨hfd, hgal, -⟩ := R.r_Gal_atEveryPrime p X A T V hV
  let ψ : Qb p →+* G.CC := G.io.comp (algebraMap (Qb p) ℂ_[p])
  letI : Algebra (Qb p) G.CC := ψ.toAlgebra
  have htr : Transcendental (Qb p) y := by
    rintro ⟨q, hq0, hq⟩
    refine hy (TowerFormsPoints.PT.pt_mem_of_alg G.C' G.C'_alg ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hq0,
      fun k => ?_, ?_⟩)
    · rw [coeff_map]
      exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
    · rw [eval_map]
      exact hq
  have hinj : Function.Injective (Polynomial.aeval (R := Qb p) y) := transcendental_iff_injective.mp htr
  let φ : RatFunc (Qb p) →ₐ[Qb p] G.CC :=
    RatFunc.liftAlgHom (Polynomial.aeval y) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  have hφX : φ RatFunc.X = y := by
    rw [← RatFunc.algebraMap_X, ← div_one (algebraMap (Qb p)[X] (RatFunc (Qb p)) Polynomial.X),
      ← map_one (algebraMap (Qb p)[X] (RatFunc (Qb p))), RatFunc.liftAlgHom_apply_div, map_one, div_one, aeval_X]
  letI : Algebra (RatFunc (Qb p)) G.CC := φ.toRingHom.toAlgebra
  have hcard := AlgHom.card (F := RatFunc (Qb p)) (E := T.M V) G.CC
  let e : Fin (Module.finrank (RatFunc (Qb p)) (T.M V)) ≃ (T.M V →ₐ[RatFunc (Qb p)] G.CC) :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ ε : T.M V →ₐ[RatFunc (Qb p)] G.CC, ∃ j : T.KK →+* G.CC, ∀ z : T.M V, j z = ε z := fun ε => by
    letI : Algebra (T.M V) G.CC := ε.toRingHom.toAlgebra
    let j : T.KK →ₐ[T.M V] G.CC := IsAlgClosed.lift
    exact ⟨j.toRingHom, fun z => j.commutes z⟩
  choose J hJ using hex
  refine ⟨fun m => J (e m), fun m => ⟨fun s => ?_, ?_⟩, fun m m' h => e.injective (AlgHom.ext fun z => ?_)⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
    have h1 := hJ (e m) (algebraMap (RatFunc (Qb p)) (T.M V) (algebraMap (Qb p) (RatFunc (Qb p)) s))
    refine h1.trans (((e m).commutes _).trans ?_)
    exact φ.commutes s
  · have h1 := hJ (e m) (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
    refine h1.trans (((e m).commutes _).trans ?_)
    exact hφX
  · rw [← hJ, ← hJ]
    exact h z z.2

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
