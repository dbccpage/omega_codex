import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussDecompositionGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerGaloisGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem ringAut_embedding_mem_range_of_fixes_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) (z : T.KK) : σ (io z) ∈ io.range := by
  have hn := normal_tower_over_fixedField₃_atEveryPrime T V
  set P0 := minpoly (T.M V) z
  have hP0 : P0 ≠ 0 := minpoly.ne_zero (hn.isIntegral z)
  set P1 := P0.map (algebraMap (T.M V) T.KK)
  have hsp : P1.Splits := hn.splits z
  have hP1 : P1 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (T.M V) T.KK).injective).mpr hP0
  refine hsp.mem_range_of_isRoot hP1 ?_
  set Q := P1.map io
  have hQσ : Q.map (σ : G.CC →+* G.CC) = Q := by
    show ((P0.map (algebraMap (T.M V) T.KK)).map io).map (σ : G.CC →+* G.CC) =
      (P0.map (algebraMap (T.M V) T.KK)).map io
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => hσ c
  have hQ : Q.eval (io z) = 0 := by
    rw [eval_map, Polynomial.eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]
  show Q.eval ((σ : G.CC →+* G.CC) (io z)) = 0
  rw [← hQσ, eval_map, Polynomial.eval₂_at_apply, hQ, map_zero]

theorem exists_semilinear_decomposition_action_key_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) : ∃ d, d ∈ T.D ⊓ V ∧ ∀ z, σ (io z) = io (T.a d z) := by
  have hr := ringAut_embedding_mem_range_of_fixes_atEveryPrime T V G io σ hσ
  choose f hf using hr
  have inj := io.injective
  let g : T.KK →ₐ[T.M V] T.KK :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun c => inj (by rw [hf]; exact hσ c) }
  have : Algebra.IsAlgebraic (T.M V) T.KK := (normal_tower_over_fixedField₃_atEveryPrime T V).toIsAlgebraic
  let γ := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  obtain ⟨d, ⟨hd, hγ⟩, -⟩ := existsUnique_mem_inf_eq_towerAlgEquiv_atEveryPrime T V hV γ
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hγ z, ← hf z]
  rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
