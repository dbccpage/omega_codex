import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
theorem zeros_lemma_holds : InfiniteZerosVanishing := by
  intro p _ X hp t B ht hB
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 t ht
  refine ⟨?_, hB.infinite_compl.mono fun z hz => ?_, fun V v s hs => smul_mem_PP_of_mem_Fx_insert_Cs hs v⟩
  · rintro b ⟨n, a, G, h⟩ hi
    funext V
    refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => ?_
    have m : ∀ W : X.PP t Bᶜ, ∀ i ∈ Finset.univ, X.c (l (a i)) * G i ∈ W.1 := fun W i _ => mul_mem (c_mem_valuationSubring W.2.1 _) ((h W).1 i)
    have e : ∀ W : X.PP t Bᶜ, l (b W) = X.ev W (∑ i, X.c (l (a i)) * G i) := fun W => by
      rw [(h W).2, map_sum, place_ev_sum W.2.1 _ _ (m W)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [place_ev_c_mul W.2.1 _ ((h W).1 i), PadicComplex.coe_eq, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    by_cases z : ∑ i, X.c (l (a i)) * G i = 0
    · rw [e, z, place_ev_zero V.2.1]
    · refine (hi ((fin _ z).subset ?_)).elim
      rintro _ ⟨W, w, rfl⟩ k
      exact ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (k W.1 ⟨W.2.1, W.2.2.1, rfl⟩)).2 (by rw [← e, w, map_zero])
  · obtain ⟨V, v⟩ := (ne z).1
    exact ⟨⟨V, PP_mono (Set.singleton_subset_iff.2 hz) v⟩, trivial, v.2.2⟩
end ProPGrothendieck.HyperbolicCurves
