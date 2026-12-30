import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.GenericMatrixRank

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Classical

theorem isStableRankSetting_generic_and_fibres (p g al : ℕ) (M : FilteredFunctionFieldFamily) (hM : ModXAx p g M) (hal : 1 ≤ al) :
    IsStableRankSetting M.k1 M.N p al {M.c1} ∧ ∀ o, IsStableRankSetting M.k (M.L o) p al {M.c o} := by
  obtain ⟨hp, hkc, hkp, -, hL, hFp, -, -, -, -, -, -, hk1c, -, hNff, -⟩ := hM
  haveI : CharP M.F p := hFp
  haveI : CharP M.N p := charP_of_injective_ringHom M.io.injective p
  haveI : CharP M.k1 p := RingHom.charP M.k1.subtype Subtype.val_injective p
  exact ⟨⟨hk1c, hp, inferInstance, hal, hNff, Set.finite_singleton _, Set.singleton_nonempty _⟩,
    fun o => ⟨hkc, hp, hkp, hal, (hL o).1, Set.finite_singleton _, Set.singleton_nonempty _⟩⟩

theorem eventually_rank_eq_rank_at (hG5 : RankEqTwistedProductRank) (hAp2 : LeastPoleElementsGenerate) (hMap : SemilinearMatrixMapRingHom) (hTab : MinimalPoleBasisSpecializes)
    (hSp2 : MatrixRankSpecialization) (p g al : ℕ) (M : FilteredFunctionFieldFamily) (hM : ModXAx p g M) (hal : 1 ≤ al) (hq : 2 < p ^ al)
    (m : ℕ) (hm : 1 ≤ m) (t : M.AA) (y : Fin m → M.AA) (n : Fin m → ℤ) (ht : PoleEx M.c1 m (M.cL t))
    (hy : IsLeastPoleOrderInClass M.c1 m (fun i => M.cL (y i)) n) (Z : M.AA) (h : ℕ) (hZ : PoleEx M.c1 h (M.cL Z)) :
    ∃ r : ℕ, IsFunctionStableRank M.c1 (p ^ al) (M.cL Z) r ∧ ∀ᶠ o in M.AF, IsFunctionStableRank (M.c o) (p ^ al) (evalDefinableFunction M o Z) r := by
  have hio : ∀ x : M.F, M.io x ∈ M.k1 := hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hNg : IsGenus M.k1 M.N (g : ℤ) := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLg : ∀ o, IsGenus M.k (M.L o) (g : ℤ) := fun o => (hM.2.2.2.2.1 o).2
  have hpole := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hDN, hDo⟩ := isStableRankSetting_generic_and_fibres p g al M hM hal
  obtain ⟨hTo, hTexp⟩ := (hTab p g M hM m hm).2 t y n ht hy
  choose P hPN hPo using fun i' => hTexp (Z * y i' ^ (p ^ al))
  set Mat := frobeniusTwistedProduct (semilinearMulMatrix (poleOrderStepBound h n) m n ((h : ℤ) + 1) (p ^ al) P) (p ^ al)
  refine ⟨(Mat.map (definableConstantsHom M hio)).rank, ?_, ?_⟩
  · refine rank_eq_twistedProduct_rank_map hG5 hAp2 hMap (definableConstantsHom M hio) p al g M.c1 hDN hq hNg m hm (M.cL t) ht
      (fun i => M.cL (y i)) n hy (M.cL Z) h hZ P fun i' => ?_
    rw [definableConstantsHom_alg, ← map_pow, ← map_mul, hPN i']
  · have hall : ∀ᶠ o in M.AF, ∀ i', evalDefinableFunction M o (Z * y i' ^ (p ^ al)) = ∑ i'', (P i' i'').eval₂
        ((algebraMap M.k (M.L o)).comp (evalDefinableValue M o)) (evalDefinableFunction M o t) * evalDefinableFunction M o (y i'') :=
      Filter.eventually_all.2 hPo
    filter_upwards [hTo, hall, hpole Z h hZ, rank_eq_rank_map_definableConstantsHom hSp2 p g M hM Mat] with o ho1 ho2 ho3 ho4
    have := rank_eq_twistedProduct_rank_map hG5 hAp2 hMap (evalDefinableValue M o) p al g (M.c o) (hDo o) hq (hLg o) m hm (evalDefinableFunction M o t)
      ho1.1 (fun i => evalDefinableFunction M o (y i)) n ho1.2 (evalDefinableFunction M o Z) h ho3 P fun i' => by
        rw [← map_pow, ← map_mul, ho2 i']
    rw [ho4] at this
    exact this

end HR
end G
end PadicSections
