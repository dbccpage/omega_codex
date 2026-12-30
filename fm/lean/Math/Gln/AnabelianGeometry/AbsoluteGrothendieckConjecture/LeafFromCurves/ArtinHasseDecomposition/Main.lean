import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.Decomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.GhostCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.WittThetaOfTeichmullerSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.RootsOfUnityLimit

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries Filter AbsoluteGrothendieck.GaussFields.H1

theorem artinHasseCoeffIntegrality_holds (p : ℕ) [hp : Fact p.Prime] : ConsequenceOfArtinHasseIntegrality p := by
  intro hAH K _ _ _ _ _ E _ _ _ _ _ T h g v hv hBig c n hn hspan hlow hint
  have hAH' := hAH K T.norm_p
  have hdec : ∀ l : Fin h, ∃ y : ℕ → K, (∀ m : ℕ, ‖y m‖ ≤ 1) ∧ ∀ N : ℕ,
      coeff N (c l) = ∑ m ∈ Finset.range N, coeff N (b5_L p (y (m + 1)) (m + 1)) :=
    fun l => b5_dec hAH' (c l)
      (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hlow 0 (by omega) l) (hint l)
  choose y hy1 hy2 using hdec
  have hat : ∀ (l : Fin h) (i : ℕ), (p : K) ^ i * coeff (n * p ^ i) (c l) =
      ∑ k ∈ Finset.range (i + 1), (p : K) ^ k * y l (n * p ^ k) ^ (p ^ (i - k)) :=
    fun l i => b5_at (y l) (c l) n hn (fun m hm => hlow m hm l) (hy2 l) i
  have hroot : ∀ (k : ℕ) (l : Fin h), ∃ z : ultrametricClosedUnitBallSubring E,
      T.sharp (z : E) ^ (p ^ k) = y l (n * p ^ k) := by
    intro k l
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (y l (n * p ^ k)) (pow_pos hp.out.pos k)
    obtain ⟨z, hz⟩ := T.sharp_surj w
    have hw1 : ‖w‖ ≤ 1 := by
      have h1 : ‖w‖ ^ (p ^ k) ≤ 1 := by rw [← norm_pow, hw]; exact hy1 l _
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 h1
    refine ⟨⟨z, by rw [mem_closedUnitBallSubring_iff_norm_le_one, ← T.sharp_norm, hz]; exact hw1⟩, ?_⟩
    show T.sharp z ^ (p ^ k) = _
    rw [hz, hw]
  choose z hz using hroot
  apply mem_integralSpan_of_tendsto_norm_one v hv _ (hspan n) (fun j : ℕ => T.sharp (T.eps (j + 1) : E) - 1)
    ((tendsto_add_atTop_iff_nat 1).2 (b5_eps_tendsto T))
  intro j
  set x : Fin h → WittVectorUnitBall p E := fun l =>
    ∑ k ∈ Finset.range (j + 1), WittVector.teichmuller p (z k l) * thetaKernelGeneratorProd T k with hxdef
  have hx : ∀ i : ℕ, i < j + 1 → ∀ l : Fin h, T.thetaFrobeniusIterate i (x l) = (p : K) ^ i * coeff (n * p ^ i) (c l) := by
    intro i hi l
    rw [hxdef, tilt_thetaN_sum_teichmuller_mul_xiProd T (fun k => z k l) (j + 1) i hi, hat l i]
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show p ^ i = p ^ k * p ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hki], pow_mul, hz k l]
  have hN : T.MemThetaFiltration (Submodule.span K (Set.range v)) (j + 1) x := by
    intro i hi
    have e : (fun l : Fin h => T.thetaFrobeniusIterate i (x l)) =
        (p : K) ^ i • (fun l : Fin h => coeff (n * p ^ i) (c l)) := by
      ext l
      rw [hx i hi l, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (hspan _)
  have hB := hBig (j + 1) x hN
  have hth : ∀ l : Fin h, T.th (x l) = coeff n (c l) := by
    intro l
    have h0 := hx 0 (by omega) l
    simp only [pow_zero, mul_one, one_mul] at h0
    exact h0
  have e : (fun l : Fin h => (T.sharp (T.eps (j + 1) : E) - 1) * T.th (x l)) =
      fun l : Fin h => (T.sharp (T.eps (j + 1) : E) - 1) * coeff n (c l) :=
    funext fun l => by rw [hth l]
  rw [e] at hB
  exact hB

end AbsoluteGrothendieck.TiltCurvesLeaf
