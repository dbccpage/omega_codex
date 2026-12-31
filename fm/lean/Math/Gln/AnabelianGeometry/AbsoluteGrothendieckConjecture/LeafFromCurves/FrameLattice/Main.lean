import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FrameLattice.LatticeSpan

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

theorem latticeStatement_holds (p : ℕ) [Fact p.Prime] : LatticeStatement p := by
  intro K _ _ _ _ _ E _ _ _ _ _ T h g b G Gi f fi hb hN hFr
  have hGi0 : Gi 0 = 1 := by
    have := hN.2.1 0
    rwa [hN.1, Matrix.one_mul] at this
  obtain ⟨F, rfl⟩ := exists_map_inc_of_integral_matrix f (by have := (hFr.2.1 0).1; rwa [hGi0, Matrix.one_mul] at this)
  set LL := Submodule.span K (Set.range b) with hLL
  have hspan : Submodule.span K (Set.range (thetaColumns T F)) = LL := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact thetaColumns_mem_of_frame T LL G Gi F fi hN hFr l
    · intro u hu
      obtain ⟨c, hc0, hc⟩ := exists_ne_zero_norm_mul_le_one u
      choose y hy using fun m : Fin h => T.th_onto (c * u m) (hc m)
      have hyN : T.MemThetaFiltration LL 1 y := by
        intro n hn
        obtain rfl : n = 0 := by omega
        have : (fun l : Fin h => T.thetaFrobeniusIterate 0 (y l)) = c • u := by
          funext l; simp [Tilt.thetaFrobeniusIterate, hy]
        rw [this]; exact LL.smul_mem c hu
      obtain ⟨z, hz⟩ := exists_sharp_eps_sub_one_mul_theta_eq_theta_mulVec T LL G Gi F fi hN hFr 1 y hyN
      have hs : T.sharp (T.eps 1 : E) - 1 ≠ 0 := sub_ne_zero.mpr T.eps_one
      have hmem : (fun m : Fin h => T.th ((F.mulVec z) m)) ∈
          Submodule.span K (Set.range (thetaColumns T F)) :=
        Submodule.span_le_restrictScalars (unitBallValuationSubring₃ K) K _ (theta_mulVec_mem_span_thetaColumns T F z)
      have heq : u = ((T.sharp (T.eps 1 : E) - 1) * c)⁻¹ •
          (fun m : Fin h => T.th ((F.mulVec z) m)) := by
        funext m
        rw [Pi.smul_apply, smul_eq_mul, ← hz m, hy m]
        field_simp
      rw [heq]
      exact Submodule.smul_mem _ _ hmem
  have hg : Module.finrank K (Submodule.span K (Set.range (thetaColumns T F))) = g := by
    rw [hspan]; simpa using finrank_span_eq_card hb
  obtain ⟨v, hvli, hvK, hvO⟩ := exists_basis_span_eq_integralSpan_eq (thetaColumns T F) hg
  have hvmem : ∀ i : Fin g, v i ∈ Submodule.span (unitBallValuationSubring₃ K) (Set.range (thetaColumns T F)) := by
    intro i; rw [← hvO]; exact Submodule.subset_span ⟨i, rfl⟩
  choose z hz using fun i : Fin g => exists_theta_mulVec_of_mem_span_thetaColumns T F (hvmem i)
  have hOsp : ∀ w : Fin h → K, w ∈ Submodule.span (unitBallValuationSubring₃ K) (Set.range (thetaColumns T F)) → Osp v w := by
    intro w hw
    rw [← hvO, mem_span_unitBallValuationSubring_iff] at hw
    obtain ⟨o, ho, hw⟩ := hw
    exact ⟨o, ho, hw⟩
  obtain ⟨Q, hQ⟩ := frob_F F fi hFr.1 hFr.2.2
  have hx : (fun (i : Fin g) (l : Fin h) => T.th ((F.mulVec (z i)) l)) = v := by
    funext i; exact (hz i).symm
  refine ⟨fun i : Fin g => F.mulVec (z i), ?_, ?_, ?_, ?_⟩
  · beta_reduce; rw [hx]; exact hvli
  · beta_reduce; rw [hx, hvK, hspan]
  · intro i n
    beta_reduce; rw [hx]
    obtain ⟨z', hz'⟩ := exists_frobenius_iterate_mulVec_eq F Q hQ n (z i)
    have : (fun l : Fin h => T.thetaFrobeniusIterate n ((F.mulVec (z i)) l)) = fun m : Fin h => T.th ((F.mulVec z') m) := by
      funext l; simp only [Tilt.thetaFrobeniusIterate, hz']
    rw [this]; exact hOsp _ (theta_mulVec_mem_span_thetaColumns T F z')
  · beta_reduce; rw [hx]
    intro j y hy
    rw [hvK, hspan] at hy
    obtain ⟨z', hz'⟩ := exists_sharp_eps_sub_one_mul_theta_eq_theta_mulVec T LL G Gi F fi hN hFr j y hy
    have : (fun l : Fin h => (T.sharp (T.eps j : E) - 1) * T.th (y l)) =
        fun m : Fin h => T.th ((F.mulVec z') m) := funext hz'
    rw [this]; exact hOsp _ (theta_mulVec_mem_span_thetaColumns T F z')

end

end AbsoluteGrothendieck.TiltCurvesLeaf
