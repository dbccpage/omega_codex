import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open Polynomial
noncomputable section

theorem normal_of_finite_orbits {K L G : Type} [Field K] [Field L] [Algebra K L] [Group G] (ρ : G →* RingAut L)
    (hfin : ∀ z : L, (Set.range fun g => ρ g z).Finite)
    (hfix : ∀ z : L, (∀ g, ρ g z = z) → z ∈ Set.range (algebraMap K L)) : Normal K L := by
  classical
  have key : ∀ z : L, IsIntegral K z ∧ Splits ((minpoly K z).map (algebraMap K L)) := by
    intro z
    set S := (hfin z).toFinset with hS
    set P : L[X] := ∏ y ∈ S, (X - C y) with hP
    have memS : ∀ y, y ∈ S ↔ ∃ g, ρ g z = y := fun y => by
      rw [hS, Set.Finite.mem_toFinset, Set.mem_range]
    have hmem : ∀ g h : G, ρ g (ρ h z) ∈ S := fun g h =>
      (memS _).mpr ⟨g * h, by rw [map_mul]; rfl⟩
    have hzS : z ∈ S := (memS _).mpr ⟨1, by rw [map_one]; rfl⟩
    have hPmap : ∀ g : G, P.map (ρ g : L →+* L) = P := by
      intro g
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_nbij (fun y => ρ g y) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨h, rfl⟩ := (memS y).mp (Finset.mem_coe.mp hy)
        exact Finset.mem_coe.mpr (hmem g h)
      · intro y _ y' _ e
        exact (ρ g).injective e
      · intro y hy
        obtain ⟨h, rfl⟩ := (memS y).mp (Finset.mem_coe.mp hy)
        refine ⟨ρ (g⁻¹ * h) z, Finset.mem_coe.mpr ((memS _).mpr ⟨g⁻¹ * h, rfl⟩), ?_⟩
        show ρ g (ρ (g⁻¹ * h) z) = ρ h z
        rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      · intro y _; rfl
    have hcoef : ∀ n, P.coeff n ∈ Set.range (algebraMap K L) := by
      intro n
      refine hfix _ fun g => ?_
      have := congrArg (fun q => q.coeff n) (hPmap g)
      simpa only [Polynomial.coeff_map, RingEquiv.coe_toRingHom] using this
    have hmon : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic
      ((lifts_iff_coeff_lifts P).mpr hcoef) hmon
    have hPz : P.eval z = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero hzS (by simp)
    have hQz : aeval z Q = 0 := by rw [aeval_def, eval₂_eq_eval_map, hQ, hPz]
    have hint : IsIntegral K z := ⟨Q, hQm, by rwa [aeval_def] at hQz⟩
    refine ⟨hint, ?_⟩
    have hdvd : (minpoly K z).map (algebraMap K L) ∣ P := by
      rw [← hQ]
      exact Polynomial.map_dvd _ (minpoly.dvd K z hQz)
    have hsp : Splits P := Splits.prod fun y _ => Splits.X_sub_C y
    exact hsp.of_dvd hmon.ne_zero hdvd
  have : Algebra.IsIntegral K L := ⟨fun z => (key z).1⟩
  exact ⟨fun z => (key z).2⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
