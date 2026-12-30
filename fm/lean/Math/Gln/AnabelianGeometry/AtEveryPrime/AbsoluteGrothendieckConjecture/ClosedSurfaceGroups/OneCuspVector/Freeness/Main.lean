import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Determinant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.GramEntries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Nondegeneracy
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Projection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Rank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GlobalEigensections


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section

theorem oneCuspVector_freeness_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : horizontalCyclesFreeAtEveryPrime p := by
  classical
  intro h R D
  obtain ⟨CE, n1, XX, hXX, hxX, hlg⟩ := D.lg
  obtain ⟨xb, wb, hB⟩ := D.eb
  obtain ⟨n2, hfar⟩ := eventually_expConvergenceRadius_le_of_not_equiv_atEveryPrime D.toPBAtEveryPrime (insert 0 (insert D.x (XX ∪ Finset.univ.image xb)))
  refine ⟨CE * CE, max n1 n2, fun n hn => ?_⟩
  obtain ⟨N, w, xs, hw, -, hf⟩ := hlg n ((le_max_left _ _).trans hn)
  choose f hfA hf1 hf2 using hf
  replace hfar := hfar n ((le_max_right _ _).trans hn)
  set W := insert 0 (insert D.x (XX ∪ Finset.univ.image xb)) with hW
  have m0 : (0 : D.K) ∈ W := by simp [hW]
  have mx : D.x ∈ W := by simp [hW]
  have ms : ∀ j, xs j ∈ W := fun j => by simp [hW, (hw j).1]
  have mb : ∀ i, xb i ∈ W := fun i => by simp [hW]
  have hwE : ∀ j, w j ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) False := fun j =>
    ⟨fun r => (fr_mem_atEveryPrime _ _ _).2 ((hw j).2.1 r), (hw j).2.2, False.elim⟩
  have hx : ∀ j, Eqv D.β D.x (xs j) → xs j = D.x := fun j => hxX _ (hw j).1
  have hres : ∀ y ∈ W, ∀ c, ∀ v ∈ eigensectionSubmoduleAtEveryPrime D n y c, (fun r => restrictYZero (v r)) ∈ Eig D.β (D.T.map restrictYZero) y :=
    fun y hy c v hv => fr_hol_atEveryPrime D.toPBAtEveryPrime hB (fun i => hfar y hy _ (mb i))
      (fun r => D.holomorphic_restrictYZero_of_levelRing ((fr_mem_atEveryPrime _ _ _).1 (hv.1 r))) (fr_res_eig hv.2.1)
  have hd0 : ∀ y ∈ W, ¬ Eqv D.β 0 y → ∀ v ∈ eigensectionSubmoduleAtEveryPrime D n y False, D.d v = 0 := fun y hy h0 v hv =>
    eq_zero_of_euler_equation_of_radius_le_atEveryPrime D.toPBAtEveryPrime y (by simpa using hfar y hy 0 m0 h0) ((fr_mem_atEveryPrime _ _ _).1 (d_mem_frA_atEveryPrime D hv.1)) (Ep_d_of_eigP_atEveryPrime D hv.2.1)
  obtain ⟨k, e, h1, h2, h3⟩ := exists_basis_eigensections_atEveryPrime D n D.x True
  have h4 := linearIndependent_res0_basis_atEveryPrime D h1 h2 h3
  have h5 : ∀ i, (fun r => restrictYZero (e i r)) ∈ D.Kx := fun i => Submodule.subset_span
    ⟨((hB.2.2.2.2 _).2.1 _).1 (hres _ mx _ _ (h1 i)), by rw [dd_res0_eq_res0_d_atEveryPrime, (h1 i).2.2 trivial, map_zero]⟩
  have hk := eigensection_cycles_rank_eq_atEveryPrime D h5 h2 h4 fun u hu hd => exists_cycle_res0_eq_atEveryPrime D hB
    (fun u hu => exists_eigensection_res0_eq_atEveryPrime D hB hwE (fun j => hres _ (ms j) _ _ (hwE j)) hx hf1 hu) (hd0 _ mx) hu hd
  subst hk
  choose g hg using fun i k => gram_exists_bP_eq_X_mul_C_atEveryPrime D (h1 i) (h1 k)
  have hp : ∀ η : Fin R → IteratedPowerSeries D.K, (∀ r, D.A n ⊤ (η r)) → D.d η = 0 →
      ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
        (∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
        ∀ r, (∑ k, μ k • e k) r =
          ∑ k, η k * ∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), f k j * w j r := by
    intro η hη hd
    have e1 : (PowerSeries.X : IteratedPowerSeries D.K) • η = ∑ j, (∑ k, η k * f k j) • w j := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← hf1]
      simp [mul_comm]
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ := exists_projection_onto_class_atEveryPrime D hwE (fun j j' => hXX _ (hw j).1 _ (hw j').1) hx
      (fun j h0 => hd0 _ (ms j) h0 _ (hwE j))
      (fun j hj v hv κ hκ => eq_zero_of_euler_equation_of_radius_le_atEveryPrime D.toPBAtEveryPrime _
        (hfar _ mx _ (ms j) fun h0 => hj (hx j (fr_eqv_symm_atEveryPrime D.toPBAtEveryPrime h0)))
        ((fr_mem_atEveryPrime _ _ _).1 (bP_mem_frA_atEveryPrime D hv.1 hκ.1)) (Ep_bP_of_mem_eigensections_atEveryPrime D hv hκ)) h1 h2 (φ := fun j => ∑ k, η k * f k j)
      (fun j => sum_mem fun k _ => mul_mem ((fr_mem_atEveryPrime _ _ _).2 (hη k)) ((fr_mem_atEveryPrime _ _ _).2 (hfA k j)))
      (by rw [← e1]; unfold PDcAtEveryPrime.d at hd ⊢; rw [fr_d_smul, hd, mul_zero])
    refine ⟨μ, fun k => (fr_mem_atEveryPrime _ _ _).1 (hμ1 k), by rw [e1]; exact hμ2, fun r => ?_⟩
    rw [hμ3]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcE : D.cu ∈ eigensectionSubmoduleAtEveryPrime D n 0 True := ⟨fun r => fr_F_A_atEveryPrime _ (D.cuspVectorBounded n r).1, D.cusp_eigen_or_tower, fun _ => D.cuspVectorClosed⟩
  have hc := fun kk r0 => exists_coords_representing_by_bP_atEveryPrime D (E := CE * (p : ℝ) ^ n) ((D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2.trans (hf2 r0 r0))
    (fun i => ⟨fun r => (fr_mem_atEveryPrime _ _ _).1 ((h1 i).1 r), (h1 i).2.2 trivial⟩) (coords_eq_of_bP_eq_atEveryPrime D (g := Matrix.of g) h5 h4 hg)
    (M := fun k r => ∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), f k j * w j r)
    (fun k r => ⟨(fr_mem_atEveryPrime _ _ _).1 (sum_mem fun j _ => mul_mem ((fr_mem_atEveryPrime _ _ _).2 (hfA k j)) ((hwE j).1 r)), hf2 k r⟩)
    (fun i => eq_zero_of_euler_equation_of_radius_le_atEveryPrime D.toPBAtEveryPrime _ (hfar _ mx _ m0 D.x_ne)
      ((fr_mem_atEveryPrime _ _ _).1 (bP_mem_frA_atEveryPrime D (h1 i).1 hcE.1)) (Ep_bP_of_mem_eigensections_atEveryPrime D (h1 i) hcE)) hp kk r0
  refine ⟨e, Matrix.of g, ⟨fun i => ⟨(hor_iff_mem_eigensections_atEveryPrime D).2 (h1 i), h5 i⟩, h4, ?_, hg, fun kk r0 => ?_⟩, fun v hv => ?_⟩
  · exact isUnit_det_gram_atEveryPrime D h1 h2 h3 hg fun kk r0 => (hc kk r0).imp fun μ c => ⟨c.1, c.2.1⟩
  · exact (hc kk r0).imp fun μ c => ⟨c.1, c.2.1, fun r => (c.2.2 r).trans (le_of_eq (by ring))⟩
  · obtain ⟨t, ht⟩ := h2 v ((hor_iff_mem_eigensections_atEveryPrime D).1 hv)
    exact ⟨t, by simpa only [TT_smul_eq_C_smul_atEveryPrime] using ht⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
