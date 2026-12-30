import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Basis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Determinant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.LineCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Rank


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem wedgeMap_res0_eq_sum_atEveryPrime {N : ℕ} (f : Fin N → IteratedPowerSeries D.K) (w : Fin N → Fin R → IteratedPowerSeries D.K) {v : Fin R → IteratedPowerSeries D.K}
    (hv : wedgeRightLinearMap D.cu v = wedgeRightLinearMap D.cu (∑ j, f j • w j)) :
    wedgeRightLinearMap D.cu0 (fun r => restrictYZero (v r)) = ∑ j, restrictYZero (f j) • wedgeRightLinearMap D.cu0 fun r => restrictYZero (w j r) := by
  simp only [← wedge_eq_wedgeMap, ← res0_wedge_atEveryPrime]
  funext q
  rw [wedge_eq_wedgeMap, hv, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, wedge_eq_wedgeMap]

theorem exists_smul_wedge_cu0_eq_sum_res0_atEveryPrime {N : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K}
    (hZ : ∀ η ∈ D.Z, ∃ f : Fin N → IteratedPowerSeries D.K,
      wedgeRightLinearMap D.cu ((PowerSeries.X : IteratedPowerSeries D.K) • η) = wedgeRightLinearMap D.cu (∑ j, f j • w j))
    {u : Fin R → PowerSeries D.K} (hu : dd D.β D.δ u = 0) : ∃ t : PowerSeries D.K, t ≠ 0 ∧
      ∃ φ : Fin N → PowerSeries D.K, t • wg D.cu0 u = ∑ j, φ j • wg D.cu0 fun r => restrictYZero (w j r) := by
  obtain ⟨r1, hr1⟩ := D.δ_ne
  choose f hf using fun l => hZ _ (D.Z_kos r1 l)
  refine ⟨PowerSeries.X * (es (D.β (D.δ r1)) - 1), mul_ne_zero PowerSeries.X_ne_zero fun h0 => hr1 ?_,
    fun j => ∑ l, u l * restrictYZero (f l j), ?_⟩
  · have := congrArg (PowerSeries.coeff 1) h0
    rw [map_sub, coeff_expSeries_eq_pow_div_factorial₂] at this
    exact D.β_inj (by simpa [fr_β0_atEveryPrime] using this)
  · have e1 := smul_eq_sum_koszul_of_sum_mul_eq_zero r1 (fun l => es (D.β (D.δ l)) - 1) u hu
    simp only [wedge_eq_wedgeMap, Finset.sum_smul, mul_smul (u _)]
    rw [Finset.sum_comm, ← map_smul, mul_smul, e1, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.smul_sum, ← wedgeMap_res0_eq_sum_atEveryPrime D _ _ (hf l), smul_comm, map_smul]
    congr 2
    funext r
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_sub, fr_res_X, PBAtEveryPrime.br, restrictYZero_planeExp, map_one,
      Pi.single_apply, apply_ite restrictYZero, map_zero]

end

theorem lagrangianKernel_freeness_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : horizontalCyclesFree₂AtEveryPrime p := by
  classical
  intro h R D
  obtain ⟨CE, n1, XX, -, hxX, hlg⟩ := D.lg
  obtain ⟨M, xb, wb, hb1, hb2, hb3⟩ := D.eb
  set W := insert D.x (XX ∪ Finset.univ.image xb) with hW
  obtain ⟨n2, hfar⟩ := eventually_expConvergenceRadius_lt_of_not_eqv_atEveryPrime D.toPBAtEveryPrime W
  refine ⟨CE, max n1 n2, fun n hn => ?_⟩
  obtain ⟨N, w, xs, hw, hf⟩ := hlg n ((le_max_left _ _).trans hn)
  replace hfar := hfar n ((le_max_right _ _).trans hn)
  have mx : D.x ∈ W := by simp [hW]
  have ms : ∀ j, xs j ∈ W := fun j => by simp [hW, (hw j).1]
  have mb : ∀ i, xb i ∈ W := fun i => by simp [hW]
  have hwE : ∀ j, w j ∈ levelEigensectionsModuloAtEveryPrime D n (xs j) := fun j =>
    ⟨fun r => (fr_mem_atEveryPrime _ _ _).2 ((hw j).2.1 r), (hw j).2.2.2, (hw j).2.2.1⟩
  have hx : ∀ j, Eqv D.β D.x (xs j) → xs j = D.x := fun j => hxX _ (hw j).1
  have ho : ∀ j, xs j ≠ D.x → ∀ v ∈ levelEigensectionsModuloAtEveryPrime D n D.x, bP D.Bm v (w j) = 0 := fun j hj v hv =>
    eq_zero_of_euler_equation_of_radius_le_atEveryPrime D.toPBAtEveryPrime _ (fun a => (mul_comm (D.r n) _ ▸
      hfar _ mx _ (ms j) (fun h0 => hj (hx j (fr_eqv_symm_atEveryPrime D.toPBAtEveryPrime h0))) a).le)
      ((fr_mem_atEveryPrime _ _ _).1 (bP_mem_frA₂_atEveryPrime D hv.1 (hwE j).1)) (Ep_bP_of_mem_eigensections₂_atEveryPrime D hv (hwE j))
  simp only [wedge_eq_wedgeMap, map_sub, sub_eq_zero] at hf
  have hZ := fun η hη => (hf η hη).imp fun f c => c.2.1
  obtain ⟨k, e, h1, h2, h3⟩ := exists_eigencycle_basis_modulo_cusp_atEveryPrime D hwE ho hZ
  have hp : ∀ η ∈ D.Z, ∃ μ : Fin k → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      (∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∀ q, D.sp n (wg D.cu (∑ k, μ k • e k) q) ≤ CE * (p : ℝ) ^ n := fun η hη => by
    obtain ⟨f, f1, f2, f3⟩ := hf η hη
    obtain ⟨μ, μ1, μ2, μ3⟩ := exists_class_projection_atEveryPrime D hwE ho h2 (fun j => (fr_mem_atEveryPrime _ _ _).2 (f1 j)) f2
    exact ⟨μ, μ1, fun i => μ2 _ (h1 i), fun q => by rw [wedge_eq_wedgeMap, μ3]; exact f3 q⟩
  choose g hg using fun i k => gram_exists_bP_eq_X_mul_C₂_atEveryPrime D (h1 i) (h1 k)
  have hd := isUnit_gram_det_atEveryPrime D (g := Matrix.of g) h1 h3 hg fun η hη => (hp η hη).imp fun μ c => ⟨c.1, c.2.1⟩
  have h4 := linearIndependent_res0_wedge_atEveryPrime D (g := Matrix.of g) (fun i => (h1 i).2.2) hg hd
  have hco := fun y hy v (hv : v ∈ levelEigensectionsModuloAtEveryPrime D n y) => exists_eigensection_coordinates_atEveryPrime D hb1 hb2 hb3 hfar mb (y := y) hy
    (v := fun r => restrictYZero (v r)) (fun r => D.holomorphic_restrictYZero_of_levelRing ((fr_mem_atEveryPrime _ _ _).1 (hv.1 r)))
    (by rw [dd_res0_atEveryPrime, hv.2.2, map_zero]) (wedge_cu0_Th_res0_sub_eq_zero_atEveryPrime D hv.2.1)
  have h5 : ∀ i, (fun q => restrictYZero (wg D.cu (e i) q)) ∈ D.Kx := fun i => by
    obtain ⟨κ, k1, k2⟩ := hco _ mx _ (h1 i)
    rw [res0_wedge_atEveryPrime, k2]; exact sum_es_smul_wedge_mem_Kx_atEveryPrime D hb1 k1
  have hk : k = D.m := by
    have e0 : D.Kx = Submodule.span D.K (Set.range fun i => fun q => restrictYZero (wg D.cu (e i) q)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨t, ht, φ, hφ⟩ := exists_smul_wedge_cu0_eq_sum_res0_atEveryPrime D hZ hu.2.1
        obtain ⟨a, ha⟩ := exists_eq_sum_class_smul_atEveryPrime D hb2 (exists_eigensection_coordinates_atEveryPrime D hb1 hb2 hb3 hfar mb mx (fun r => hu.1 r _ (D.r_pos n))
          hu.2.1 hu.2.2) (fun j => hco _ (ms j) _ (hwE j)) hx ht φ hφ
        rw [ha]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        obtain ⟨f, hf⟩ := h2 (w j) ((Finset.mem_filter.1 hj).2 ▸ hwE j)
        rw [sum_smul_eq_sum_C_smul_atEveryPrime] at hf
        rw [wedge_eq_wedgeMap, wedgeMap_res0_eq_sum_atEveryPrime D _ _ hf]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [fr_res_C, ← mul_one (PowerSeries.C _), ← PowerSeries.smul_eq_C_mul, smul_assoc, one_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, res0_wedge_atEveryPrime D _⟩)
      · rintro _ ⟨i, rfl⟩; exact h5 i
    rw [ConstantClassModuloVectorDataAtEveryPrime.m, e0, finrank_span_eq_card h4, Fintype.card_fin]
  subst hk
  refine ⟨e, Matrix.of g, ⟨fun i => ⟨(hor_iff_mem_eigensections₂_atEveryPrime D).2 (h1 i), h5 i⟩, h4, hd, hg, fun q => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨η, hη, h6⟩ := D.D2 q
    obtain ⟨μ, μ1, μ2, μ3⟩ := hp η hη
    exact ⟨μ, fun k => (fr_mem_atEveryPrime _ _ _).1 (μ1 k), fun i => by rw [← μ2, fr_b_smul, io2_X_eq_neg₂_atEveryPrime, h6 _ (h1 i).2.2], μ3⟩
  · obtain ⟨t, ht⟩ := h2 v ((hor_iff_mem_eigensections₂_atEveryPrime D).1 hv)
    exact ⟨t, by rw [wedge_eq_wedgeMap, map_sub, ht, sum_smul_eq_sum_C_smul_atEveryPrime, sub_self]⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
