import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.RightInvariance
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLocalConstancy
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem continuous_cornerBlock₂ {n r : ℕ} : Continuous (fun A : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n A) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · simp only [ul, Matrix.of_apply, dif_pos h]
    exact continuous_id.matrix_elem _ _
  · simp only [ul, Matrix.of_apply, dif_neg h]
    exact continuous_const

theorem cont_T {n r : ℕ} : Continuous (T Q n r) := by
  have hs : Continuous Q.σ.symm := by
    refine (AddMonoidHomClass.isometry_of_norm Q.σ.symm fun z => ?_).continuous
    rw [← ArtinGaloisProofs.InertUnramifiedVector.norm_σ Q (Q.σ.symm z), RingEquiv.apply_symm_apply]
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < r
  · simp only [T, Matrix.of_apply, dif_pos h]
    exact hs.comp (continuous_id.matrix_elem _ _)
  · simp only [T, Matrix.of_apply, dif_neg h]
    exact continuous_const

theorem ev_det {r : ℕ} : ∀ᶠ g in 𝓝 (1 : Q.x.G r), ‖g.val.det‖ = 1 := by
  have hc : Continuous fun g : Q.x.G r => g.val.det := Units.continuous_val.matrix_det
  have ht := hc.tendsto 1
  simp only [Units.val_one, Matrix.det_one] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (1 : Q.x.K) one_pos)] with g hg
  rw [dist_eq_norm] at hg
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := g.val.det - 1) (y := (1 : Q.x.K))
    (by rw [norm_one]; exact hg.ne)
  rw [sub_add_cancel, norm_one, max_eq_right hg.le] at e
  exact e

theorem ev_tube {n r : ℕ} (V : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hV : V ∈ 𝓝 1)
    (C : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hC : IsCompact C)
    (H : Q.x.G r × Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin n) (Fin n) Q.x.K) (hH : Continuous H)
    (h1 : ∀ s, H (1, s) = 1) : ∀ᶠ g in 𝓝 (1 : Q.x.G r), ∀ s ∈ C, H (g, s) ∈ V := by
  refine hC.eventually_forall_of_forall_eventually fun s _ => ?_
  exact hH.continuousAt.preimage_mem_nhds (by rw [h1]; exact hV)

theorem slice_lc {n r : ℕ} (h2 : 2 * r ≤ n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (V : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hVn : V ∈ 𝓝 1) (hV : ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s)
    (hcs : HasCompactSupport Φ) (t : ℤ) :
    IsLocallyConstant (fun a : Q.x.G r => if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a else 0) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have E2 := ev_tube Q (r := r) V hVn _ hcs (fun p : Q.x.G r × Matrix (Fin n) (Fin n) Q.x.K => 1 + (Q.ul n p.1.val - 1) * Q.ul n (a⁻¹).val * T Q n r p.2)
    (continuous_const.add ((((continuous_cornerBlock₂ Q).comp (Units.continuous_val.comp continuous_fst)).sub continuous_const).mul
      continuous_const |>.mul ((cont_T Q).comp continuous_snd)))
    (fun s => by simp only [Units.val_one, cornerBlock_one Q, sub_self, zero_mul, add_zero])
  have E3 := ev_tube Q (r := r) V hVn _ hcs
    (fun p : Q.x.G r × Matrix (Fin n) (Fin n) Q.x.K => 1 + (Q.ul n (p.1⁻¹).val - 1) * Q.ul n ((a * p.1)⁻¹).val * T Q n r p.2)
    (continuous_const.add ((((continuous_cornerBlock₂ Q).comp (Units.continuous_val.comp continuous_fst.inv)).sub
      continuous_const).mul ((continuous_cornerBlock₂ Q).comp (Units.continuous_val.comp (continuous_const.mul continuous_fst).inv))
      |>.mul ((cont_T Q).comp continuous_snd)))
    (fun s => by simp only [inv_one, Units.val_one, cornerBlock_one Q, sub_self, zero_mul, add_zero])
  have hg : ∀ᶠ g in 𝓝 (1 : Q.x.G r), (fun a : Q.x.G r => if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a else 0)
      (a * g) = (fun a : Q.x.G r => if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a else 0) a := by
    filter_upwards [ev_det Q, E2, E3] with g h1 e2 e3
    have hdet : ‖(a * g).val.det‖ = ‖a.val.det‖ := by
      rw [Units.val_mul, Matrix.det_mul, norm_mul, h1, mul_one]
    have hint : ∀ b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K),
        Φ (Q.act (Q.s0 n r) (Q.ul n (a * g).val * Q.yU n r b.1 b.2)) =
          Φ (Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r b.1 b.2)) := by
      intro b
      by_cases hs : Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r b.1 b.2) ∈ tsupport Φ
      · exact gen Q h2 Φ V hV a g b.1 b.2 (e2 _ hs)
      · have z : Φ (Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r b.1 b.2)) = 0 := image_eq_zero_of_notMem_tsupport hs
        by_cases hs' : Q.act (Q.s0 n r) (Q.ul n (a * g).val * Q.yU n r b.1 b.2) ∈ tsupport Φ
        · have w := gen Q h2 Φ V hV (a * g) g⁻¹ b.1 b.2 (e3 _ hs')
          rw [mul_inv_cancel_right] at w
          exact w.symm
        · rw [z, image_eq_zero_of_notMem_tsupport hs']
    have hHH : Q.InertSliceIntegral n r Φ (a * g) = Q.InertSliceIntegral n r Φ a := by
      simp only [InertSliceIntegral, absDetPow, hdet, hint]
    simp only [hdet, hHH]
  have ht : Tendsto (fun y : Q.x.G r => a⁻¹ * y) (𝓝 a) (𝓝 1) := by
    have h := (continuous_const_mul a⁻¹).tendsto a
    rwa [inv_mul_cancel] at h
  filter_upwards [ht.eventually hg] with y hy
  rwa [mul_inv_cancel_left] at hy

end ArtinGaloisProofs.SliceLocalConstancy
