import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

theorem norm_coe_unitInterval_le_one (s : unitInterval) : ‖((s : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]; exact s.2.2

theorem arc_holds₂ : ArcOverCircle := by
  intro S T T0 b N w i o v γ hγ ⟨R0, hP⟩
  obtain ⟨hbS, hlt, hγv⟩ := hγ
  have hN : N ≠ 0 := hP.pos.ne'
  have hwv : (w v).1 - b = v.1 ^ N := by rw [hP.hw]; ring
  have h0T : (0 : ℂ) ∈ T := by rw [hP.hT]; simp [zero_pow hN, hbS]
  have hv : ∀ s ∈ T, s ≠ 0 → ‖v.1‖ < ‖s‖ := by
    intro s hs hs0
    rw [hP.hT] at hs
    have h1 : b + s ^ N ≠ b := by
      intro h; exact pow_ne_zero N hs0 (by linear_combination h)
    have h2 := hlt _ hs h1
    rw [hwv, add_sub_cancel_left, norm_pow, norm_pow] at h2
    exact lt_of_pow_lt_pow_left₀ N (norm_nonneg s) h2
  have hv0 : v.1 ≠ 0 := fun h => v.2 (h ▸ h0T)
  have hsph : ∀ z : ℂ, ‖z‖ = ‖v.1‖ → z ∉ T := by
    intro z hz hzT
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero] at hz; exact hv0 (norm_eq_zero.1 hz.symm)
    · exact lt_irrefl _ (hz ▸ hv z hzT hz0)
  have hD : ∀ z : ℂ, ‖z‖ ≤ ‖v.1‖ → z ∉ T0 := by
    intro z hz hzT
    rw [hP.hT0] at hzT
    exact absurd (hv z hzT.1 hzT.2) (not_lt.2 hz)
  let cS : C(ℝ, Lf S) := CircleAroundPuncture b (w v) hbS hlt
  have hγc : ∀ u : unitInterval, γ u = cS u := fun u => Subtype.ext (hγv u)
  have hpow : ∀ n : ℕ, CurveSegmentClass cS 0 (n : ℝ) = cls γ ^ n :=
    curveSegmentClass_pow cS (circleAroundPuncture_per b (w v) hbS hlt) γ hγc
  refine ⟨?_, ?_⟩
  · have hlt0 : ∀ s ∈ T, s ≠ 0 → ‖v.1 - 0‖ < ‖s - 0‖ := by
      intro s hs hs0; rw [sub_zero, sub_zero]; exact hv s hs hs0
    let c0 : C(ℝ, Lf T) := CircleAroundPuncture 0 v h0T hlt0
    let η : Path v v :=
      { toFun := fun u => c0 u
        continuous_toFun := c0.continuous.comp continuous_subtype_val
        source' := Subtype.ext (by simp [c0, circleAroundPuncture_val, circleExp_zero])
        target' := Subtype.ext (by simp [c0, circleAroundPuncture_val, circleExp_one₂]) }
    refine ⟨η, ⟨h0T, hlt0, fun u => rfl⟩, ?_⟩
    rw [gmap_cls_eq_cls_map, ← hpow N]
    refine cls_congr _ _ fun s => Subtype.ext ?_
    show (w (c0 s)).1 = (cS (0 + (s : ℝ) * ((N : ℝ) - 0))).1
    rw [hP.hw, circleAroundPuncture_val, circleAroundPuncture_val, hwv, zero_add, sub_zero, sub_zero, mul_pow,
      circleExp_pow, mul_comm (N : ℝ)]
    ring_nf
  · have hvD : ∀ s : unitInterval, ‖((s : ℝ) : ℂ) * v.1‖ ≤ ‖v.1‖ := fun s => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coe_unitInterval_le_one s)
    let δp : Path o (i v) :=
      { toFun := fun s => ⟨(s : ℝ) * v.1, hD _ (hvD s)⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp [hP.ho])
        target' := Subtype.ext (by simp [hP.hi]) }
    refine ⟨cls δp, cls_mem δp, fun k R hPk => ?_⟩
    have hek1 : ‖ex ((k : ℝ) * (1 / (N : ℝ)))‖ = 1 := norm_circleExp₂ _
    have hv'n : ‖ex ((k : ℝ) * (1 / (N : ℝ))) * v.1‖ = ‖v.1‖ := by
      rw [norm_mul, hek1, one_mul]
    let v' : Lf T := ⟨ex ((k : ℝ) * (1 / (N : ℝ))) * v.1, hsph _ hv'n⟩
    refine ⟨v', Subtype.ext ?_, ?_⟩
    · show (i v').1 = (R (i v)).1
      rw [hP.hi, hPk.hR, hP.hi, circleExp_pow]
    have hαn : ∀ s : unitInterval,
        ‖ex ((s : ℝ) * ((k : ℝ) * (1 / (N : ℝ)))) * v.1‖ = ‖v.1‖ := fun s => by
      rw [norm_mul, norm_circleExp₂, one_mul]
    let α : Path v v' :=
      { toFun := fun s => ⟨ex ((s : ℝ) * ((k : ℝ) * (1 / (N : ℝ)))) * v.1, hsph _ (hαn s)⟩
        continuous_toFun := Continuous.subtype_mk (by unfold ex; fun_prop) _
        source' := Subtype.ext (by simp [circleExp_zero])
        target' := Subtype.ext (by simp [v']) }
    refine ⟨cls α, cls_mem α, ?_, ?_⟩
    · rw [gmap_cls_eq_cls_map, ← hpow k]
      refine cls_congr _ _ fun s => Subtype.ext ?_
      show (w (α s)).1 = (cS (0 + (s : ℝ) * ((k : ℝ) - 0))).1
      rw [hP.hw, circleAroundPuncture_val, hwv]
      show b + (ex ((s : ℝ) * ((k : ℝ) * (1 / (N : ℝ)))) * v.1) ^ N = _
      rw [mul_pow, circleExp_pow, zero_add, sub_zero]
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      congr 3
      field_simp
    · rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
      have : ContractibleSpace (Metric.closedBall (0 : ℂ) ‖v.1‖) :=
        (convex_closedBall (0 : ℂ) ‖v.1‖).contractibleSpace
          ⟨0, Metric.mem_closedBall_self (norm_nonneg _)⟩
      have hmem : ∀ z : ℂ, ‖z‖ ≤ ‖v.1‖ → z ∈ Metric.closedBall (0 : ℂ) ‖v.1‖ := fun z hz => by
        rwa [Metric.mem_closedBall, dist_zero_right]
      let f : C(Metric.closedBall (0 : ℂ) ‖v.1‖, Lf T0) :=
        ⟨fun z => ⟨z.1, hD _ (by
            have hz := z.2
            rwa [Metric.mem_closedBall, dist_zero_right] at hz)⟩,
          Continuous.subtype_mk continuous_subtype_val _⟩
      let g1 : C(unitInterval, Metric.closedBall (0 : ℂ) ‖v.1‖) :=
        ⟨fun s => ⟨(s : ℝ) * v.1, hmem _ (hvD s)⟩, Continuous.subtype_mk (by fun_prop) _⟩
      let g2 : C(unitInterval, Metric.closedBall (0 : ℂ) ‖v.1‖) :=
        ⟨fun s => ⟨ex ((s : ℝ) * ((k : ℝ) * (1 / (N : ℝ)))) * v.1, hmem _ (le_of_eq (hαn s))⟩,
          Continuous.subtype_mk (by unfold ex; fun_prop) _⟩
      have hg3 : ∀ s : unitInterval,
          ‖((s : ℝ) : ℂ) * (ex ((k : ℝ) * (1 / (N : ℝ))) * v.1)‖ ≤ ‖v.1‖ := fun s => by
        rw [norm_mul, hv'n]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coe_unitInterval_le_one s)
      let g3 : C(unitInterval, Metric.closedBall (0 : ℂ) ‖v.1‖) :=
        ⟨fun s => ⟨(s : ℝ) * (ex ((k : ℝ) * (1 / (N : ℝ))) * v.1), hmem _ (hg3 s)⟩,
          Continuous.subtype_mk (by fun_prop) _⟩
      have key := pathClass_eq_mul_of_simplyConnected f (⟨g1, rfl, rfl⟩ : Path (g1 0) (g1 1))
        (⟨g2, rfl, rfl⟩ : Path (g2 0) (g2 1)) (⟨g3, rfl, rfl⟩ : Path (g3 0) (g3 1))
        (Subtype.ext (by simp [g1, g2, circleExp_zero])) (Subtype.ext (by simp [g1, g3]))
        (Subtype.ext (by simp [g2, g3])) δp (α.map i.continuous) (δp.map R.continuous)
        (fun s => Subtype.ext rfl) (fun s => Subtype.ext (hP.hi _))
        (fun s => Subtype.ext (by
          show (R (δp s)).1 = ((s : ℝ) : ℂ) * (ex ((k : ℝ) * (1 / (N : ℝ))) * v.1)
          rw [hPk.hR, circleExp_pow]
          show _ * (((s : ℝ) : ℂ) * v.1) = _
          ring))
      rw [key, mul_inv_cancel_right]
