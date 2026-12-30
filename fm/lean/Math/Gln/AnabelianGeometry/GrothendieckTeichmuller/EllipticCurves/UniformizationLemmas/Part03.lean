import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem Ok_rot_dg_half (θ : ℝ) : IsAdmissibleTuple (fun _ : Unit => rot θ (dg (1 / 2))) := by
  refine ⟨fun _ h => ?_, fun _ _ h => (h rfl).elim⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  simp only [rot, dg, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hm hn
  have h : ((2 * (m * m + n * n) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    rw [← hm, ← hn]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have := Int.cast_injective h
  omega

private def cv : C(ℝ, X Unit) :=
  ⟨fun θ => ⟨(I, fun _ => rot θ (dg (1 / 2))), Ok_rot_dg_half θ⟩, by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ => ?_)) _
    unfold rot
    fun_prop⟩

private def arc (a c : ℝ) : C(unitInterval, X Unit) :=
  cv.comp ⟨fun s => a + c * s, by fun_prop⟩

private theorem valueMap_circle_pi_add (e : El) (θ : ℝ) : e.Wm Unit (cv θ) = e.Wm Unit (cv (Real.pi + θ)) := by
  refine (e.cov.fib Unit _ _).2 ⟨1, fun _ => -1, 0, fun i j => by simp, by simp [cv], fun i => ?_⟩
  have : rm ((cv θ).1.2 i) 1 = (cv θ).1.2 i := by simp [rm]
  rw [this]
  ext k
  fin_cases k <;> simp [cv, rot, dg, add_comm Real.pi θ] <;> ring

theorem sh_of : TurnIsTwoHalfTurns := by
  intro e w hw
  refine ⟨curveClass₂ (arc 0 (2 * Real.pi)), e.w (curveClass₂ (arc 0 Real.pi)),
    ⟨_, fun s => ⟨rfl, by simp [arc, cv]⟩, rfl⟩,
    ⟨_, fun s => ⟨rfl, fun i => by rw [show w.1.2 i = dg (1 / 2) from hw.2]; simp [arc, cv]⟩, rfl⟩, ?_⟩
  let p : Path (cv 0) (cv Real.pi) := ⟨arc 0 Real.pi, by simp [arc], by simp [arc]⟩
  let q : Path (cv Real.pi) (cv (Real.pi + Real.pi)) := ⟨arc Real.pi Real.pi, by simp [arc], by simp [arc]⟩
  have h1 : curveClass₂ (arc 0 (2 * Real.pi)) = cls q * cls p := by
    rw [← cls_trans]
    refine cls_congr _ _ fun s => ?_
    rw [Path.trans_apply]
    split_ifs
    · exact congrArg cv (by change 0 + 2 * Real.pi * (s : ℝ) = 0 + Real.pi * (2 * s); ring)
    · exact congrArg cv (by change 0 + 2 * Real.pi * (s : ℝ) = Real.pi + Real.pi * (2 * s - 1); ring)
  have h2 : curveClass₂ (arc 0 Real.pi) = cls p := cls_congr _ _ fun _ => rfl
  have h3 : e.w (cls q) = e.w (cls p) := by
    unfold El.w
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    refine cls_congr _ _ fun s => ?_
    change e.Wm Unit (cv (Real.pi + Real.pi * s)) = e.Wm Unit (cv (0 + Real.pi * s))
    rw [zero_add, ← valueMap_circle_pi_add]
  rw [h1, h2, sq]
  change profinitePathMap _ _ = _
  rw [map_mul]
  exact congrArg (· * e.w (cls p)) h3

end PadicSections.GrothendieckTeichmullerTheory.R
