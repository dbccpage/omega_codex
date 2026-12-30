import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01

noncomputable section
open Classical UpperHalfPlane
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem profinitePathMap_curveClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    (γ : C(unitInterval, Y)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  rw [curveClass₂, gmap_cls_eq_cls_map]; rfl

private theorem cut {Y : Type} [TopologicalSpace Y] (γ : C(unitInterval, Y))
    (a b : C(unitInterval, unitInterval)) (h0 : a 0 = 0) (h : b 0 = a 1) (h1 : b 1 = 1) :
    curveClass₂ γ = curveClass₂ (γ.comp b) * curveClass₂ (γ.comp a) := by
  haveI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let pa : Path (0 : unitInterval) (a 1) := ⟨a, h0, rfl⟩
  let pb : Path (a 1) (1 : unitInterval) := ⟨b, h, h1⟩
  let pi : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have e : cls pi = cls pb * cls pa := by
    rw [← cls_trans]; exact cls_hom (SimplyConnectedSpace.paths_homotopic _ _)
  have e2 := congrArg (profinitePathMap γ) e
  rw [map_mul, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at e2
  have k1 : curveClass₂ γ = cls (pi.map γ.continuous) := cls_congr _ _ fun _ => rfl
  have k2 : curveClass₂ (γ.comp b) = cls (pb.map γ.continuous) := cls_congr _ _ fun _ => rfl
  have k3 : curveClass₂ (γ.comp a) = cls (pa.map γ.continuous) := cls_congr _ _ fun _ => rfl
  rw [k1, k2, k3, e2]

theorem sd_of : CurveSubdivision := by
  rintro e K _ ρ φ ε p δ hφ h0 h1 ⟨c, hc, rfl⟩ ⟨γ, hγ, rfl⟩
  let a : C(unitInterval, unitInterval) :=
    ⟨fun s => ⟨s * (1 - 2 * ε), mul_nonneg s.2.1 (by linarith), by nlinarith [s.2.1, s.2.2]⟩,
      by fun_prop⟩
  let b : C(unitInterval, unitInterval) :=
    ⟨fun s => ⟨1 - 2 * ε + 2 * ε * s, by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩,
      by fun_prop⟩
  have ha : ∀ s, (a s : ℝ) = s * (1 - 2 * ε) := fun _ => rfl
  have hb : ∀ s, (b s : ℝ) = 1 - 2 * ε + 2 * ε * s := fun _ => rfl
  refine ⟨curveClass₂ (γ.comp b), ⟨γ.comp b, fun s => ?_, rfl⟩, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hγ (b s)
    refine ⟨x, ?_, hx'⟩
    rw [hx]
    funext i
    have q : (b s : ℝ) = 1 ↔ (s : ℝ) = 1 := by
      rw [hb]; constructor
      · intro h
        have : ε * (s - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · intro h; rw [h]; ring
    have q2 : (1 - (b s : ℝ)) * (1 / 2) = (1 - s) * ε := by rw [hb]; ring
    simp only [q, q2]
  · rw [cut γ a b (Subtype.ext (by simp [ha])) (Subtype.ext (by simp [ha, hb]))
      (Subtype.ext (by simp [hb])), El.w, profinitePathMap_curveClass, profinitePathMap_curveClass, profinitePathMap_curveClass]
    congr 2
    ext s : 1
    obtain ⟨x, hx, hx'⟩ := hγ (a s)
    obtain ⟨y, hy, hy'⟩ := e.cov.rep K (φ (c s))
    simp only [ContinuousMap.comp_apply]
    rw [hx', hy', fg_mk]
    congr 1
    apply Subtype.ext
    funext i
    have q : (a s : ℝ) ≠ 1 := by rw [ha]; nlinarith [s.2.1, s.2.2]
    have q2 : (1 - (a s : ℝ)) * (1 / 2) = (1 - s) / 2 + s * ε := by rw [ha]; ring
    change x.1 i = y.1 (Sum.inr i)
    rw [hx, hy]
    simp only [q, q2, if_false, Sum.elim_inr]
    rw [(hφ _).1, (hφ _).2, (hc s).1, (hc s).2]

end PadicSections.GrothendieckTeichmullerTheory.R
