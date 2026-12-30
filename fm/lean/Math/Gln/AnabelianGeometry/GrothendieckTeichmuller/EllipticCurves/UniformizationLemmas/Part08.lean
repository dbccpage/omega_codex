import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem cm_real (r : ℝ) (v : V) : cm (r : ℂ) v = r • v := by
  funext k
  fin_cases k <;> simp [cm, zz]

private theorem cm_rat (r : ℚ) (v : V) : cm (q0 r) v = (r : ℝ) • v := by
  rw [← cm_real]; congr 1

private theorem profinitePathMap_curveClass₃ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (γ : C(unitInterval, A)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  unfold curveClass₂
  rw [gmap_cls_eq_cls_map]
  exact cls_congr _ _ fun _ => rfl

private theorem rep_eq {A J : Type} [TopologicalSpace A] {l : C(A, M J)} {h : A → J → ℂ}
    (H : Rep l h) (x : A) (c : PlaneConfiguration J) (hc : c.1 = h x) : l x = mk c := by
  obtain ⟨a, ha, e⟩ := H x
  rw [e]; congr 1; exact Subtype.ext (ha.trans hc.symm)

theorem uniformizationThirdPartOne_holds : uniformizationThirdPartOne := by
  intro sq bu e K _ ρ u
  filter_upwards [bu e K unitInterval u.toContinuousMap] with ε hε
  obtain ⟨a, H, ha, hH⟩ := hε
  refine ⟨⟨a, ha⟩, ?_⟩
  rintro γ δ hγ ⟨d, hd, rfl⟩
  let F : C(unitInterval × unitInterval, M K) :=
    H.comp ⟨fun w => (unitInterval.symm w.2, w.1), by fun_prop⟩
  have side : ∀ s s' : unitInterval, u s' = cf q0 ρ → d s = F (s', s) := by
    intro s s' hs
    obtain ⟨c, hc, e1⟩ := hd s
    rw [e1]
    refine (rep_eq hH (unitInterval.symm s, s') c ?_).symm
    rw [hc]
    funext i
    have hu : (u.toContinuousMap s').1 i = q0 (ρ i) := by
      change (u s').1 i = _
      rw [hs]; rfl
    simp only [hu, cm_rat, unitInterval.symm_eq_zero, unitInterval.coe_symm_eq]
    by_cases h : s = 1
    · simp [h]
    · have h' : (s : ℝ) ≠ 1 := fun h1 => h (Subtype.ext h1)
      simp [h, h']
  have key := sq (M K) F ((fg .inr).comp ((e.Wm K).comp γ)) d (mk.comp u.toContinuousMap) d
    fun s => ⟨?_, ?_, side s 0 u.source, side s 1 u.target⟩
  · have h1 : profinitePathMap mk (cls u) = curveClass₂ (mk.comp u.toContinuousMap) := by
      rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ fun _ => rfl
    unfold El.w
    rw [profinitePathMap_curveClass₃, profinitePathMap_curveClass₃, h1, ← key, mul_inv_cancel_right]
  · obtain ⟨c, hc, e1⟩ := e.cov.rep K (γ s)
    change fg .inr (e.Wm K (γ s)) = H (unitInterval.symm 0, s)
    rw [e1, fg_mk]
    refine (rep_eq hH _ _ ?_).symm
    funext i
    change c.1 (Sum.inr i) = _
    rw [hc]
    simp [(hγ s).1, (hγ s).2]
  · change mk (u s) = H (unitInterval.symm 1, s)
    refine (rep_eq hH _ _ ?_).symm
    funext i
    simp

end PadicSections.GrothendieckTeichmullerTheory.R
