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

private theorem profinitePathMap_curveClass₂ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (γ : C(unitInterval, A)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  unfold curveClass₂
  rw [gmap_cls_eq_cls_map]
  exact cls_congr _ _ fun _ => rfl

private theorem cm_aff (α β : ℚ) (c : ℂ) (v : V) :
    cm (α * c + β) v = (α : ℝ) • cm c v + (β : ℝ) • v := by
  funext k
  fin_cases k <;> simp [cm, zz] <;> ring

theorem uniformizationThird_holds : kSC := by
  intro sc1 sc2 e K J _ _ a φ l x b hφ hl hx
  have hx0 : cf q0 a.ρ = lineToConf _ x := by
    refine Subtype.ext (funext fun o => ?_)
    cases o with
    | none => exact hx.symm
    | some i => rfl
  let u : Path (cf q0 a.ρ) (cf q0 a.ρ) := (b.map (lineToConf _).continuous).cast hx0 hx0
  have inj : ∀ w : PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ)),
      Function.Injective fun j => (a.α j : ℂ) * w.1 + a.β j := fun w => by
    obtain ⟨c, hc, -⟩ := hl w
    have := c.2
    rw [hc] at this
    exact this
  let m : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ)), PlaneConfiguration J) :=
    ⟨fun w => ⟨fun j => (a.α j : ℂ) * w.1 + a.β j, inj w⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hm : l = mk.comp m := by
    ext1 w
    obtain ⟨c, hc, e1⟩ := hl w
    rw [e1]
    exact congrArg mk (Subtype.ext hc)
  have hx1 : cf q0 a.η = m x := by
    refine Subtype.ext (funext fun j => ?_)
    change q0 (a.η j) = (a.α j : ℂ) * x.1 + a.β j
    rw [hx, a.two.val j]
    simp
  let u' : Path (cf q0 a.η) (cf q0 a.η) := (b.map m.continuous).cast hx1 hx1
  filter_upwards [sc1 e _ a.ρ u, sc1 e _ a.η u', sc2 e _ a.ρ u φ hφ] with ε h1 h2 h3
  intro z t δ δ' hz hP ht hδ hδ'
  obtain ⟨⟨γ, hγ⟩, h1⟩ := h1
  have hzI : z.1.2.1.1 = I := z.2.1.trans hP.1
  have hk : ∀ s, (γ s).1.1 = z.1.2.1.1 ∧ ∀ i ≠ none, (γ s).1.2 i = z.1.2.1.2 i := by
    intro s
    refine ⟨(hγ s).1.trans hzI.symm, fun o ho => ?_⟩
    cases o with
    | none => exact (ho rfl).elim
    | some i =>
      rw [(hγ s).2, z.2.2, hP.2, ← cm_rat]
      rfl
  let k : C(unitInterval, MovingPointFibre z.1.2 none) := ⟨fun s => ⟨γ s, hk s⟩, γ.continuous.subtype_mk _⟩
  have hend : ∀ s, u s = cf q0 a.ρ → fb0 z.1.2 none = k s := by
    intro s hs
    refine Subtype.ext (Subtype.ext (Prod.ext (hk s).1.symm (funext fun i => ?_)))
    change z.1.2.1.2 i = (γ s).1.2 i
    rw [(hγ s).2, hz, (hφ _).2, hP.2, ← cm_rat]
    simp only [hs]
    rfl
  have hr : curveClass₂ k ∈ ProfiniteFundamentalGroup (fb0 z.1.2 none) := by
    rw [mem_Pi]
    have : curveClass₂ k ∈ P (k 0) (k 1) := cls_mem _
    rwa [← hend 0 u.source, ← hend 1 u.target] at this
  have e1 : profinitePathMap (fb z.1.2 none) (curveClass₂ k) = curveClass₂ γ := by rw [profinitePathMap_curveClass₂]; rfl
  have hb : IsSmallScaleCurve ε (fun s => (u' s).1) ((a.ψ z).comp k) := by
    intro s
    obtain ⟨p1, p2⟩ := (a.h z).2.2.1 (k s)
    refine ⟨p1.trans hzI, fun j => ?_⟩
    change (a.ψ z (k s)).1.2 j = v0 + cm ((a.α j : ℂ) * (b s).1 + a.β j) (dg ε)
    have : (k s).1.1.2 none = v0 + cm (b s).1 (dg ε) := (hγ s).2 none
    rw [p2, this, hP.2, cm_aff, add_sub_cancel_left, add_assoc]
  refine ⟨_, ⟨curveClass₂ k, hr, rfl⟩, ?_, ?_, ?_⟩
  · change Commute (e.w (profinitePathMap (fb z.1.2 none) (curveClass₂ k))) _
    rw [e1]
    exact (h3 γ t hγ ht).map (profinitePathMap (e.Wm _))
  · change δ * profinitePathMap _ (e.w (profinitePathMap (fb z.1.2 none) (curveClass₂ k))) * δ⁻¹ = _
    rw [e1, h1 γ δ hγ hδ, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun _ => rfl
  · change δ' * profinitePathMap _ (e.w (profinitePathMap (a.ψ z) (curveClass₂ k))) * δ'⁻¹ = _
    rw [profinitePathMap_curveClass₂, h2.2 _ δ' hb hδ', hm, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun _ => rfl

end PadicSections.GrothendieckTeichmullerTheory.R
