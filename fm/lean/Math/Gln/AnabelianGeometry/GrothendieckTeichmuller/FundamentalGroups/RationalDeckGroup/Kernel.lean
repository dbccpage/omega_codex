import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem periodCoord_I_inj {v w : V} (h : zz Complex.I v = zz Complex.I w) : v = w := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [zz] at a b
  ext k; fin_cases k
  · exact b
  · exact a

theorem periodCoord_I_sub (v w : V) : zz Complex.I (v - w) = zz Complex.I v - zz Complex.I w := by
  simp [zz]; ring

theorem periodCoord_I_add_rot (c v : V) (s : ℝ) : zz Complex.I (c + rot ((2 : ℕ) * Real.pi * s) v) =
    zz Complex.I c + unitCirclePoint₂ s * zz Complex.I v := by
  have : unitCirclePoint₂ s = Real.cos ((2 : ℕ) * Real.pi * s) + Real.sin ((2 : ℕ) * Real.pi * s) * Complex.I := by
    rw [unitCirclePoint₂, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]; congr 1; push_cast; ring
  rw [this]
  generalize ((2 : ℕ) * Real.pi * s : ℝ) = θ
  simp only [zz, rot, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize Real.cos θ = a
  generalize Real.sin θ = b
  push_cast
  linear_combination (-(b : ℂ) * v 0) * Complex.I_mul_I

theorem fibre_mem_normalClosure_squares (hDF : DiscreteSetFilling) (hK1 : K1) (hC1 : C1) (e : El) (x : X Unit) :
    ∀ y ∈ e.w '' (profinitePathMap (fb x ()) '' ProfiniteFundamentalGroup (fb0 x ())), y ∈ ncl (ProfiniteFundamentalGroup (e.Wm _ x)) (SquaredTwists e x) := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  obtain ⟨h1, h2, -⟩ := hK1 e Unit x ()
  let F := (profinitePathMap (e.Wm Unit)).comp (profinitePathMap (fb x ()))
  let i : C(MovingPointFibre x (), ℂ) := ⟨_, h1.continuous⟩
  have D := ((hDF (MovingPointFibre x ()) ℂ _ id i h1 Topology.IsEmbedding.id (fun _ => rfl) h2).2 (fb0 x ())).2
    ((ncl (ProfiniteFundamentalGroup (e.Wm _ x)) (SquaredTwists e x)).comap F.toMonoidHom)
    ((Subgroup.isClosed_topologicalClosure _).preimage F.continuous) ?_ g (mem_Pi.1 hg) ?_
  · exact D
  · intro q _ hq w γ t hd hγ
    have hl : Lat 1 ![q.im, q.re] := by
      by_contra hn
      refine hq ⟨⟨⟨(x.1.1, fun _ => ![q.im, q.re]), fun _ => hn, fun _ _ n => (n rfl).elim⟩,
        rfl, fun _ n => (n rfl).elim⟩, ?_⟩
      apply Complex.ext <;> simp [zz]
    choose n hn using hl
    have hz : zz Complex.I (rv n) = q := by
      have a := hn 0
      have b := hn 1
      simp at a b
      apply Complex.ext <;> simp [zz, rv, a, b]
    obtain ⟨⟨o, ho⟩, -, c3, c4⟩ := hC1 e Unit x () n
    have hM : e.IsMeridian 2 () (rv n) x (F ((cls t)⁻¹ * cls γ * cls t)) := by
      refine ⟨w, t, F (cls γ), ⟨fun v hv hle => ?_, (fb x ()).comp γ.toContinuousMap, fun s => ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [periodCoord_I_sub, periodCoord_I_sub, hz] at hle
        obtain ⟨y, hy⟩ := hd _ (fun h => hv (periodCoord_I_inj (h.trans hz.symm))) hle
        convert y.1.2 using 1
        funext k; cases k
        rw [@Function.update_self _ _ (fun a b => propDecidable (a = b))]; exact (periodCoord_I_inj hy).symm
      · exact (γ s).2.1.trans w.2.1.symm
      · funext k; cases k
        rw [@Function.update_self _ _ (fun a b => propDecidable (a = b))]
        apply periodCoord_I_inj
        rw [periodCoord_I_add_rot, periodCoord_I_sub, hz]
        exact hγ s
      · change e.w (profinitePathMap (fb x ()) (cls γ)) = _
        rw [gmap_cls_eq_cls_map]
        exact congrArg _ (cls_congr _ _ fun _ => rfl)
      · rw [map_mul, map_mul, map_inv]; rfl
    obtain ⟨m, hm, em⟩ := c4 _ hM
    obtain ⟨hc, hX, -⟩ := c3 m o hm ho
    change F _ ∈ ncl (ProfiniteFundamentalGroup (e.Wm _ x)) (SquaredTwists e x)
    rw [em]
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨1, one_mem _, m * m, ?_, by simp⟩)
    rcases hc with rfl | ⟨k, rfl⟩
    · exact ⟨none, m, hX, (sq m).symm⟩
    · exact ⟨some k, m, hX, (sq m).symm⟩
  · refine P.eqOn (f := profinitePathMap i) (g := fun _ => 1) (profinitePathMap i).continuous continuous_const
      (fun p => ?_) (mem_Pi.1 hg)
    rw [gmap_cls_eq_cls_map, cls_hom (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)), cls_refl]

end PadicSections.GrothendieckTeichmullerTheory.R
