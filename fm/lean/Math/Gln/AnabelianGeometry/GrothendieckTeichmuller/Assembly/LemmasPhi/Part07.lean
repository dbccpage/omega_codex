import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part05
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem k5_holds : K5 := fun L xg b0 b4 K _ ι d f h1 h2 h3 h4 h5 D y a ht θ n c fr => by
  have l := L.lib
  obtain ⟨-, -, -, τ, -, -, t1, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨-, mT, pT, -⟩ := (b0 K ι d f h1 h2 h3 h4 h5 D y a ht).2.2 θ n
  obtain ⟨c1, c2, -⟩ := b4 K ι d f h1 h2 h3 h4 h5 D y a ht θ n
  replace xg := xg K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨γ, hγ, hm⟩ := n.hm
  let i0 : D.Gr := ⟨_, D.mem.2.2.1⟩
  let i1 : D.Gr := ⟨_, D.mem.2.2.2.1⟩
  have i01 : i1 ≠ i0 := fun h => by simpa [i0, i1] using h
  let T : PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))) := ⟨ι y.1, fun ⟨x, hx⟩ => by
    have := (γ 0).2 _ (.inl (.inl ⟨x, rfl⟩))
    rw [fv_g0_sub, hγ] at this
    exact this (sub_eq_zero.2 hx.symm)⟩
  have m1 : n.m.1 = 1 := by
    obtain ⟨b, hb, -⟩ := a.rep.1 (γ 0)
    have := curve_class_eq_one_of_const (cv_profinitePathMap_clc a.rep.1 γ (fun _ => b.1) fun s => by rw [hb]; ext (_ | i) <;> simp [fv, ClosedPlaneData.g0, hγ]) b fun _ => rfl
    rw [hm]; show profinitePathMap a.f0 _ = 1
    simp [this]
  have m2 : IsClusterTwist {none, some i0} (a.f1 a.b) n.m.2.1 := by
    obtain ⟨b, hb, hb'⟩ := a.rep.2.1 (γ 0)
    have θ0 := n.discMeetsSingleCurve₂.1
    have := f2_arc l.b i0 (fun _ => (τ T).1) θ (by exact_mod_cast θ0.ne') continuous_const (fun z hz => ⟨(τ T).2, fun i hi h =>
      n.discMeetsSingleCurve₂.2.2 _ (.inl (.inr ⟨i, rfl⟩)) (fun e => hi (Subtype.ext ((g1_sub_eq_om_iff D i).1 e))) (ι y.1 ^ d + z * θ)
        (by simpa [abs_of_pos θ0] using mul_le_of_le_one_left θ0.le (by simpa using hz))
        (by rw [fv_g1_sub]; simpa [t1, T, i0, sub_eq_zero] using h)⟩)
      (cv_profinitePathMap_clc a.rep.2.1 γ _ fun s => by ext (_ | i) <;> simp [fv, ClosedPlaneData.g1, hγ, t1, T, DoubledPoint, i0, mul_comm]) b
      (by rw [hb]; ext (_ | i) <;> simp [fv, ClosedPlaneData.g1, hγ, t1, T, DoubledPoint, i0, circle_param_zero₂])
    rw [hm]; show IsClusterTwist _ _ (profinitePathMap a.f1 _)
    rw [map_mul, map_mul, map_inv]
    have e : n.b.1 = γ 0 := Subtype.ext (by rw [n.hb.1, hγ]; simp [circle_param_zero₂])
    exact isT_mv' (hb' ▸ this) (P.map _ (e ▸ n.hb.2))
  obtain ⟨⟨w, hw⟩, hw'⟩ := l.p3.wd.2 _ none (some i0) (some i1) (some i0) (by simp) (by simpa using i01)
  have wm : w n.m.2.1 = zi 1 := by simpa [cnt, i01] using (hw' w hw).2 _ _ _ m2
  let q : D.GG →ₜ* _ := (ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _)
  have z1 : ∀ k, (zp n.m k).1 = 1 := fun k => (map_zp_eq_one_of_map_eq_one (t := n.m) (ContinuousMonoidHom.fst _ _) m1 k :)
  have z2 : ∀ k, (zp n.m k).2.1 = zp n.m.2.1 k := fun k => ((l.p1.zp _ _ n.m).2.2.1 q k).1
  have z3 : ∀ k, w (zp n.m.2.1 k) = k := fun k => by rw [((l.p1.zp _ _ _).2.2.1 w k).1, wm, l.p1.zh.2.2.1]
  have z4 : ∀ k, zp n.m k ∈ cl {n.m} := fun k => by
    rw [← SetLike.mem_coe, ← (l.p1.zp _ ProfiniteInt₃ n.m).2.2.2.2.2.2.2.1]; exact ⟨k, rfl⟩
  have z5 : ∀ k, zp n.m k ∈ a.SubgroupOfMeridian n.m := fun k => (f1_th a).2 ⟨Subgroup.topologicalClosure_minimal _
    (by simpa using mT.1) (f1_Hc a).isClosed (z4 k), z2 k ▸ (commute_zp_right (Commute.refl _) k).symm⟩
  have key : ∀ g ∈ a.SubgroupOfMeridian n.m, g.1 = 1 → ∃ k, g.2.1 = zp n.m.2.1 k := fun g hg g1 =>
    (l.b.cx _ i0 _ _ m2).2.1 _ (f1_H a hg.1).2.1 ((f1_th a).1 hg).2 (xg g hg.1 g1).1
  refine ⟨w.comp q, Hat.lift (zpowersHom _ n.m), fun g hg => ⟨fun ⟨g1, g2⟩ => ?_, fun h => ⟨h.1, ?_⟩⟩, fun g hg => c2 g hg.1, fr, m1,
    fun k => ⟨z4 k, (congrArg w (z2 k)).trans (z3 k)⟩, ?_, fun g hg => ?_⟩
  · obtain ⟨k, hk⟩ := key g hg g1
    have : k = 1 := (z3 k).symm.trans (hk ▸ g2)
    exact (xg g hg.1 g1).2 (by rw [hk, this]; exact map_one _)
  · show w g.2.1 = 1
    rw [((mem_Pq_iff a).1 h).2.1, map_one]
  · show zp n.m (w n.m.2.1) = _
    rw [wm, (l.p1.zp _ ProfiniteInt₃ n.m).1, zpow_one]
  · obtain ⟨p, hp, p1, p2⟩ := c1 _ (c2 g hg.1)
    have hu := mul_mem hg (inv_mem (pT p hp))
    obtain ⟨k, hk⟩ := key _ hu (by simp [p2])
    have hv := mul_mem hu (inv_mem (z5 k))
    refine ⟨_, ⟨hv, (xg _ hv.1 (by simp [p2, z1])).2 (by rw [Prod.snd_mul, Prod.fst_mul, hk, ← z2]; simp)⟩, ?_⟩
    simpa [mul_assoc] using (commute_zp_right (Commute.refl n.m) k).symm.mul_left p1
end PadicSections.GrothendieckTeichmullerTheory.X
