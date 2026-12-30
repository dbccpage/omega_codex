import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open UpperHalfPlane
namespace PadicSections.GrothendieckTeichmullerTheory.R

private def tau (K : Type) : C(X K, ℍ) := ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩

private def sec {K : Type} (x : X K) : C(ℍ, X K) :=
  ⟨fun t => ⟨(t, x.1.2), x.2⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

private def ret (z : X Unit) : C(X Unit, MovingPointFibre z ()) :=
  ⟨fun y => ⟨⟨(z.1.1, y.1.2), y.2⟩, rfl, fun _ h => (h rfl).elim⟩,
    ((continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

private def mix (K : Type) : C(ℍ × X K, X K) :=
  ⟨fun w => ⟨(w.1, w.2.1.2), w.2.2⟩,
    (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

private theorem cls_H {a b : ℍ} (h : a = b) (p : Path a b) : cls p = 1 := by
  subst h
  rw [cls_hom (SimplyConnectedSpace.paths_homotopic p (Path.refl a)), cls_refl]

private theorem fac (e : El) (K : Type) [Finite K] (x : X K) :
    (fg .inl).comp (e.Wm K) = (((fg .inl).comp (e.Wm K)).comp (sec x)).comp (tau K) := by
  refine ContinuousMap.ext fun y => ?_
  obtain ⟨a, ha, ea⟩ := e.cov.rep K y
  obtain ⟨b, hb, eb⟩ := e.cov.rep K (sec x (tau K y))
  simp only [ContinuousMap.comp_apply]
  rw [ea, eb, fg_mk, fg_mk]
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  change a.1 (.inl k) = b.1 (.inl k)
  rw [ha, hb]; rfl

private theorem loop (z : X Unit) (p : Path z z) :
    cls p = profinitePathMap (fb z ()) (profinitePathMap (ret z) (cls p)) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map (tau Unit).continuous) (Path.refl _)
  have h : ((p.map (tau Unit).continuous).prod p).Homotopic ((Path.refl _).prod p) :=
    ⟨Path.Homotopic.prodHomotopy H (Path.Homotopy.refl p)⟩
  have h2 := cls_hom (h.map (mix Unit))
  rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  exact (cls_congr _ _ fun _ => rfl).trans (h2.trans (cls_congr _ _ fun _ => rfl))

private theorem onto (z : X Unit) : profinitePathMap (fb z ()) '' ProfiniteFundamentalGroup (fb0 z ()) = ProfiniteFundamentalGroup z := by
  ext g
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact mem_Pi.2 (P.map (fb z ()) (mem_Pi.1 hr))
  · intro hg
    have hg' := mem_Pi.1 hg
    refine ⟨profinitePathMap (ret z) g, mem_Pi.2 (P.map (ret z) hg'), ?_⟩
    exact (P.eqOn (f := id) (g := fun g => profinitePathMap (fb z ()) (profinitePathMap (ret z) g)) continuous_id
      ((profinitePathMap _).continuous.comp (profinitePathMap _).continuous) (loop z) hg').symm

theorem rc_e0 (_l : BaseFacts) : E0 := by
  intro e K _ x x'
  refine ⟨fun h p hp => ?_, fun z => ⟨by rw [El.R2, onto], onto z⟩, fun K' _ j => ?_⟩
  · have h1 : profinitePathMap (tau K) p = 1 :=
      P.eqOn (f := profinitePathMap (tau K)) (g := fun _ => 1) (profinitePathMap _).continuous continuous_const
        (fun q => by rw [gmap_cls_eq_cls_map]; exact cls_H h _) hp
    rw [El.w, ← profinitePathMap_comp, fac e K x, profinitePathMap_comp, h1, map_one]
  · let s : C(X K, X K') := ⟨fun z => ⟨(z.1.1, z.1.2 ∘ j),
        fun i => z.2.1 (j i), fun i k hik => z.2.2 (j i) (j k) (j.injective.ne hik)⟩,
      ((tau K).continuous.prodMk (continuous_pi fun i => (continuous_apply (j i)).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
    refine ⟨s, fun z => ⟨rfl, rfl⟩, ContinuousMap.ext fun y => ?_⟩
    obtain ⟨a, ha, ea⟩ := e.cov.rep K y
    obtain ⟨b, hb, eb⟩ := e.cov.rep K' (s y)
    simp only [ContinuousMap.comp_apply]
    rw [ea, eb, fg_mk]
    congr 1
    refine Subtype.ext (funext fun k => ?_)
    change a.1 (sb j k) = b.1 k
    rw [ha, hb]
    cases k <;> rfl

end PadicSections.GrothendieckTeichmullerTheory.R
