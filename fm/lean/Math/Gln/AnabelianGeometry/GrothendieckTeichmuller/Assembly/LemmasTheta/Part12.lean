import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part13
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
theorem isClusterTwist_cus_profinitePathMap_clc (a : SurfaceSideData D ι y) (i : Option D.Gr) {t : ℂ} {ε : ℝ}
    (hw : puncturedDiscsInSurface D ι (i.map Subtype.val) (t, ε)) (γ : C(unitInterval, FormSurface ι D.SurfaceFormSet))
    (hγ : ∀ s, (γ s).1 = tb ι (i.map Subtype.val) t (ε * unitCirclePoint₂ s)) :
    IsClusterTwist (cuspCondition₂ none (i.map some)) (a.f1 (γ 0)) (profinitePathMap a.f1 (curveClass₂ γ)) := by
  obtain ⟨F, e, hF⟩ := sd1 a
  have p : 0 < ε := hw.1
  have H := fun η h1 h2 => ((inS D ι _ _).1 (hw.2.self_of_nhds η h1 h2)).2.1
  have h1 : ∀ s j, (F.comp γ s).1 (some j) = j.1.eval₂ ι t := fun s j => by
    rw [ContinuousMap.comp_apply, (hF _).2, hγ]; rfl
  rw [e, profinitePathMap_comp, profinitePathMap_clc_eq_clc_comp]
  cases i with
  | none =>
    refine isT_out (F.comp γ) _ (ε : ℂ)⁻¹ h1 (fun s => by
      rw [ContinuousMap.comp_apply, (hF _).1, hγ, ← mul_inv]; rfl) fun j => ?_
    by_contra! c
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg p.le] at c
    have q := (inv_pos.2 p).trans_le c
    exact H (j.1.eval₂ ι t)⁻¹ (inv_ne_zero (norm_pos_iff.1 q))
      (by rw [norm_inv]; exact inv_le_of_inv_le₀ p c) j.1 j.2 (inv_inv _)
  | some i =>
    refine isT_in i (F.comp γ) _ ε h1 (fun s => by
      rw [ContinuousMap.comp_apply, (hF _).1, hγ]; rfl) fun j ne => ?_
    by_contra! c
    rw [Complex.norm_real, Real.norm_of_nonneg p.le] at c
    refine H _ (sub_ne_zero.2 fun q => ne ?_) c j.1 j.2 (add_sub_cancel _ _)
    exact Option.some.inj ((F.comp γ 0).2 (by rw [h1, h1]; exact q))
theorem me1_of (h : AssemblyPremises) : MeridianConjugacyClass := by
  intro K _ ι d f h1 h2 h3 h4 h5 D y a ty g _
  have pc := ((h.xc K ι d f h1 h2 h3 h4 h5).2 D y ty).2.1
  have l := h.lib
  obtain ⟨Z, hZ, hG⟩ := exists_finite_puncturedDiscsInSurface g a.b
  have : Finite ↥(Z ∪ ι '' D.S) := hZ.union (D.S.finite_toSet.image ι)
  have : Nontrivial D.S := ⟨⟨0, (D.sl _ D.mem.2.2.2.2.1).1⟩, ⟨1, (D.sl _ D.mem.2.2.2.2.2).1⟩, by simp⟩
  let c : PlaneConfiguration ↥(Z ∪ ι '' D.S) := ⟨Subtype.val, Subtype.val_injective⟩
  let j : D.S ↪ ↥(Z ∪ ι '' D.S) := ⟨fun x => ⟨ι x.1, Or.inr ⟨_, x.2, rfl⟩⟩, fun _ _ e =>
    Subtype.ext (ι.injective (congrArg Subtype.val e))⟩
  obtain ⟨s, hs, jn⟩ := exists_section_puncturedDiscsInSurface (D := D) (ι := ι) g c fun t => hG _ fun q => t.2 ⟨⟨_, Or.inl q⟩, rfl⟩
  obtain ⟨F, hF⟩ := exists_circle_family_puncturedDiscsInSurface (D := D) (ι := ι) g
  have cn := (l.b.cn _).2.2 c
  obtain ⟨x⟩ := cn.nonempty
  let ψ := F.curry 0
  have e1 : ∀ w, F (1, w) = ψ w := fun w => Subtype.ext (by
    change _ = (F (0, w)).1
    rw [hF, hF]; simp [circle_param_zero₂, circle_param_one₂])
  let γ : C(unitInterval, FormSurface ι D.SurfaceFormSet) := F.comp ⟨fun r => (r, s x), by fun_prop⟩
  have gm : curveClass₂ γ ∈ ProfiniteFundamentalGroup (γ 0) := clc_mem_profiniteFundamentalGroup γ rfl (e1 _)
  have key : ∀ u, IsMeridianOfCurve a g u ↔ ∃ π ∈ P a.b (γ 0), u = a.Φ (π⁻¹ * curveClass₂ γ * π) := fun u => by
    constructor
    · rintro ⟨t, ε, p, q1, q2, ⟨δ, _, hδ, π, hπ, rfl, -⟩, rfl⟩
      let w : {w // puncturedDiscsInSurface D ι g w} := ⟨(t, ε), q1, q2⟩
      obtain ⟨t', jt⟩ := jn w
      obtain ⟨r⟩ := jt.trans ((cn.joined t' x).map s.continuous)
      have eδ : ∀ r, δ r = F (r, w) := fun r => Subtype.ext (by rw [hF, (hδ r).1])
      have := hty l.ta.homotopy_holds F ψ (fun _ => rfl) e1 δ γ eδ (fun _ => rfl) (cls_mem r)
      rw [eδ] at hπ
      refine ⟨_, P.mul (P.map ψ (cls_mem r)) hπ, ?_⟩
      rw [eq_inv_mul_of_mul_eq this]; congr 1; group
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨_, _, _, (s x).2.1, (s x).2.2, ⟨γ, γ, fun r => ⟨hF _ _, hF _ _⟩, π, hπ, rfl, rfl⟩, rfl⟩
  obtain ⟨F0, e0, hF0⟩ := sd0 a
  have f0 : ∀ r t, a.f0 (F (r, s t)) = inc (forgetConfiguration j c) (fill j c t) := fun r t => by
    rw [e0]
    refine congrArg mk (Subtype.ext (funext ?_))
    rintro (_ | i)
    · rw [(hF0 _).1, hF]; exact hs t
    · exact (hF0 _).2 i
  have k0 : ∀ p, profinitePathMap (fg .some) (profinitePathMap a.f0 p) = 1 := fun p => by
    rw [← profinitePathMap_comp]
    refine gmap_eq_one_of_const _ (mk (forgetConfiguration j c)) (fun z => ?_) p
    rw [e0]
    exact congrArg mk (Subtype.ext (funext fun i => (hF0 z).2 i))
  refine ⟨⟨_, (key _).2 ⟨_, cls_mem (pc.joined _ _).somePath, rfl⟩⟩, fun u hu => ?_⟩
  obtain ⟨π, hπ, rfl⟩ := (key u).1 hu
  refine ⟨Phi_conj_mem_H a hπ gm, ?_, fun u' => ?_, ?_, fun q hq => ?_⟩
  · have : profinitePathMap a.f0 (curveClass₂ γ) = 1 := by
      rw [profinitePathMap_clc_eq_clc_comp, ← cls_eq (Path.refl (inc _ (fill j c x))) (a.f0.comp γ) fun r => (f0 r x).symm, cls_refl]
    rw [Φ0, map_mul, map_mul, this]; simp
  · rw [key]
    constructor
    · rintro ⟨π', hπ', rfl⟩
      refine ⟨a.Φ (π'⁻¹ * π), ⟨_, mem_Pi.2 (P.mul (P.inv hπ') hπ), rfl⟩, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨_, P.mul hπ (P.inv (mem_Pi.1 hk)), ?_⟩
      change a.Φ k * _ * (a.Φ k)⁻¹ = _
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
  · rintro i rfl
    rw [Φ1, map_mul, map_mul, map_inv]
    exact isT_mv' (isClusterTwist_cus_profinitePathMap_clc a i (s x).2 γ fun r => hF _ _) (P.map a.f1 hπ)
  · rw [← kr_some_eq_pu_none l] at hq
    have m := mem_Pi.1 (pi_mv hq.1 (P.map a.f0 hπ))
    rw [show a.f0 (γ 0) = _ from f0 0 x] at m
    obtain ⟨z0, hz0, e⟩ := (l.b.ex _ (forgetConfiguration j c) _ _).surjOn ⟨m, by
      rw [map_mul, map_mul, map_inv, k0, show profinitePathMap (fg .some) q = 1 from hq.2]; simp⟩
    obtain ⟨z, hz, rfl⟩ := (l.b.fi _ _ j c x x).1 hz0
    have hz' := P.map s hz
    refine ⟨_, Phi_conj_mem_H a hπ (mem_Pi.2 (P.map ψ hz')), Commute.map (commute_inv_conj
      (hty l.ta.homotopy_holds F ψ (fun _ => rfl) e1 γ γ (fun _ => rfl) (fun _ => rfl) hz') π) a.Φ, ?_⟩
    have : profinitePathMap a.f0 (profinitePathMap ψ (profinitePathMap s z)) = profinitePathMap (inc _) (profinitePathMap (fill j c) z) := by
      rw [← profinitePathMap_comp, ← profinitePathMap_comp, ← profinitePathMap_comp]; congr 2; exact ContinuousMap.ext (f0 0)
    rw [Φ0, map_mul, map_mul, this, e, map_inv]; group
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
