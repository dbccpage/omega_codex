import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part03
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
theorem one {p} (h : X.One p) {m B K L} [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L) (ι : K →+* ℂ) :
    p K ι s.d (minpoly K s.α) := by
  have hi : IsIntegral K s.α := by
    by_contra e
    have := s.hd.2.2
    rw [minpoly.eq_zero e] at this; simp at this
  exact h K ι _ _ s.hd.1 (minpoly.monic hi) (minpoly.irreducible hi) s.hd.2.2 s.spl
theorem un (l : BaseFacts) {m B} (s : Sys m B) : P1.IsTwoMulAddOneUnit m := by
  obtain ⟨k, hk⟩ := l.lu m B s
  exact ⟨k, by rw [(l.p1.zp ProfiniteInt₃ ProfiniteInt₃ k).2.2.2.2.2.2.2.2.1, l.p1.zh.2.1]; exact hk (ProfiniteGrp.of ProfiniteInt₃) (zi 1)⟩
section
variable {P Q : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q]
theorem lp_map (l : BaseFacts) (f : P →ₜ* Q) (g m) : f (lp g m) = lp (f g) m := ((l.p1.zp P Q g).2.2.1 f m).2
theorem lp_conj₃ (l : BaseFacts) (c g : P) (m) : lp (c * g * c⁻¹) m = c * lp g m * c⁻¹ := by
  rw [lp, lp, (l.p1.zp P P g).2.2.2.1]; group
theorem lp_mem (l : BaseFacts) {H : Subgroup P} (hc : IsClosed (H : Set P)) {g} (h : g ∈ H) (m) : lp g m ∈ H := by
  have : zp g m ∈ H := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by simpa using h)) hc
    ((l.p1.zp P P g).2.2.2.2.2.2.2.1.le ⟨m, rfl⟩)
  exact H.mul_mem (H.mul_mem this this) h
end
theorem ee_conj₂ (E : Fam) {A B C : Type} (x y : G (M A) × G (M B) × G (M C)) :
    ee E (x * y * x⁻¹) = ee E x * ee E y * (ee E x)⁻¹ := by simp [ee]
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {y : K × K}
theorem fv_ne_zero_of_typ (typ : D.IsGenericBasePoint y) (ι : K →+* ℂ) : ∀ g ∈ D.SurfaceFormSet, fv ι g (ι y.1, ι y.2) ≠ 0 := fun g hg e =>
  typ.1 g hg (ι.injective (by simpa [fv, eval₂_at_apply] using e))
theorem eventually_fv_tb_ne_zero (typ : D.IsGenericBasePoint y) (ι : K →+* ℂ) (g : Option K[X]) (hg : g.getD 0 ∈ D.Gr) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ t' in 𝓝 (ι y.1), ∀ η, η ≠ 0 → ‖η‖ ≤ ε → ∀ h ∈ D.SurfaceFormSet, fv ι h (tb ι g t' η) ≠ 0 := by
  have tS := ((inS D ι _ _).1 (fv_ne_zero_of_typ typ ι)).1
  have ce : ∀ q : K[X], Continuous fun t => q.eval₂ ι t := fun q => q.continuous_eval₂ ι
  have e1 : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), ∀ x ∈ D.S, z.1 ≠ ι x := (eventually_all_finset _).2 fun x hx =>
    ContinuousAt.eventually_ne (by fun_prop) (tS x hx)
  have : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), z.2 ≠ 0 → ∀ h ∈ D.SurfaceFormSet, fv ι h (tb ι g z.1 z.2) ≠ 0 := by
    rcases g with _ | g
    · have e2 : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), ∀ x ∈ D.Gr, z.2 * x.eval₂ ι z.1 ≠ 1 :=
        (eventually_all_finset _).2 fun x hx =>
          ContinuousAt.eventually_ne (by have := ce x; fun_prop) (by simp)
      have e3 : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), ∀ x ∈ D.Pl, z.1 - z.2 * x.2.eval₂ ι z.1 ≠ ι x.1 :=
        (eventually_all_finset _).2 fun x hx =>
          ContinuousAt.eventually_ne (by have := ce x.2; fun_prop) (by simpa using tS _ (D.sl _ hx).1)
      filter_upwards [e1, e2, e3] with z e1 e2 e3 h
      refine (inS D ι _ _).2 ⟨e1, fun x hx e => e2 x hx ?_, fun x hx e => e3 x hx ?_⟩
      · rw [← e]; exact mul_inv_cancel₀ h
      · simp only [Option.elim] at e; field_simp at e; linear_combination e
    · have e2 : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), ∀ x ∈ D.Gr, x ≠ g → g.eval₂ ι z.1 + z.2 - x.eval₂ ι z.1 ≠ 0 :=
        (eventually_all_finset _).2 fun x hx => eventually_imp_distrib_left.2 fun ne =>
          ContinuousAt.eventually_ne (by have := ce x; have := ce g; fun_prop) fun e => tS y.1
            (D.gg g hg x hx ne.symm _ (ι.injective (by simpa [eval₂_at_apply] using e))) rfl
      have e3 : ∀ᶠ z : ℂ × ℂ in 𝓝 (ι y.1, 0), ∀ x ∈ D.Pl, ¬ x.2.IsRoot x.1 →
          x.2.eval₂ ι z.1 - (z.1 - ι x.1) * (g.eval₂ ι z.1 + z.2) ≠ 0 :=
        (eventually_all_finset _).2 fun x hx => eventually_imp_distrib_left.2 fun ne =>
          ContinuousAt.eventually_ne (by have := ce x.2; have := ce g; fun_prop) fun e =>
            (typ.2 x hx ne).1 g hg (ι.injective (by simpa [eval₂_at_apply, sub_eq_zero] using e))
      filter_upwards [e1, e2, e3] with z e1 e2 e3 h
      have e4 : ∀ x ∈ D.Gr, g.eval₂ ι z.1 + z.2 ≠ x.eval₂ ι z.1 := fun x hx e => by
        by_cases c : x = g
        · exact h (by simpa [c] using e)
        · exact e2 x hx c (sub_eq_zero.2 e)
      refine (inS D ι _ _).2 ⟨e1, e4, fun x hx e => ?_⟩
      simp only [Option.elim] at e
      by_cases c : x.2.IsRoot x.1
      · obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 c
        refine mul_ne_zero (sub_ne_zero.2 (e1 _ (D.sl _ hx).1)) (sub_ne_zero.2 (e4 q ((D.sl _ hx).2.2 q hq))) ?_
        rw [hq] at e; simp at e; linear_combination e
      · exact e3 x hx c (by linear_combination -e)
  rw [nhds_prod_eq, eventually_prod_iff] at this
  obtain ⟨pa, ha, pb, hb, H⟩ := this
  filter_upwards [ev_rad (mem_nhdsWithin_of_mem_nhds hb), self_mem_nhdsWithin] with ε hε (ε0 : 0 < ε)
  filter_upwards [ha] with t ht η h0 h1 using H ht (hε η h0 (by linarith)) h0
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X MeridianAsymptotics
theorem xm_and_xm_prime_of_pm_km_me1 (pm : AssemblyPremises) (hkm : AssemblyAuxiliarySecond) (hme : MeridianConjugacyClass) : LoopAuxiliaryProperty ∧ XM' := by
  have x : XM' := by
    intro m B K L _ _ _ s D y a a' typ o
    have hg : (o.map Subtype.val).getD 0 ∈ D.Gr := by cases o; exacts [D.mem.1, Subtype.property _]
    obtain ⟨v, v', hv, hv', e⟩ := hkm m B K L s D y a a' typ _ hg
    filter_upwards [eventually_fv_tb_ne_zero typ s.i _ hg, eventually_fv_tb_ne_zero typ s.σ _ hg, self_mem_nhdsWithin] with θ t t' θ0 p p' u h h'
    have eu : ∀ ι, u ι = fun x => tb ι (o.map Subtype.val) (ι y.1) (θ * unitCirclePoint₂ x) := fun ι => by
      ext1 x; cases o <;> simp [u, tb, eval₂_at_apply]
    rw [eu] at h h'
    obtain ⟨c, hc, ec⟩ := (((one hme s s.i D y a typ _ hg).2 v hv).2.2.1 _).1 ⟨_, θ, p, θ0, t, h, rfl⟩
    obtain ⟨c', hc', ec'⟩ := (((one hme s s.σ D y a' typ _ hg).2 v' hv').2.2.1 _).1 ⟨_, θ, p', θ0, t', h', rfl⟩
    refine ⟨ee s.E c * c'⁻¹, a'.H.mul_mem ((pm.xk m B K L s D y a a' typ).1.le ⟨c, hc, rfl⟩) (a'.H.inv_mem hc'), ?_⟩
    rw [ec, ec', ee_conj₂, e, lp_conj₃ pm.lib]; group
  refine ⟨fun m B K L _ _ _ s D y a a' typ => ?_, x⟩
  filter_upwards [x m B K L s D y a a' typ (some ⟨_, D.mem.2.2.1⟩)] with θ H
  rintro _ _ ⟨p, h, rfl⟩ ⟨p', h', rfl⟩
  exact H p p' (by simpa using h) (by simpa using h')
theorem assembly_x3 (pm : AssemblyPremises) (hu3 : U3) (hkf : AssemblyAuxStatementA) : X3 := by
  intro m B K L _ _ _ s D y a a' typ x hx hF
  filter_upwards [one hu3 s s.i D y a typ ⟨x, hx⟩ hF, one hu3 s s.σ D y a' typ ⟨x, hx⟩ hF] with θ h h'
  filter_upwards [h, h'] with ρ h h' c n c' n' hc hc'
  obtain ⟨z, hz⟩ := (pm.lib.p1.uni D.GG m (un pm.lib s.sys)).1.2 (ee s.E c)
  obtain ⟨ν, hν⟩ := (pm.lib.p1.uni _ m (un pm.lib s.sys)).1.2 (s.E _ n.2.1)
  obtain ⟨k, hk, e1, e2⟩ := (h' c' n' hc').2.2 z ν
    ((hkf m B K L s D y a a' typ c _ z ν hz.symm hν.symm).1 ⟨x, hx⟩ hF (h c n hc).2.1)
  refine ⟨k, hk, by rw [← e1, lp_conj₃ pm.lib, ← hz], ?_⟩
  rw [← e2, lp_conj₃ pm.lib, show lp ν m = _ from hν]; rfl
theorem assembly_u3 (_pm : AssemblyPremises) (h3 : T3) (htu : TubeProperty) : U3 := by
  intro K _ ι d f hd hm hi hn spl D y a typ x hF
  filter_upwards [h3 K ι d f hd hm hi hn spl D y a typ x hF] with θ h
  filter_upwards [h] with ρ h c n hc
  obtain ⟨h1, h2⟩ := h c n hc
  refine ⟨?_, h1, fun z ν hz => ?_⟩
  · obtain ⟨_, _, ⟨γ, δ, hγ, π, hπ, -, rfl⟩, -, rfl⟩ := hc
    exact Phi_conj_mem_H a hπ (clc_mem_profiniteFundamentalGroup δ (Subtype.ext (by rw [(hγ 0).1, (hγ 0).2]; simp [circle_param_zero₂]))
      (Subtype.ext (by rw [(hγ 0).1, (hγ 1).2]; simp [circle_param_zero₂, circle_param_one₂])))
  obtain ⟨k, hk, e⟩ := htu K ι d f hd hm hi hn spl D y a typ (some (rr d x.1)) _ _ z c
    ⟨hF.1, hF.2.1, x, x + 1, by simp, hF.2.2.1, hF.2.2.2⟩ hz.1 h1.1
  have k1 : k.2.1 ∈ ProfiniteFundamentalGroup (a.f1 a.b) := by obtain ⟨p, hp, rfl⟩ := hk; exact pi_map _ hp
  obtain ⟨k', hk', c', e'⟩ := h2 (k.2.1 * ν * k.2.1⁻¹) (fun i hi => isT_mv (hz.2.1 i hi) (mem_Pi.1 k1))
    (by rw [e]; exact hz.2.2.conj k.2.1)
  refine ⟨k' * k, a.H.mul_mem hk' hk, ?_, ?_⟩
  · calc _ = k' * (k * z * k⁻¹) * k'⁻¹ := by group
      _ = c := by rw [← e, c'.eq]; group
  · rw [← e']; simp [mul_assoc]
theorem eh_of_er (_pm : AssemblyPremises) (her : RootAuxiliaryProperty) : AssemblyAuxiliaryFirst := by
  intro m B K L _ _ _ s D y a a' typ
  obtain ⟨u, h⟩ := her m B s.sys
  have : ∀ (I : Type) [Finite I] (g : I → SurfaceForm₂ K) φ φ', Rep φ (fun (z : FormSurface s.i D.SurfaceFormSet) i => fv s.i (g i) z.1) →
      Rep φ' (fun (z : FormSurface s.σ D.SurfaceFormSet) i => fv s.σ (g i) z.1) → GroupComparisonOnRoots m s.E (φ a.b) (φ' a'.b) := by
    intro I _ g φ φ' r r'
    obtain ⟨c, hc, e⟩ := r a.b
    obtain ⟨c', hc', e'⟩ := r' a'.b
    have v : ∀ (ι : K →+* ℂ) i, fv ι (g i) (ι y.1, ι y.2) = ι (fv (RingHom.id K) (g i) y) := fun ι i => by
      simp [fv, eval₂_at_apply]
    simp only [a.hb, v] at hc
    simp only [a'.hb, v] at hc'
    let t : I ↪ K := ⟨fun i => fv (RingHom.id K) (g i) y, fun i j e => c.2 (by rw [hc]; exact congrArg s.i e)⟩
    rw [e, e', show c = cf s.i t from Subtype.ext hc, show c' = cf s.σ t from Subtype.ext hc']
    exact h K _ _ _ s.pre I t
  exact ⟨u, this _ _ _ _ a.rep.1 a'.rep.1, this _ _ _ _ a.rep.2.1 a'.rep.2.1, this _ _ _ _ a.rep.2.2 a'.rep.2.2⟩
end PadicSections.GrothendieckTeichmullerTheory.Y
