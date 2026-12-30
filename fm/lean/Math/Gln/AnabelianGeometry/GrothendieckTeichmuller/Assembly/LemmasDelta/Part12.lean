import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part09

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open Polynomial

theorem mk_aff {I : Type} (a b : PlaneConfiguration I) (c d : ℂ) (h : ∀ i, b.1 i = c * a.1 i + d) : mk a = mk b := by
  by_cases hc : c = 0
  · rcases isEmpty_or_nonempty I with e | ⟨⟨i⟩⟩
    · exact Quotient.sound ⟨1, 0, one_ne_zero, fun i => e.elim i⟩
    · refine Quotient.sound ⟨1, b.1 i - a.1 i, one_ne_zero, fun k => ?_⟩
      rw [b.2 (a₁ := k) (a₂ := i) (by rw [h, h, hc, zero_mul, zero_mul])]; ring
  · exact Quotient.sound ⟨c, d, hc, h⟩

theorem rep_aff {X I : Type} [TopologicalSpace X] {l l' : C(X, M I)} {h h' : X → I → ℂ} (r : Rep l h) (r' : Rep l' h')
    (e : ∀ x, ∃ c d, ∀ i, h' x i = c * h x i + d) : l = l' := ContinuousMap.ext fun x => by
  obtain ⟨a, e1, t⟩ := r x
  obtain ⟨a', e2, t'⟩ := r' x
  obtain ⟨c, d, H⟩ := e x
  rw [t, t']; exact mk_aff a a' c d fun i => by rw [e1, e2, H]

theorem sm_holds₂ : TuplesGivingSameMap := by
  rintro m B K L _ _ _ s Fo a I _ g g' c δ b b' H _ _ ⟨-, -, _, _, _, ⟨u, φ, ψ, hu, r1, r2, rfl⟩, ⟨γ, t1, rfl⟩,
    ⟨η, t2, rfl⟩, rfl⟩ ⟨-, -, _, _, _, ⟨u', φ', ψ', hu', r1', r2', rfl⟩, ⟨γ', t1', rfl⟩, ⟨η', t2', rfl⟩, rfl⟩
  obtain rfl := rep_aff r1 r1' fun x => ⟨_, _, H _ _⟩
  obtain rfl := rep_aff r2 r2' fun x => ⟨_, _, H _ _⟩
  obtain rfl := rep_aff t1 t1' fun x => ⟨_, _, H _ _⟩
  obtain rfl := rep_aff t2 t2' fun x => ⟨_, _, H _ _⟩
  rw [s.gau.1.aff I u u' ((map_rationalPoint_eq_pt r1 a.hy.1 hu).symm.trans (map_rationalPoint_eq_pt r1' a.hy.1 hu'))]

theorem arc_of {K L I : Type} [Field K] [Field L] [Algebra K L] {Fo : Set (SurfaceForm₂ K)} {g : Option I → SurfaceForm₂ K} {ι : K →+* ℂ}
    {κ : L →+* ℂ} (e : κ.comp (algebraMap K L) = ι) {α : L} {d : ℕ} (h : IsFormTuple d Fo g) {r : ℂ} (r0 : r ≠ 0) {b : I ↪ L}
    (hb : ∀ i, b i = fv (algebraMap K L) (g (some i)) (α, α ^ d)) {u : I}
    (h0 : fv (algebraMap K L) (g none - g (some u)) (α, α ^ d) = 0)
    (h1 : algebraMap K L (g none - g (some u)).1 * α ^ d + aeval α (derivative (g none - g (some u)).2.2) ≠ 0)
    (hr : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → ∀ f ∈ Fo, fv ι f (arc (κ α) r d z) ≠ 0) :
    Arc (fun z o => fv ι (g o) (arc (κ α) r d z)) u 1 := by
  refine ⟨(continuous_pi fun i => (fv_continuous_complex ι (g i)).comp (by unfold arc; fun_prop)).continuousOn,
    fun z hz z0 => injective_fv_of_li_complex h ι (hr z hz z0), ?_, ?_⟩
  · have := (cf κ b).2
    rw [cf_eq_fv_arc_endpoint (g := g ∘ some) e r hb] at this
    simpa using this
  generalize hf : g none - g (some u) = f at h0 h1
  subst e
  let p : L[X] := (C (algebraMap K L f.1) * X + C (algebraMap K L f.2.1)) * C (α ^ d) + f.2.2.map (algebraMap K L)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show p.IsRoot α by simpa [p, fv, eval_map] using h0)
  have q0 : q.eval α ≠ 0 := by
    have := congrArg (fun t => (derivative t).eval α) hq
    simp only [p, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_map, derivative_sub] at this
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_zero, eval_one, eval_map_algebraMap] at this
    intro t
    exact h1 (by rw [t] at this; linear_combination this)
  refine ⟨fun z => r * q.eval₂ κ (κ α + r * z), (continuous_const.mul ((Polynomial.continuous_eval₂ q κ).comp
    (by fun_prop))).continuousOn, ?_, fun z _ => ?_⟩
  · simpa [eval₂_at_apply, r0] using q0
  · have := congrArg (eval₂ κ (κ α + r * z)) hq
    simp only [p, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_sub, eval₂_map, map_pow κ] at this
    rw [← fv_sub_eq_sub, hf]
    simp only [fv, arc, RingHom.comp_apply]
    rw [this]; ring

theorem sw_holds₂ : SingleEntryChange := by
  rintro lim al mv m B K L _ _ _ s Fo a I _ g u j b h ju ji _ _ ⟨l1, v1, c1, r1, r1', m1, a1, a1', rfl⟩
    ⟨l2, v2, c2, r2, r2', m2, a2, a2', rfl⟩
  have h0 : fv (algebraMap K L) (g none - g (some u)) (s.α, s.α ^ s.d) = 0 := by
    rw [fv_sub_eq_sub, ← ju]; exact sub_eq_zero.2 ((v2 u).symm.trans (v1 u))
  have h1 := (al m B K L s).2.1 _ (fun e => a.b.2 _ (h.2 none (some u) (by simp)) (by rw [e]; simp [fv]))
    ((natDegree_sub_le_of_le (h.1 none) (h.1 (some u))).trans (max_self _).le) h0
  have A1 := arc_of (κ := s.ι) rfl h a.hr.1 v1 h0 h1 fun z hz z0 f hf => (a.hr.2.2 z hz z0 f hf).1
  have A2 := arc_of a.ext h a.hr.2.1 v1 h0 h1 fun z hz z0 f hf => (a.hr.2.2 z hz z0 f hf).2
  have ex : ∀ {f : ℂ → Option I → ℂ}, Arc f u 1 → ∃ z, Cv (fun t => f (unitCirclePoint₂ t)) z := fun {f} A => by
    have mb : ∀ t : ℝ, unitCirclePoint₂ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by simp [norm_unitCirclePoint₂]
    exact ⟨_, mk.comp ⟨fun t : unitInterval => ⟨f (unitCirclePoint₂ t), A.inj _ (mb t) (norm_ne_zero_iff.1 (by simp [norm_unitCirclePoint₂]))⟩,
      Continuous.subtype_mk (A.cont.comp_continuous (continuous_unitCirclePoint₂.comp continuous_subtype_val) fun t => mb t.1) _⟩,
      fun t => ⟨_, rfl, rfl⟩, rfl⟩
  obtain ⟨z, hz⟩ := ex A1
  obtain ⟨z', hz'⟩ := ex A2
  obtain ⟨⟨c, hc, -⟩, H, -⟩ := mv m B K L s Fo a _ g h
  let n : PlaneConfiguration (Option I) := ⟨_, injective_fv_of_li_complex h s.i a.b.2⟩
  let n' : PlaneConfiguration (Option I) := ⟨_, injective_fv_of_li_complex h s.σ a.b'.2⟩
  obtain ⟨mc, ov⟩ := H c n n' hc rfl rfl
  exact lim m B s.sys I u 1 _ _ j n n' c z z' c1 c2 r1 r2 r1' r2' one_pos A1 A2 ju ji
    (by rw [← a.hy.2.2.1]) (by rw [← a.hy.2.2.2]) mc hz hz' (a.fix _ g c z z' h hc hz hz')
    ((mv m B K L s Fo a _ _ l1).2.1 c1 (forgetConfiguration .some n) (forgetConfiguration .some n') m1 rfl rfl).1 (ov I .some c1 m1)
    ((mv m B K L s Fo a _ _ l2).2.1 c2 (forgetConfiguration j n) (forgetConfiguration j n') m2 rfl rfl).1 (ov I j c2 m2) a1 a1' a2 a2'

end PadicSections.GrothendieckTeichmullerTheory.X.D
