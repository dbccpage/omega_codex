import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part02

noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
section
variable {K : Type} [Field K] {I J : Type}

theorem fv_sub_eq_sub {R : Type} [Field R] (ι : K →+* R) (g h : SurfaceForm₂ K) (z : R × R) :
    fv ι (g - h) z = fv ι g z - fv ι h z := by
  simp only [fv, Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub]; ring

theorem ringHom_fv_eq {R S : Type} [Field R] [Field S] (ι : K →+* R) (κ : R →+* S) (g : SurfaceForm₂ K) (z : R × R) :
    κ (fv ι g z) = fv (κ.comp ι) g (κ z.1, κ z.2) := by
  simp only [fv, map_add, map_mul, hom_eval₂, RingHom.comp_apply]

theorem fv_continuous_complex (ι : K →+* ℂ) (g : SurfaceForm₂ K) : Continuous (fv ι g) := by
  have := (Polynomial.continuous_eval₂ g.2.2 ι).comp (continuous_fst (X := ℂ) (Y := ℂ))
  exact Continuous.add (by fun_prop) this

theorem injective_fv_of_li_complex {d : ℕ} {Fo : Set (SurfaceForm₂ K)} {g : I → SurfaceForm₂ K} (h : IsFormTuple d Fo g) (ι : K →+* ℂ) {z : ℂ × ℂ}
    (hz : ∀ f ∈ Fo, fv ι f z ≠ 0) : Function.Injective fun i => fv ι (g i) z := by
  intro i j e
  by_contra ne
  exact hz _ (h.2 i j ne) (by rw [fv_sub_eq_sub]; exact sub_eq_zero.2 e)

theorem exists_rep_sf_fv_of_li {d : ℕ} {Fo : Set (SurfaceForm₂ K)} {g : I → SurfaceForm₂ K} (h : IsFormTuple d Fo g) (ι : K →+* ℂ) :
    ∃ φ : C(FormSurface ι Fo, M I), Rep φ (fun z i => fv ι (g i) z.1) :=
  ⟨ModuliMapOfInjective (fun z i => fv ι (g i) z.1)
    (continuous_pi fun i => (fv_continuous_complex ι (g i)).comp continuous_subtype_val) (fun z => injective_fv_of_li_complex h ι z.2),
    fun z => ⟨⟨_, injective_fv_of_li_complex h ι z.2⟩, rfl, rfl⟩⟩

variable {Y : Type} [TopologicalSpace Y]

theorem eq_mk_of_rep {l : C(Y, M I)} {h : Y → I → ℂ} (H : Rep l h) (y : Y) (a : PlaneConfiguration I) (ha : a.1 = h y) :
    l y = mk a := by
  obtain ⟨b, hb, e⟩ := H y
  rw [e]; exact congrArg mk (Subtype.ext (hb.trans ha.symm))

theorem rep_unique₂ {l l' : C(Y, M I)} {h : Y → I → ℂ} (H : Rep l h) (H' : Rep l' h) : l = l' := by
  ext y
  obtain ⟨b, hb, e⟩ := H' y
  rw [e]; exact eq_mk_of_rep H y b hb

theorem rep_fg_comp (j : J ↪ I) {l : C(Y, M I)} {h : Y → I → ℂ} (H : Rep l h) :
    Rep ((fg j).comp l) (fun y i => h y (j i)) := by
  intro y
  obtain ⟨a, ha, e⟩ := H y
  exact ⟨forgetConfiguration j a, funext fun i => congrFun ha (j i), by rw [ContinuousMap.comp_apply, e]; rfl⟩

theorem map_rationalPoint_eq_pt {Fo : Set (SurfaceForm₂ K)} {g : I → SurfaceForm₂ K} {ι : K →+* ℂ} {φ : C(FormSurface ι Fo, M I)}
    (H : Rep φ (fun z i => fv ι (g i) z.1)) {y : K × K} {y1 : FormSurface ι Fo} (hy : y1.1 = (ι y.1, ι y.2))
    {a : I ↪ K} (ha : ∀ i, a i = fv (RingHom.id K) (g i) y) : φ y1 = pt ι a := by
  refine eq_mk_of_rep H y1 _ (funext fun i => ?_)
  change ι (a i) = _
  rw [ha, ringHom_fv_eq, hy, RingHom.comp_id]

theorem mv_mem_p {m : ProfiniteInt₃} {B : Fam} (hs : Sys m B) [Finite I] {a a' b b' : M I} {c p p' : G (M I)}
    (hc : c ∈ P a a') (hp : p ∈ P a b) (hp' : p' ∈ P a' b') : mv B c p p' ∈ P b b' :=
  P.mul (P.mul hp' hc) (P.inv ((hs.bij I a b).mapsTo hp))

variable {L : Type} [Field L] [Algebra K L]

theorem cf_eq_fv_arc_endpoint {g : I → SurfaceForm₂ K} {ι : K →+* ℂ} {κ : L →+* ℂ} (e : κ.comp (algebraMap K L) = ι) {α : L} {d : ℕ}
    (r : ℂ) {b : I ↪ L} (hb : ∀ i, b i = fv (algebraMap K L) (g i) (α, α ^ d)) :
    (cf κ b).1 = fun i => fv ι (g i) (arc (κ α) r d (1 - (1 : ℝ))) := by
  funext i
  change κ (b i) = _
  rw [hb, ringHom_fv_eq, e]
  simp [arc]

theorem exists_cv_fv_arc {Fo : Set (SurfaceForm₂ K)} {g : I → SurfaceForm₂ K} {ι : K →+* ℂ} {κ : L →+* ℂ} (e : κ.comp (algebraMap K L) = ι)
    {α : L} {d : ℕ} (h : IsFormTuple d Fo g) (r : ℂ) {b : I ↪ L} (hb : ∀ i, b i = fv (algebraMap K L) (g i) (α, α ^ d))
    (hr : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → ∀ f ∈ Fo, fv ι f (arc (κ α) r d z) ≠ 0) :
    ∃ ρ, Cv (fun x i => fv ι (g i) (arc (κ α) r d (1 - x))) ρ := by
  refine exists_curve_class _ (continuous_pi fun i => (fv_continuous_complex ι (g i)).comp (by unfold arc; fun_prop)) fun s => ?_
  by_cases h1 : (s : ℝ) = 1
  · rw [h1, ← cf_eq_fv_arc_endpoint e r hb]; exact (cf κ b).2
  · refine injective_fv_of_li_complex h ι (hr _ ?_ ?_)
    · rw [mem_closedBall_zero_iff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [s.2.1, s.2.2]
    · intro h0
      exact h1 (by exact_mod_cast (sub_eq_zero.1 h0).symm)
end

theorem moveExistenceAndForgetting_holds : MoveExistenceAndForgetting := by
  intro m B K L _ _ _ s Fo a I _ g h
  have h1 : ∃! c, s.IsMovedFormGauge a.y a.π a.π' g c := by
    obtain ⟨φ, hφ⟩ := exists_rep_sf_fv_of_li h s.i
    obtain ⟨φ', hφ'⟩ := exists_rep_sf_fv_of_li h s.σ
    have hi : Function.Injective fun i => fv (RingHom.id K) (g i) a.y := by
      intro i j e
      refine injective_fv_of_li_complex h s.σ a.y2.2 ?_
      have := congrArg s.σ e
      simpa only [ringHom_fv_eq, RingHom.comp_id, ← a.hy.2.1] using this
    refine ⟨_, ⟨⟨_, hi⟩, φ, φ', fun _ => rfl, hφ, hφ', rfl⟩, ?_⟩
    rintro c ⟨u, ψ, ψ', hu, hψ, hψ', rfl⟩
    rw [rep_unique₂ hψ hφ, rep_unique₂ hψ' hφ', show u = ⟨_, hi⟩ from Function.Embedding.ext hu]
  have h2 : ∀ c (n n' : PlaneConfiguration I), s.IsMovedFormGauge a.y a.π a.π' g c → n.1 = (fun i => fv s.i (g i) a.b.1) →
      n'.1 = (fun i => fv s.σ (g i) a.b'.1) → c ∈ P (mk n) (mk n') ∧
      ∀ (J : Type) (j : J ↪ I) c', s.IsMovedFormGauge a.y a.π a.π' (g ∘ j) c' → GaugeLiesOver B j (mk n) c c' := by
    rintro c n n' ⟨u, φ, φ', hu, hφ, hφ', rfl⟩ hn hn'
    have p := P.map φ a.hp.1
    have p' := P.map φ' a.hp.2
    rw [map_rationalPoint_eq_pt hφ a.hy.1 hu, eq_mk_of_rep hφ a.b n hn] at p
    rw [map_rationalPoint_eq_pt hφ' a.hy.2.1 hu, eq_mk_of_rep hφ' a.b' n' hn'] at p'
    refine ⟨mv_mem_p s.sys (s.gau.1.mem I u) p p', ?_⟩
    rintro J j c' ⟨v, ψ, ψ', hv, hψ, hψ', rfl⟩
    rw [rep_unique₂ hψ (rep_fg_comp j hφ), rep_unique₂ hψ' (rep_fg_comp j hφ'), profinitePathMap_comp, profinitePathMap_comp,
      show v = j.trans u from Function.Embedding.ext fun i => (hv i).trans (hu (j i)).symm]
    exact ConfigurationMove.mv B (s.gau.1.gaugeLiesOverRestrict I J j u) p
  refine ⟨h1, h2, fun b hb => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, uc⟩ := h1
    obtain ⟨ρ, hρ⟩ := exists_cv_fv_arc (κ := s.ι) rfl h a.r hb fun z hz h0 f hf => (a.hr.2.2 z hz h0 f hf).1
    obtain ⟨ρ', hρ'⟩ := exists_cv_fv_arc a.ext h a.r' hb fun z hz h0 f hf => (a.hr.2.2 z hz h0 f hf).2
    refine ⟨_, ⟨h, hb, c, ρ, ρ', hc, hρ, hρ', rfl⟩, ?_⟩
    rintro e ⟨-, -, c1, r1, r1', hc1, hr, hr', rfl⟩
    rw [uc c1 hc1, curve_class_unique hr hρ fun _ => rfl, curve_class_unique hr' hρ' fun _ => rfl]
  · rintro e ⟨-, -, c, ρ, ρ', hc, hρ, hρ', rfl⟩
    obtain ⟨q1, q2⟩ := h2 c ⟨_, injective_fv_of_li_complex h s.i a.b.2⟩ ⟨_, injective_fv_of_li_complex h s.σ a.b'.2⟩ hc rfl rfl
    have p := curve_class_mem_paths hρ ⟨_, injective_fv_of_li_complex h s.i a.b.2⟩ (cf s.ι b) (by simp [a.hy.2.2.1]) (cf_eq_fv_arc_endpoint rfl a.r hb)
    have p' := curve_class_mem_paths hρ' ⟨_, injective_fv_of_li_complex h s.σ a.b'.2⟩ (cf a.σ' b) (by simp [a.hy.2.2.2]) (cf_eq_fv_arc_endpoint a.ext a.r' hb)
    refine ⟨mv_mem_p s.sys q1 p p', ?_⟩
    rintro J j e' ⟨-, -, c1, r1, r1', hc1, hr, hr', rfl⟩
    rw [curve_class_unique hr (curve_class_forget j hρ) fun _ => rfl, curve_class_unique hr' (curve_class_forget j hρ') fun _ => rfl]
    exact ConfigurationMove.mv B (q2 J j c1 hc1) p

end PadicSections.GrothendieckTeichmullerTheory.X.D
