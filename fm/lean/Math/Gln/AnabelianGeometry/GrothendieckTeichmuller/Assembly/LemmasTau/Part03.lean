import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem has_zero_zero_of_roots_mem {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (h : K[X]) (n : h ≠ 0)
    (r : ∀ x, h.IsRoot x → x ∈ D.S) : D.Has (0, 0, h) :=
  ⟨fun a => (a rfl).elim, fun _ a => (a rfl).elim, fun _ _ => ⟨n, r⟩⟩

theorem assembly_hs : HS := by
  intro K _ ι d f hd _ _ _ _ D
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro (_ | x) <;> simp [ClosedPlaneData.g0]; omega
  · rintro (_ | x) (_ | y) h
    · exact (h rfl).elim
    · have := has_zero_zero_of_roots_mem D (X - C y.1) (X_sub_C_ne_zero _) fun z hz => by
        rw [root_X_sub_C] at hz; exact hz ▸ y.2
      simpa [ClosedPlaneData.g0] using this
    · have := has_zero_zero_of_roots_mem D (C x.1 - X) (by rw [← neg_sub]; exact neg_ne_zero.2 (X_sub_C_ne_zero _))
        fun z hz => by
          have : x.1 = z := by simpa [sub_eq_zero] using hz
          exact this ▸ x.2
      simpa [ClosedPlaneData.g0] using this
    · have n : x.1 ≠ y.1 := fun e => h (congrArg some (Subtype.ext e))
      have := has_zero_zero_of_roots_mem D (C x.1 - C y.1) (sub_ne_zero.2 fun e => n (C_injective e))
        fun z hz => (n (by simpa [sub_eq_zero] using hz)).elim
      simpa [ClosedPlaneData.g0] using this
  · rintro (_ | x)
    · simp [ClosedPlaneData.g1]
    · exact D.deg.1 _ x.2
  · rintro (_ | x) (_ | y) h
    · exact (h rfl).elim
    · simp [ClosedPlaneData.g1, ClosedPlaneData.Has]
    · simp [ClosedPlaneData.g1, ClosedPlaneData.Has]
    · have n : x.1 ≠ y.1 := fun e => h (congrArg some (Subtype.ext e))
      have := has_zero_zero_of_roots_mem D (x.1 - y.1) (sub_ne_zero.2 n) (D.gg _ x.2 _ y.2 n)
      simpa [ClosedPlaneData.g1] using this
  · rintro (_ | x)
    · simp [ClosedPlaneData.g2]
    · exact D.deg.2 _ x.2
  · rintro (_ | x) (_ | y) h
    · exact (h rfl).elim
    · simp [ClosedPlaneData.g2, ClosedPlaneData.Has]
    · simp [ClosedPlaneData.g2, ClosedPlaneData.Has]
    · have n : x.1 ≠ y.1 := fun e => h (congrArg some (Subtype.ext e))
      obtain ⟨p1, p2⟩ := D.pp _ x.2 _ y.2 n
      refine ⟨fun a => (a (by simp [ClosedPlaneData.g2])).elim, fun _ a => ?_, fun _ a => ?_⟩
      · have a' : x.1.1 ≠ y.1.1 := sub_ne_zero.1 a
        have := p1 a'
        change C (-(x.1.1 - y.1.1)⁻¹) * (x.1.2 - y.1.2) ∈ D.Gr
        convert this using 1
        rw [C_neg]; ring
      · have a' : x.1.1 = y.1.1 := sub_eq_zero.1 a
        exact ⟨sub_ne_zero.2 fun e => n (Prod.ext a' e), p2 a'⟩

theorem deltaClauseThree_holds : deltaClauseThree := by
  intro hs xh K _ ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨-, l1, l2⟩ := hs K ι d f h1 h2 h3 h4 h5 D
  have xh' := xh K ι d f h1 h2 h3 h4 h5 D
  obtain ⟨m0, m1, -, -, m2, m3⟩ := D.mem
  refine ⟨⟨⟨0, (D.sl _ m2).1⟩, ⟨1, (D.sl _ m3).1⟩, by simp⟩, ⟨⟨0, m0⟩, ⟨1, m1⟩, by simp⟩,
    ⟨⟨_, m2⟩, ⟨_, m3⟩, by simp⟩, ?_⟩
  have hS : ∀ t : PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))), t.1 ∉ ι '' (D.S : Set K) := by
    rintro t ⟨x, hx, e⟩; exact t.2 ⟨⟨x, hx⟩, e⟩
  have i1 : ∀ t : PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))),
      Function.Injective fun g : D.Gr => g.1.eval₂ ι t.1 := by
    intro t g g' e
    by_contra n
    refine xh' (D.g1 (some g) - D.g1 (some g')) t.1 0 0 ((natDegree_sub_le _ _).trans (max_le (l1.1 _) (l1.1 _)))
      (l1.2 (some g) (some g') (fun k => n (Option.some.inj k))) (hS t) (fun _ k => (k (by simp [ClosedPlaneData.g1])).elim)
      (fun k => (k (by simp [ClosedPlaneData.g1])).elim) ?_
    simpa [ClosedPlaneData.g1, eval₂_sub, sub_eq_zero] using e
  let τ : C(PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))), PlaneConfiguration D.Gr) :=
    ⟨fun t => ⟨_, i1 t⟩, (continuous_pi fun g =>
      (g.1.continuous_eval₂ ι).comp continuous_subtype_val).subtype_mk _⟩
  have i2 : ∀ w : PuncturedLineFamily τ, Function.Injective fun l : D.Pl =>
      ι l.1.1 * w.1.2 + l.1.2.eval₂ ι w.1.1.1 := by
    intro w g g' e
    by_contra n
    refine xh' (D.g2 (some g) - D.g2 (some g')) w.1.1.1 w.1.2 0 ((natDegree_sub_le _ _).trans (max_le (l2.1 _) (l2.1 _)))
      (l2.2 (some g) (some g') (fun k => n (Option.some.inj k))) (hS _)
      (fun _ _ h hh k => w.2 ⟨⟨h, hh⟩, k.symm⟩) (fun k => (k (by simp [ClosedPlaneData.g2])).elim) ?_
    simp only [ClosedPlaneData.g2, Option.elim, Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub] at e ⊢
    linear_combination e
  let υ : C(PuncturedLineFamily τ, PlaneConfiguration D.Pl) := ⟨fun w => ⟨_, i2 w⟩, (continuous_pi fun l =>
    Continuous.add (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
      ((l.1.2.continuous_eval₂ ι).comp (continuous_subtype_val.comp (PuncturedLineFamily.pr τ).continuous))).subtype_mk _⟩
  have z0 : ∀ z : FormSurface ι D.SurfaceFormSet, z.1.1 ∉ Set.range (cf ι (Function.Embedding.subtype (· ∈ D.S))).1 := by
    rintro z ⟨x, e⟩
    refine z.2 _ (Or.inl (Or.inl ⟨x, rfl⟩)) ?_
    have e' : ι x.1 = z.1.1 := e
    simp [fv, ClosedPlaneData.g0, eval₂_sub, e']
  have z1 : ∀ z : FormSurface ι D.SurfaceFormSet, z.1.2 ∉ Set.range (τ ⟨_, z0 z⟩).1 := by
    rintro z ⟨x, e⟩
    refine z.2 _ (Or.inl (Or.inr ⟨x, rfl⟩)) ?_
    have e' : x.1.eval₂ ι z.1.1 = z.1.2 := e
    simp [fv, ClosedPlaneData.g1, eval₂_neg, e']
  have z2 : ∀ z : FormSurface ι D.SurfaceFormSet, z.1.1 * z.1.2 ∉ Set.range (υ ⟨(⟨_, z0 z⟩, _), z1 z⟩).1 := by
    rintro z ⟨x, e⟩
    refine z.2 _ (Or.inr ⟨x, rfl⟩) ?_
    have e' : ι x.1.1 * z.1.2 + x.1.2.eval₂ ι z.1.1 = z.1.1 * z.1.2 := e
    simp only [fv, ClosedPlaneData.g2, Option.elim, Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub, map_one,
      map_zero, eval₂_zero]
    linear_combination -e'
  have c1 : Continuous fun z : FormSurface ι D.SurfaceFormSet => z.1.1 := by fun_prop
  have c2 : Continuous fun z : FormSurface ι D.SurfaceFormSet => z.1.2 := by fun_prop
  refine ⟨τ, υ, ⟨fun z => ⟨(⟨(⟨_, z0 z⟩, _), z1 z⟩, _), z2 z⟩,
    ((((c1.subtype_mk _).prodMk c2).subtype_mk _).prodMk (c1.mul c2)).subtype_mk _⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · ext z
    obtain ⟨c, hc, e⟩ := a.rep.1 z
    refine e.trans (congrArg mk (Subtype.ext (hc.trans (funext ?_))))
    rintro (_ | x)
    · change _ = z.1.1; simp [fv, ClosedPlaneData.g0]
    · change _ = ι x.1; simp [fv, ClosedPlaneData.g0]
  · ext z
    obtain ⟨c, hc, e⟩ := a.rep.2.1 z
    refine e.trans (congrArg mk (Subtype.ext (hc.trans (funext ?_))))
    rintro (_ | x)
    · change _ = z.1.2; simp [fv, ClosedPlaneData.g1]
    · change _ = x.1.eval₂ ι z.1.1; simp [fv, ClosedPlaneData.g1]
  · ext z
    obtain ⟨c, hc, e⟩ := a.rep.2.2 z
    refine e.trans (congrArg mk (Subtype.ext (hc.trans (funext ?_))))
    rintro (_ | x)
    · change _ = z.1.1 * z.1.2; simp [fv, ClosedPlaneData.g2]
    · change _ = ι x.1.1 * z.1.2 + x.1.2.eval₂ ι z.1.1; simp [fv, ClosedPlaneData.g2]

end PadicSections.GrothendieckTeichmullerTheory.X
