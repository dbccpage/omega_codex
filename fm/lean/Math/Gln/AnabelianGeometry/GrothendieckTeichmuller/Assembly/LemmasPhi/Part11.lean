import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

private theorem mem_p_of_mem_pi {Y : Type} [TopologicalSpace Y] (x : Y) (g : G Y) (h : g ∈ ProfiniteFundamentalGroup x) :
    g ∈ P x x := by
  have one : discretePathClass (Path.refl x) = 1 := by
    have h1 := ucls_eq_of_homotopic (Path.Homotopic.refl_trans (Path.refl x))
    rw [ucls_path_trans] at h1
    simpa using h1
  refine closure_mono (fun u hu => ?_) (show g ∈ closure (Subgroup.closure (PathClassesBetween x x) : Set (G Y)) from h)
  induction hu using Subgroup.closure_induction with
  | mem u hu => exact hu
  | one => exact ⟨Path.refl x, by rw [cls, one, map_one]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨q, rfl⟩ := hv
    exact ⟨q.trans p, by rw [cls, ucls_path_trans, map_mul]; rfl⟩
  | inv u _ hu =>
    obtain ⟨p, rfl⟩ := hu
    refine ⟨p.symm, eq_inv_of_mul_eq_one_left ?_⟩
    rw [cls, cls, ← map_mul, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), one, map_one]

private theorem finite_and_not_mem_range_cf_iff_eval2_ne_zero {K : Type} [Field K] (ι : K →+* ℂ) {A : Type} (F : Set A) (hF : F.Finite)
    (q : A → K[X]) (V : Set K) (hV : ∀ p, p ∈ V ↔ ∃ g ∈ F, (q g).eval p = 0) (y : K) (hy : y ∉ V)
    (h : ∀ g ∈ F, q g ≠ 0 → ∀ z, (q g).eval₂ ι z = 0 → ∃ x, (q g).IsRoot x ∧ z = ι x) :
    V.Finite ∧ ∀ z, z ∉ Set.range (cf ι (sb V)).1 ↔ ∀ g ∈ F, (q g).eval₂ ι z ≠ 0 := by
  have hn : ∀ g ∈ F, q g ≠ 0 := fun g hg e => hy ((hV y).2 ⟨g, hg, by simp [e]⟩)
  refine ⟨(hF.biUnion fun g hg => finite_setOf_isRoot (hn g hg)).subset fun p hp => ?_,
    fun z => ⟨fun hz g hg e => ?_, ?_⟩⟩
  · obtain ⟨g, hg, e⟩ := (hV p).1 hp
    exact Set.mem_biUnion hg e
  · obtain ⟨x, hx, rfl⟩ := h g hg (hn g hg) z e
    exact hz ⟨⟨x, (hV x).2 ⟨g, hg, hx⟩⟩, rfl⟩
  · rintro hz ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨g, hg, e⟩ := (hV x).1 hx
    refine hz g hg ?_
    show (q g).eval₂ ι (ι x) = 0
    rw [eval₂_at_apply, e, map_zero]

private theorem natDegree_le_of_mem_fo {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (hd : 0 < d) :
    ∀ g ∈ D.SurfaceFormSet, g.2.2.natDegree ≤ d := by
  rintro g ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
  · simpa [ClosedPlaneData.g0] using Nat.succ_le_of_lt hd
  · simpa [ClosedPlaneData.g1] using D.deg.1 _ x.2
  · simpa [ClosedPlaneData.g2] using D.deg.2 _ x.2

theorem deltaClauseFour_holds : deltaClauseFour := by
  intro rt ru gen K _ ι d f hd hm hi hn hs D y a ty
  have hF : D.SurfaceFormSet.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  have y1 : y.2 ∉ D.V1 y := fun ⟨g, hg, e⟩ => ty.1 g hg e
  have y2 : y.1 ∉ D.V2 y := fun ⟨g, hg, e⟩ => ty.1 g hg e
  obtain ⟨f1, h1⟩ := finite_and_not_mem_range_cf_iff_eval2_ne_zero ι D.SurfaceFormSet hF
    (fun g => C (g.1 * y.1 + g.2.1) * X + C (g.2.2.eval y.1)) (D.V1 y)
    (fun p => by simp [ClosedPlaneData.V1, fv, eval₂_id]) y.2 y1
    (fun g _ h0 => (rt K ι d hs _ h0 (natDegree_linear_le.trans hd)).2)
  obtain ⟨f2, h2⟩ := finite_and_not_mem_range_cf_iff_eval2_ne_zero ι D.SurfaceFormSet hF
    (fun g => C (g.1 * y.2) * X + C (g.2.1 * y.2) + g.2.2) (D.V2 y)
    (fun p => by simp [ClosedPlaneData.V2, fv, eval₂_id, add_mul, mul_right_comm _ p]) y.1 y2
    (fun g hg h0 => (rt K ι d hs _ h0 ((natDegree_add_le _ _).trans
      (max_le (natDegree_linear_le.trans hd) (natDegree_le_of_mem_fo D hd g hg)))).2)
  have e1 : ∀ z, z ∉ Set.range (cf ι (sb (D.V1 y))).1 ↔ ∀ g ∈ D.SurfaceFormSet, fv ι g (ι y.1, z) ≠ 0 := by
    intro z
    rw [h1]
    simp only [fv, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_at_apply, map_add, map_mul]
  have e2 : ∀ z, z ∉ Set.range (cf ι (sb (D.V2 y))).1 ↔ ∀ g ∈ D.SurfaceFormSet, fv ι g (z, ι y.2) ≠ 0 := by
    intro z
    rw [h2]
    simp only [fv, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_mul, add_mul, mul_right_comm _ z]
  have hb : ∀ g ∈ D.SurfaceFormSet, fv ι g (ι y.1, ι y.2) ≠ 0 := a.hb ▸ a.b.2
  have m1 : ∀ c : K, C c ∈ D.Gr → c ∈ D.V1 y := fun c hc =>
    ⟨_, Or.inl (Or.inr ⟨⟨_, hc⟩, rfl⟩), by simp [fv, ClosedPlaneData.g1]⟩
  have m2 : ∀ c : K, c ∈ D.S → c ∈ D.V2 y := fun c hc =>
    ⟨_, Or.inl (Or.inl ⟨⟨_, hc⟩, rfl⟩), by simp [fv, ClosedPlaneData.g0]⟩
  have f2' : Finite (D.V2 y) := f2.to_subtype
  refine ⟨f1.to_subtype, f2',
    ⟨⟨0, m1 0 (by simpa using D.mem.1)⟩, ⟨1, m1 1 (by simpa using D.mem.2.1)⟩, by simp⟩,
    ⟨⟨0, m2 0 (D.sl _ D.mem.2.2.2.2.1).1⟩, ⟨1, m2 1 (D.sl _ D.mem.2.2.2.2.2).1⟩, by simp⟩, ?_⟩
  let l : C(PuncturedLine (cf ι (sb (D.V1 y))), FormSurface ι D.SurfaceFormSet) :=
    ⟨fun p => ⟨(ι y.1, p.1), (e1 _).1 p.2⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  let k : C(PuncturedLine (cf ι (sb (D.V2 y))), FormSurface ι D.SurfaceFormSet) :=
    ⟨fun p => ⟨(p.1, ι y.2), (e2 _).1 p.2⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let w : PuncturedLine (cf ι (sb (D.V1 y))) := ⟨ι y.2, (e1 _).2 hb⟩
  let x : PuncturedLine (cf ι (sb (D.V2 y))) := ⟨ι y.1, (e2 _).2 hb⟩
  have hk : k x = a.b := Subtype.ext a.hb.symm
  refine ⟨l, k, w, x, fun _ => rfl, fun _ => rfl, Subtype.ext a.hb.symm, hk, fun g hg => ?_⟩
  obtain ⟨Z, -, hZ, hR⟩ := (ru K ι d f hd hm hi hn hs D).2 y ty
  refine gen _ Z _ _ hR _ _ l k w x ?_ hZ (fun p hp => (e1 p).2 hp) (fun _ => rfl) (fun _ => rfl)
    rfl g (hk ▸ mem_p_of_mem_pi _ g hg)
  exact (Set.finite_range (cf ι (sb (D.V2 y))).1).subset fun t ht => not_not.1 ht

end PadicSections.GrothendieckTeichmullerTheory.X
