import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ClosedConvexHull

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone Hadamard HeightLimitLattices HadamardCones
variable {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {𝓕 B : Set X} {r : X → Y} {E E' : IsometryFamily X} {σ : Y → Y}
  {p t w x y : X} {T : ℕ → X → X} {ε : ℝ}
def LiesOverOn (𝓕 : Set X) (r : X → Y) (f : X → X) (f' : Y → Y) : Prop := Iso f' ∧ ∀ y ∈ 𝓕, r (f y) = f' (r y)
def PreservesSet (E : IsometryFamily X) (B : Set X) : Prop := ∀ f ∈ E.S, ∀ y ∈ B, f y ∈ B
theorem cc_mv (i : Iso σ) (ε : ℝ) : IsClosedConvex {y | dist (σ y) y ≤ ε} :=
  ⟨isClosed_le (i.1.continuous.dist continuous_id) continuous_const, fun a m b m' s h => by
    simpa using (cc₂_dist i ε).2 (a, a) m (b, b) m' s h⟩
theorem near_mem {K : Set X} (k : IsClosed K) (h : ∀ ε > 0, ∃ u ∈ K, dist u x ≤ ε) : x ∈ K :=
  k.closure_subset (Metric.mem_closure_iff.2 fun ε e => let ⟨u, m, d⟩ := h _ (half_pos e); ⟨u, m, by rw [dist_comm]; linarith⟩)
theorem average_eq_average_of_fixed (k : IsClosedConvex 𝓕) (a : PreservesSet E 𝓕) (m : x ∈ 𝓕) (h : E'.av x ∈ E.Fix) (h' : ∀ y ∈ 𝓕, y ∈ E.Fix → y ∈ E'.Fix) : E.av x = E'.av x :=
  IsometryFamily.mean_eq_of_norm_mean_le h (E'.norm_mean_le_and_inner_mean_eq_sq x).2.ge (nrm_le ((E.norm_mean_le_and_inner_mean_eq_sq x).2.ge.trans (IsometryFamily.inner_le_inner_average (h' _ (P3 k m a) (E.average_mem_fix x)) x)))
variable (s : See 𝓕 r) (i : Iso σ)
include s
theorem map_box_of_mem₂ (a : x ∈ 𝓕) (b : y ∈ 𝓕) : r (x ⊞₂ y) = r x ⊞₂ r y := (s.isoOn.2 x a y b).2
include i
theorem average_fixed_of_liesOverOn (k : PreservesSet E 𝓕) (m : x ∈ 𝓕) (f : σ (r x) = r x) (h : ∀ g ∈ E.S, ∃ g', LiesOverOn 𝓕 r g g' ∧ (g' (r (E.av x)) = r (E.av x) → g' (σ (r (E.av x))) = σ (r (E.av x)))) :
    σ (r (E.av x)) = r (E.av x) := by
  have a := P3 (.of s.cl s.cn) m k
  let F : IsometryFamily Y := ⟨{g' | (∃ g ∈ E.S, LiesOverOn 𝓕 r g g') ∧ g' (σ (r (E.av x))) = σ (r (E.av x))}, fun _ ⟨⟨_, _, o⟩, _⟩ => o.1⟩
  have e := (s.av (E' := F) m (fun g b y c => let ⟨g', o, q⟩ := h g b
    ⟨k g b y c, g', ⟨⟨g, b, o⟩, q (by rw [← o.2 _ a, E.average_mem_fix x g b])⟩, o.2 y c⟩) fun g' ⟨⟨g, b, o⟩, _⟩ y c => ⟨g, b, o.2 y c⟩).2.1
  refine (IsometryFamily.mean_eq_of_norm_mean_le (E := F) (fun _ b => b.2) ?_ (by rw [i.nrm_eq, e])).symm.trans e.symm
  rw [← congrArg (ip · _) f, i.cone_inner_map_map, i.nrm_eq, e, (F.norm_mean_le_and_inner_mean_eq_sq _).2]
theorem step_abs (l : B ⊆ 𝓕) (c : IsClosedConvex B) (q : Perp {p} B) (mp : p ∈ 𝓕) (k : PreservesSet E 𝓕) (k' : PreservesSet E' B) (fp : p ∈ E'.Fix) (m : x ∈ B) (h : E'.av (p ⊞₂ x) ∈ E.Fix)
    (h' : ∀ y ∈ 𝓕, y ∈ E.Fix → y ∈ E'.Fix) (f : σ (r (p ⊞₂ x)) = r (p ⊞₂ x)) (o : ∀ g ∈ E.S, ∃ g', LiesOverOn 𝓕 r g g' ∧ ∃ τ : Y → Y,
      τ (r (E'.av (p ⊞₂ x))) = r (E'.av (p ⊞₂ x)) ∧ Function.Commute (σ ∘ τ) g') (m' : w ∈ B) (d : dist (E'.av x) w ≤ ε) : dist (σ (r (p ⊞₂ w))) (r (p ⊞₂ w)) ≤ 2 * ε := by
  have a := s.cn.box mp (l m)
  have e := average_eq_average_of_fixed (.of s.cl s.cn) k a h h'
  have b := average_fixed_of_liesOverOn s i k a f fun g b => let ⟨g', u, τ, u₁, u₂⟩ := o g b; ⟨g', u, fun z => by
    have := u₂ (r (E.av (p ⊞₂ x)))
    rwa [z, Function.comp, e, u₁, eq_comm, ← e] at this⟩
  have n := P3 c m k'
  rw [e, IsometryFamily.mean_boxAdd_of_perp_orbit fp (q.mono le_rfl (IsometryFamily.orb_le m k'))] at b
  have u : dist (r (p ⊞₂ E'.av x)) (r (p ⊞₂ w)) ≤ ε := by
    rwa [s.iso _ (s.cn.box mp (l n)) _ (s.cn.box mp (l m')), (q.mono le_rfl (pair_subset n m')).assoc.2.2.2]
  have := dist_triangle_left (σ (r (p ⊞₂ w))) (r (p ⊞₂ w)) (r (p ⊞₂ E'.av x))
  rw [← congrArg (dist · (σ _)) b, i.dist_eq] at this; linarith
theorem drop_abs (l : B ⊆ 𝓕) (q : Perp {p} B) (mp : p ∈ 𝓕) (m : w ∈ B) (o : ∀ a, Iso (T a) ∧ T a p = p ∧ T a w ∈ B ∧ ∃ T', LiesOverOn 𝓕 r (T a) T' ∧ Function.Commute σ T')
    (h : InClosedConvexHull (T · w) y) (d : dist (σ (r (p ⊞₂ w))) (r (p ⊞₂ w)) ≤ ε) : dist (σ (r (p ⊞₂ y))) (r (p ⊞₂ y)) ≤ ε :=
  (h.box (q.mono le_rfl (range_subset_iff.2 fun a => (o a).2.2.1)) _ (s.pre (cc_mv i ε)) fun a => by
    obtain ⟨j, e, n, T', u, k⟩ := o a
    refine ⟨s.cn.box mp (l n), ?_⟩
    show dist (σ (r (p ⊞₂ T a w))) (r (p ⊞₂ T a w)) ≤ ε
    rwa [show p ⊞₂ T a w = T a (p ⊞₂ w) by rw [j.box, e], u.2 _ (s.cn.box mp (l m)), k, u.1.dist_eq]).2
theorem last_abs (mt : t ∈ 𝓕) (m : w ∈ 𝓕) (q : ip t w = 0) (f : σ (r t) = r t) (f' : σ (r (t ⊞₂ w)) = r (t ⊞₂ w))
    (o : ∀ a, T a t ∈ 𝓕 ∧ T a w = w ∧ ∃ T', LiesOverOn 𝓕 r (T a) T' ∧ Function.Commute σ T') (h : InClosedConvexHull (T · t) 0) : σ (r w) = r w := by
  choose a b T' u k using o
  have c := (h.map s a).2
  simp only [(u _).2 t mt, s.isoOn.zero s.cn] at c
  have e : ∀ n, T' n (r w) = r w := fun n => by rw [← (u n).2 w m, b]
  have z : ip (r t) (r w) = 0 := (s.ip mt m).trans q
  have := (c.perp (A := {σ (r w), r w}) (fun n => (u n).1) (by
    rintro _ (rfl | rfl)
    exacts [⟨fun n => by rw [← k, e], by rw [← f, i.cone_inner_map_map, z]⟩, ⟨e, z.ge⟩])).assoc.2.2.2
  rw [map_box_of_mem₂ s mt m, i.box, f] at f'
  rwa [f', dist_self, eq_comm, dist_eq_zero] at this
theorem four_fix (l : B ⊆ 𝓕) (q : Perp {t, p} B) (mt : t ∈ 𝓕) (mp : p ∈ 𝓕) (a : x ∈ B) (b : y ∈ B) (f₁ : σ (r (t ⊞₂ x)) = r (t ⊞₂ x)) (f₂ : σ (r p) = r p) (f₃ : σ (r y) = r y) :
    σ (r ((t ⊞₂ p) ⊞₂ (x ⊞₂ y))) = r ((t ⊞₂ p) ⊞₂ (x ⊞₂ y)) := by
  rw [← (q.mono le_rfl (pair_subset a b)).four.2, map_box_of_mem₂ s (s.cn.box mt (l a)) (s.cn.box mp (l b)), i.box, f₁, map_box_of_mem₂ s mp (l b), i.box, f₂, f₃]

end TranscendenceDegreeOne.E.Ca
