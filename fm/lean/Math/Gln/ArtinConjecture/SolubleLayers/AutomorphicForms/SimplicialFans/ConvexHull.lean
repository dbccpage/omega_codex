import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.SimplicialFans.InvariantNet
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Barycentres
noncomputable section
namespace ArtinSoluble.X.SimplicialFan
open ArtinGalois.TFan
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω S : Set E}
  {ℓ m : E →L[ℝ] ℝ} {F F' : Finset E} {s x : E} {c : ℝ}
open Classical Pointwise Filter Topology ArtinGaloisProofs.FanBarycentricSubdivision

variable (S) in
def Supp (ℓ : E →L[ℝ] ℝ) : Prop := ∀ s ∈ S, 1 ≤ ℓ s

variable (S) in
def Vert (s : E) : Prop := s ∈ S ∧ ∃ ℓ, Supp S ℓ ∧ ∀ t ∈ S, ℓ t = 1 ↔ t = s

variable (S ℓ F) in
structure Face : Prop where
  supp : Supp S ℓ
  mem : ∀ {s}, s ∈ F ↔ Vert S s ∧ ℓ s = 1

theorem le_hull {T : Set E} (h : ∀ s ∈ T, c ≤ m s) (k : x ∈ convexHull ℝ T) : c ≤ m x := convexHull_min h (convex_halfSpace_ge m.1.isLinear c) k

theorem Face.span (f : Face S ℓ F) (h : x ∈ affineSpan ℝ (F : Set E)) : ℓ x = 1 :=
  affineSpan_induction (p := (ℓ · = 1)) h (fun _ m => (f.mem.1 m).2) (by simp +contextual)

theorem Face.zero (f : Face S ℓ F) : (0 : E) ∉ affineSpan ℝ (F : Set E) := fun h => by simpa using f.span h

theorem Face.le (f : Face S ℓ F) (g : Face S m F') (h : x ∈ PositiveCone₂ F) : ℓ x ≤ m x ∧ (m x ≤ ℓ x → F ⊆ F') := by
  obtain ⟨w, pos, rfl⟩ := h
  simp only [map_sum, map_smul, smul_eq_mul]
  have k v (h : v ∈ F) : w v * ℓ v ≤ w v * m v := mul_le_mul_of_nonneg_left ((f.mem.1 h).2.trans_le (g.supp v (f.mem.1 h).1.1)) (pos v h).le
  exact ⟨Finset.sum_le_sum k, fun l v h => g.mem.2 ((f.mem.1 h).imp_right
    (mul_left_cancel₀ (pos v h).ne' ((Finset.sum_eq_sum_iff_of_le k).1 ((Finset.sum_le_sum k).antisymm l) v h)).symm.trans)⟩

namespace IsNet
variable (H : IsNet Ω S)
include H

theorem low (C : ℝ) : ∃ T : Finset E, ∀ ℓ, Supp S ℓ → ‖ℓ‖ ≤ C → ∀ s ∈ S, ℓ s ≤ 2 → s ∈ T := by
  obtain ⟨c, pos, h⟩ := H.coercive₂ C
  exact ⟨(H.fin (c * 2)).toFinset, fun ℓ a b s m l => (Set.Finite.mem_toFinset _).2 ⟨m, (h ℓ a b s (H.sub m)).trans (by gcongr)⟩⟩

theorem finite (a : Supp S ℓ) : {s ∈ S | ℓ s = 1}.Finite :=
  (H.low ‖ℓ‖).elim fun T h => T.finite_toSet.subset fun s m => h ℓ a le_rfl s m.1 (m.2.trans_le one_le_two)

theorem exists_face (a : Supp S ℓ) : ∃ F, Face S ℓ F := ⟨(H.finite a).toFinset.filter (Vert S), a, by
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩⟩

theorem tilt (a : Supp S ℓ) (h : ∀ s ∈ S, ℓ s = 1 → c ≤ m s) :
    ∃ k, Supp S k ∧ (∀ s ∈ S, k s = 1 ↔ ℓ s = 1 ∧ m s = c) ∧ ∀ x, (ℓ x ≤ k x → c * ℓ x ≤ m x) ∧ (m x = c * ℓ x → k x = ℓ x) := by
  have ev (n : E →L[ℝ] ℝ) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ s ∈ S, 1 < ℓ s → 1 < ℓ s + ε * n s := by
    obtain ⟨T, hT⟩ := H.low ‖ℓ‖
    obtain ⟨c, pos, hc⟩ := H.coercive₂ ‖ℓ‖
    have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ s ∈ T, 1 < ℓ s → 1 < ℓ s + ε * n s := T.eventually_all.2 fun s _ =>
      eventually_imp_distrib_left.2 fun l => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
    have e2 : ∀ᶠ ε : ℝ in 𝓝 0, ‖ε • n‖ * c < 1 / 2 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
    filter_upwards [e1, e2] with ε e1 e2 s hs l
    obtain k | k := le_total (ℓ s) 2
    · exact e1 s (hT ℓ a le_rfl s hs k) l
    · have : |ε * n s| ≤ _ := (ε • n).le_opNorm_of_le (hc ℓ a le_rfl s (H.sub hs))
      nlinarith [neg_le_of_abs_le this]
  obtain ⟨ε, pos, e⟩ := (ev (m - c • ℓ)).exists_gt
  refine ⟨ℓ + ε • (m - c • ℓ), fun s hs => ?_, fun s hs => ?_, by simp +contextual [pos]⟩ <;> obtain l | l := (a s hs).eq_or_lt'
  · simp [l, pos, h s hs l]
  · exact (e s hs l).le
  · simp [l, pos.ne', sub_eq_zero]
  · exact iff_of_false (e s hs l).ne' (l.ne' ·.1)

theorem mem_hull (f : Face S ℓ F) (hs : s ∈ S) (e : ℓ s = 1) : s ∈ convexHull ℝ (F : Set E) := by
  have fin := H.finite f.supp
  have cv := convex_convexHull ℝ {s ∈ S | ℓ s = 1}
  refine closure_minimal (convexHull_mono fun v ex => ?_) (F.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
    ((closure_convexHull_extremePoints (fin.isCompact_convexHull (𝕜 := ℝ)) cv).ge (subset_convexHull ℝ {s ∈ S | ℓ s = 1} ⟨hs, e⟩))
  have hv := extremePoints_convexHull_subset ex
  obtain ⟨m, u, l, h⟩ := geometric_hahn_banach_point_closed (x := v) (convex_convexHull ℝ _) ((fin.diff (t := {v})).isClosed_convexHull (𝕜 := ℝ)) fun h =>
    (cv.mem_extremePoints_iff_mem_diff_convexHull_diff.1 ex).2 (convexHull_mono (Set.diff_subset_diff_left (subset_convexHull ..)) h)
  have lt t (a : t ∈ S) (b : ℓ t = 1) (n : t ≠ v) : m v < m t := l.trans (h t (subset_convexHull ℝ _ (by exact ⟨⟨a, b⟩, n⟩)))
  obtain ⟨k, a, b, -⟩ := H.tilt (m := m) (c := m v) f.supp fun t a b => (eq_or_ne t v).elim (fun e => by rw [e]) fun n => (lt t a b n).le
  exact f.mem.2 ⟨⟨hv.1, k, a, fun t h => (b t h).trans ⟨fun e => by_contra fun n => (lt t h e.1 n).ne' e.2, fun e => by simp [e, hv.2]⟩⟩, hv.2⟩

theorem face (f : Face S ℓ F) (h : ∀ v ∈ F, c ≤ m v) : ∃ k, Face S k (F.filter (m · = c)) ∧ ∀ x, (ℓ x ≤ k x → c * ℓ x ≤ m x) ∧ (m x = c * ℓ x → k x = ℓ x) := by
  obtain ⟨k, a, b, d⟩ := H.tilt f.supp fun s a b => le_hull h (H.mem_hull f a b)
  exact ⟨k, ⟨a, fun {s} => by rw [Finset.mem_filter, f.mem, and_assoc]; exact and_congr_right fun v => (b s v.1).symm⟩, d⟩

variable (o : OpenCone Ω)
include o

theorem pos (a : Supp S ℓ) (h : x ∈ Ω) : 0 < ℓ x := by
  obtain ⟨c, pos, k⟩ := H.coercive₂ ‖ℓ‖
  exact pos_of_mul_pos_right ((norm_pos_iff.2 (ne_of_mem_of_not_mem h o.2.2.2.1)).trans_le (k ℓ a le_rfl x h)) pos.le

theorem bound (h : x ∈ Ω) (B : ℝ) : ∃ C, ∀ᶠ y in 𝓝 x, ∀ ℓ, Supp S ℓ → ℓ y ≤ B → ‖ℓ‖ ≤ C := by
  obtain ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 o.1 x h
  refine ⟨|B| / (r / 2), eventually_of_mem (Metric.ball_mem_nhds x (half_pos pos)) fun y hy ℓ a l => ?_⟩
  have k u (n : ‖u‖ = 1) : ℓ u ≤ |B| / (r / 2) := by
    have := H.pos o a (sub (a := y - (r / 2) • u) ((dist_triangle _ y _).trans_lt (by
      simp [norm_smul, n, abs_of_pos pos]; linarith [Metric.mem_ball.1 hy])))
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [le_div_iff₀ (half_pos pos)]; linarith [le_abs_self B]
  exact ℓ.opNorm_le_of_unit_norm (by positivity) fun u n => abs_le'.2 ⟨k u n, by simpa using k (-u) (by simpa)⟩

theorem exists_face_mem_cone (h : x ∈ Ω) : ∃ ℓ F, Face S ℓ F ∧ F.Nonempty ∧ x ∈ PositiveCone₂ F := by
  obtain ⟨ℓ, a, mn⟩ : ∃ ℓ, Supp S ℓ ∧ ∀ k, Supp S k → ℓ x ≤ k x := by
    obtain ⟨l, a⟩ := H.ex
    obtain ⟨C, b⟩ := H.bound o h (l x)
    have cl : IsClosed {ℓ | Supp S ℓ} := by simp only [Supp, Set.setOf_forall]; exact isClosed_biInter fun s _ => isClosed_le continuous_const (by fun_prop)
    exact ContinuousOn.exists_isMinOn' (f := fun ℓ : E →L[ℝ] ℝ => ℓ x) (by fun_prop) cl a (eventually_inf_principal.2
      ((tendsto_norm_cocompact_atTop.eventually_gt_atTop C).mono fun k n s => le_of_not_ge fun l => n.not_ge (b.self_of_nhds k s l)))
  obtain ⟨F, f⟩ := H.exists_face a
  induction F using Finset.strongInduction generalizing ℓ with | H F ih
  have p := H.pos o a h
  have mem : (ℓ x)⁻¹ • x ∈ convexHull ℝ (F : Set E) := by_contra fun n => by
    obtain ⟨m, c, l, h⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) (F.finite_toSet.isClosed_convexHull (𝕜 := ℝ)) n
    obtain ⟨k, g, e⟩ := H.face f fun v m => (h v (subset_convexHull ℝ _ m)).le
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀' p] at l
    exact l.not_ge ((e x).1 (mn k g.supp))
  have ne : F.Nonempty := convexHull_nonempty_iff.1 ⟨_, mem⟩
  by_cases n : x ∈ PositiveCone₂ F
  · exact ⟨ℓ, F, f, ne, n⟩
  have cn := smul_mem_closedCone p.le (convexHull_min (t := ClosedCone F) (fun _ => mem_closedCone_of_mem) (fun _ a _ b _ _ c d _ => add_mem_closedCone (smul_mem_closedCone c a) (smul_mem_closedCone d b)) mem)
  rw [smul_inv_smul₀ p.ne'] at cn
  obtain ⟨m, m0, m1, m2⟩ := ArtinGaloisProofs.FanBarycentricSubdivision.sep ne cn n
  obtain ⟨k, g, e⟩ := H.face f m0
  refine ih _ (Finset.filter_ssubset.2 ?_) k g.supp (by rwa [(e x).2 (by simpa)]) g
  by_contra! z
  obtain ⟨w, -, e⟩ := barycentre_mem_PC ne
  first | rw [e] at m1 | rw [← e] at m1
  simp +contextual [z] at m1

theorem polyhedralFan_boundedFaces : IsPolyhedralFan Ω {F | F.Nonempty ∧ ∃ ℓ, Face S ℓ F} where
  sub := fun _ ⟨n, _, f⟩ => ⟨n, fun _ m => H.sub (f.mem.1 m).1.1, f.zero⟩
  vert := fun F ⟨_, _, f⟩ v m h => by
    obtain ⟨⟨hv, k, a, e⟩, -⟩ := f.mem.1 m
    refine ((e v hv).2 rfl).not_gt (convexHull_min (fun t m => ?_) (convex_halfSpace_gt k.1.isLinear 1) h)
    obtain ⟨n, m⟩ := Finset.mem_erase.1 m
    exact (a t (f.mem.1 m).1.1).lt_of_ne' (mt (e t (f.mem.1 m).1.1).1 n)
  faces := fun _ ⟨_, _, f⟩ _ _ h n => ⟨Finset.filter_nonempty_iff.2 n, (H.face f h).imp fun _ => And.left⟩
  cover x h := by
    obtain ⟨ℓ, F, f, n, p⟩ := H.exists_face_mem_cone o h
    refine ⟨F, ⟨⟨n, ℓ, f⟩, exists_smul_mem_intrinsicInterior_of_mem_PC f.zero n p⟩, fun F' ⟨⟨n', _, g⟩, t, pos, i⟩ => ?_⟩
    have a := f.le g (smul_mem_positiveCone pos p)
    have b := g.le f (mem_PC_of_mem_intrinsicInterior n' i)
    exact (b.2 a.1).antisymm (a.2 b.1)
  locfin x h := by
    obtain ⟨l, a⟩ := H.ex
    obtain ⟨C, b⟩ := H.bound o h (l x + 1)
    obtain ⟨T, hT⟩ := H.low C
    refine ⟨_, b.and ((l.continuous.tendsto x).eventually_le_const (lt_add_one _)), T.powerset.finite_toSet.subset ?_⟩
    rintro F ⟨⟨-, ℓ, f⟩, t, pos, _, ⟨z, m, rfl⟩, b, c⟩
    refine Finset.mem_powerset.2 fun v k => hT ℓ f.supp (b ℓ f.supp (.trans ?_ c)) v (f.mem.1 k).1.1 ((f.mem.1 k).2.trans_le one_le_two)
    simpa [f.span (convexHull_subset_affineSpan _ m), pos] using le_hull (fun s k => a s (f.mem.1 k).1.1) m

end IsNet

theorem Vert.map (e : E ≃L[ℝ] E) (a : ∀ s ∈ S, e s ∈ S) (b : ∀ s ∈ S, e.symm s ∈ S) : Vert S s → Vert S (e s) :=
  fun ⟨m, ℓ, h, k⟩ => ⟨a s m, ℓ.comp e.symm.toContinuousLinearMap, fun t m => h _ (b t m), fun t m => (k _ (b t m)).trans e.symm_apply_eq⟩

theorem faces_invariant (h : ∀ γ, ∀ s ∈ S, act γ s ∈ S) : IsInvariantPolyhedralFan act {F | F.Nonempty ∧ ∃ ℓ, Face S ℓ F} := fun γ F ⟨n, ℓ, f⟩ => by
  have b : ∀ s ∈ S, (act γ)⁻¹ s ∈ S := map_inv act γ ▸ h γ⁻¹
  refine ⟨n.image _, ℓ.comp (act γ).symm.toContinuousLinearMap, fun t m => f.supp _ (b t m), fun {s} => ?_⟩
  obtain ⟨s, rfl⟩ := (act γ).surjective s
  rw [(act γ).injective.mem_finset_image, f.mem]
  exact and_congr ⟨.map _ (h γ) b, fun v => by simpa using v.map (act γ).symm b (h γ)⟩ (by simp)

end ArtinSoluble.X.SimplicialFan
