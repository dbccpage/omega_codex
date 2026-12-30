import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.VerticalDivisors
import Gln.GaussianModel.FormsAsCovers.Cover.Model.LocalAffineness

namespace FormsAsCovers.Graph.Covered
open Grand Grand.Limit NumberField Tube Filter Topology
open Tests.Flat (std IsUnits Near FlatAt)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {P : Type} [CoverPlaces n P]

variable (P) in
theorem nonempty_chart {h : linearGL n} {N} (m : N ∈ 𝓝 h) (C : ℝ) : Nonempty (Chart P h N C) := by
  obtain ⟨N', m, within⟩ := (mem_nhds_induced ..).1 m
  have U : IsUnits fun p : P => seen p h := IsUnits.smul ⟨(CoverPlaces.chains P).unit, (CoverPlaces.chains P).bound⟩ _
  have vec (i) : (coords n).vec (Pi.single i 1) ≠ 0 := by simp
  have covec (i) : (coords n).covec (Pi.single i 1) ≠ 0 := by simp
  have one : (1 : ℝ) ≤ n := mod_cast HasField.pos n
  obtain ⟨δ, zδ : 0 < δ, ⟨small, linear⟩, link, ages, coage, affine⟩ := (eventually_mem_nhdsWithin.and <|
    (((eventually_le_nhds (show (0 : ℝ) < 16⁻¹ / n by positivity)).and (eventually_closedBall_subset (Tests.Flat.eventually_frame h.2 m))).filter_mono nhdsWithin_le_nhds).and <|
    (eventually_all.2 fun i => eventually_all.2 fun j => U.flat_link (vec i) (covec j)).and <|
    (eventually_all.2 fun i => U.convex_age (vec i)).and <| (eventually_all.2 fun j => U.convex_coage (covec j)).and (isAffine_near (P := P) h.1)).exists
  rw [le_div_iff₀' (by positivity)] at small
  obtain ⟨ε, ⟨A, g, div, near, le, central⟩, zε, lt⟩ := (U.exists_patch.and (Ioo_mem_nhdsGT (half_pos zδ))).exists
  replace near {Z : Set P} (sub : ∀ p ∈ Z, pole p = 0 ∧ 0 < A p) : Near (seen · h) δ Z g :=
    ⟨fun m => (near.dist_le (by simpa using sub _ m)).trans (by linarith), fun m => near.stays (by simpa using sub _ m)⟩
  have all := near (Z := {p | pole p = 0 ∧ 0 < A p}) fun _ => id
  have this (j) : ∃ H, IsConvex H ∧ ∀ p, pole p = 0 ∧ 0 < A p → let c := Tests.Flat.seen (seen p h) (g p); left c j + right c j ≤ H p ∧ H p ≤ 2 * (left c j + right c j) := by
    obtain ⟨⟨H, a, x⟩, K, b, y⟩ := ages j _ g all, coage j _ g all
    refine ⟨_, a.add b, fun p m => ?_⟩
    simp only [← x m, left, right]
    constructor <;> linarith [y p m, (all.stays m).age_nonneg ((coords n).vec (Pi.single j 1))]
  choose H convex bound using this
  have frames (p) (m : pole p = 0 ∧ 0 < A p) : ∃ k ∈ N, view (pair p).chain k.1 = Tests.Flat.seen (view (pair p).chain h) (g p) :=
    let ⟨k, a, b, e⟩ := linear (all.dist_le m) _ (pair p).fixed (all.stays m); ⟨⟨k, b⟩, within a, e⟩
  choose! frame mem e using frames
  replace le (p) (m : pole p = 0 ∧ 0 < A p) := le p (by simpa using m.1) m.2
  obtain ⟨G, eG⟩ : ∃ G : P → ℝ, ∀ p, min (A p) ((frank n * (2 * |C|) + 1) * A p - ∑ j, H j p) = G p := ⟨_, fun _ => rfl⟩
  have below (p) : G p ≤ A p := eG p ▸ min_le_left ..
  have sub (p) (m : pole p = 0 ∧ 0 < G p) : pole p = 0 ∧ 0 < A p := ⟨m.1, m.2.trans_le (below p)⟩
  have full (p) (m : pole p = 0 ∧ 0 < A p) (d : dist (g p) std ≤ ε) 
      (l : ∀ j, left (seen p (frame p)) j + right (seen p (frame p)) j ≤ C * duration (seen p (frame p))) :
      G p = duration (seen p (frame p)) := by
    rw [seen, e p m, ← (central p _ d (all.stays m)).2] at l ⊢
    have := Finset.sum_le_sum (s := .univ) fun j _ => (bound j p m).2.trans
      (mul_le_mul_of_nonneg_left ((l j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) m.2.le)) zero_le_two)
    rw [Fin.sum_const, nsmul_eq_mul] at this
    exact eG p ▸ min_eq_left (by linarith)
  refine ⟨{
    depth := G, frame, Label := _, label := g, centre := std, radius := ε, affine := affine _ g (near sub), eq p m d := full p (sub p m) d.le
    divisor := (IsDivisor.min div ((IsDivisor.const_mul div _).sub (.sum (convex · |>.isDivisor)))).congr eG
    tube p m := by rw [seen, e p (sub p m)]; exact ⟨all.stays (sub p m), (below p).trans (le p (sub p m)), mem p (sub p m)⟩
    isLabel := fun u M ⟨_, dom⟩ l => ?_, flat i j := ?_, near := ?_ }⟩
  · refine (Tests.Flat.exists_weighs (Z := {p | pole p = 0}) (fun _ => U) (x := std) (g := g) (C := |M|) (fun i => by simp [std, Pi.norm_single]) dom
      (fun p z _ => by simpa using z) fun p z ne => ?_).imp fun _ => .imp_right fun k f K a b => (k K f a b).imp fun _ => .imp_right fun e _ z => (e z).symm
    have m := sub p ⟨z, not_le.1 fun k => ne (by simpa [k] using l p)⟩
    have d : n * dist (g p) std ≤ 8⁻¹ := by grw [all.dist_le m, small]; norm_num
    obtain ⟨a, spans, -⟩ := Tests.Flat.exists_spans (all.stays m) d
    refine ⟨(all.dist_le m).trans (by nlinarith), fun i => ?_⟩
    obtain ⟨lone, early⟩ := (spans 1).lone (by simpa using z) le_rfl d (Finset.mem_univ i)
    exact ⟨_, lone, (l p).trans (mul_le_mul (le_abs_self M) ((max_le (below p) m.2.le).trans (by linarith [le p m])) (le_max_right ..) (abs_nonneg _))⟩
  · obtain ⟨⟨_, a, x⟩, _, b, y⟩ := link i j _ g (near sub) (2 * (frank n * (2 * |C|) + 1)) fun p m => by
      have s := all.stays (sub p m)
      have top (j) := (bound j p (sub p m)).1.trans ((Finset.single_le_sum (f := (H · p))
        (fun j _ => (add_nonneg (s.age_nonneg _) (s.mirror.age_nonneg _)).trans (bound j p (sub p m)).1) (Finset.mem_univ j)).trans
        ((sub_pos.1 (lt_min_iff.1 (m.2.trans_eq (eG p).symm)).2).le.trans (mul_le_mul_of_nonneg_left (le p (sub p m)) (by positivity))))
      simp only [left, right] at top
      linarith [top i, top j, s.age_nonneg ((coords n).vec (Pi.single j 1)), s.mirror.age_nonneg ((coords n).covec (Pi.single i 1))]
    exact FlatOn.congr ⟨_, _, a, b, fun p m => ⟨x m, neg_eq_iff_eq_neg.1 (y m)⟩⟩ fun p m => by rw [seen.eq_1 p (frame p), e p (sub p m)]; rfl
  · filter_upwards [(continuous_subtype_val.tendsto h).eventually (Tests.Flat.eventually_label h.1 (half_pos zε))] with k ⟨g', u, d, q⟩ p s l
    obtain ⟨stays, -, -, -, -, e₁, e₂, e₃⟩ := unit_data (c := Tests.Flat.seen (seen p h) g') u
    rw [← q] at stays e₁ e₂ e₃
    obtain ⟨rfl, a⟩ := central p g' (by linarith) (stays.1 s)
    have m : pole p = 0 ∧ 0 < A p := ⟨(isFinite_of_stays s).1, a ▸ (stays.1 s).duration_pos⟩
    rw [← e p m] at e₁ e₂ e₃
    have r : right (seen p (frame p)) = right (seen p k) := funext fun _ => congrFun e₃.symm _
    have r' : left (seen p (frame p)) = left (seen p k) := funext fun _ => congrFun e₂.symm _
    exact ⟨(s.duration_pos.trans_eq e₁).trans_eq (full p m (by linarith) (by rwa [r, r', ← e₁])).symm, by linarith, e₁.symm, r', r⟩

end FormsAsCovers.Graph.Covered
