import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.Ramanujan.Pigeonhole.SubspaceToMap
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace FormsAsCovers.Hall

open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Maass

variable {A : Type*} [Ring A] [Norm A] [IsRank A] {R : Type} [OpField R] {S T : Set Site} {ι κ μ : Type} [Fintype ι] [Finite κ] [Finite μ] {ε : ℝ}

private theorem general_image_op {L : Lin} [Tensor L] [Complete L] [Products L] {ρ : Op L →+* A} (s : S.Countable) (t : T.Countable) (d : Disjoint S T)
    {w : A} (h : w ∈ wild ρ S) (a : μ → Op L) (pos : 0 < ε) : ∃ x : Op L, Lies Tᶜ x ∧ ‖x‖ = ‖w‖ ∧ ∀ m, ‖ρ (a m) * w‖ ≤ ‖a m * x‖ + ε := by
  have proj {S : Set Site} (c : S.Countable) {X : L.Sub Unit} (o : On Sᶜ X) : ∃ q : Op L, q * q = q ∧ q.range = X ∧ Lies Sᶜ q := by
    obtain ⟨q, i, -, -, r, l, o⟩ := RamanujanBound.Pigeon.exists_between (e := 1) c (one_mul _) (.of_fixed smul_one) o (by simp) le_rfl (by simpa using rk_le_one X)
    exact ⟨q, i, (eq_of_le_of_rk_le l r.le).symm, o⟩
  obtain ⟨Q, G, P, -, r, off, hall, near⟩ := HallLemma.general (L := L) (k := ⊤) (N := ⊤) (J := fun m => (a m).ker) Products.out.rich s t trivial (On S).top
    (IsRank.nonneg w) (by simpa using IsRank.left 1 w) (half_pos pos) fun _ => Nullstellensatz.Constants.le_baseConstantPart trivial
  obtain ⟨x, -, e, o⟩ := proj t (On.mono hall.on_sites (d.union_left off.symm).subset_compl_right)
  refine ⟨x, o, by rw [← r, ← e]; rfl, fun m => ?_⟩
  obtain ⟨-, J, j, l⟩ := near m
  have := hall.near (X := ⊤) (On _).top j (a m).ker
  obtain ⟨p, i, f, o⟩ := proj s (hallSub_off (N := ⊤) (r := rk G) (J := (a m).ker) (On Sᶜ).top)
  have pow (X : L.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]
  rw [hallRank, ← f, r, pow, pow, inf_top_eq, top_inf_eq, ← e, ← norm_mul_eq_excess_range_ker, ← norm_mul_eq_excess_range_ker] at this
  rw [show ρ (a m) * w = ρ (a m * p) * w + ρ (a m) * (ρ (1 - p) * w) by simp only [map_mul, map_sub, ρ.map_one]; noncomm_ring]
  grw [IsRank.add_le, IsRank.left (ρ (a m * p)), IsRank.right (ρ (a m)), norm_mul_wild s h (sub_mem (one_mem (lying _ _)) o), norm_act, rank_one_sub i]
  simp at this; linarith

theorem general_image {ρ : R →+* A} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {w : A} (h : w ∈ wild ρ S) (a : μ → R) (pos : 0 < ε) :
    ∃ x : R, Lies Tᶜ x ∧ ‖x‖ = ‖w‖ ∧ ∀ m, ‖ρ (a m) * w‖ ≤ ‖a m * x‖ + ε := by
  obtain ⟨x, o, r, l⟩ := general_image_op (ρ := ρ.comp (ofOp R).toRingHom) (w := w) s t d (mem_wild.2 fun x o => mem_wild.1 h _ ((ofOp R).lies_iff.2 o))
    (fun m => toOp R (a m)) pos
  refine ⟨ofOp R x, (ofOp R).lies_iff.2 o, ((ofOp R).rank_map x).trans r, fun m => ?_⟩
  have := (ofOp R).rank_map (toOp R (a m) * x)
  simp only [map_mul] at this
  simpa [← this] using l m

theorem exists_graph_near (t : T.Countable) {e x : R} (oe : Lies Tᶜ e) (ox : Lies Tᶜ x) (i : e * e = e) :
    ∃ y, Lies Tᶜ y ∧ e * y = e ∧ y * e = y ∧ ‖x - y * x‖ ≤ ‖x‖ - ‖e * x‖ := by
  obtain ⟨y, o, h⟩ : ∃ y, Lies Tᶜ y ∧ e * x * y * (e * x) = e * x := by
    obtain ⟨y, h⟩ := OpField.regular (e * x)
    obtain ⟨g, f, o⟩ := Lies.exists_copy (x := e * x) ((lying R _).mul_mem oe ox) t (Nominal.lies y)
    exact ⟨_, o, by rw [← f, ← smul_mul', ← smul_mul', h]⟩
  rw [← mem_lying] at *
  refine ⟨e + (1 - e) * x * y * e, mem_lying.1 (by apply_rules [add_mem, mul_mem, sub_mem, one_mem]), by simp [mul_add, ← mul_assoc, mul_sub, i],
    by simp [add_mul, mul_assoc, i], ?_⟩
  obtain ⟨g, k⟩ := OpField.regular x
  have := IsRank.sub_idem (p := g * x * y * (e * x)) (f := g * x)
    (by linear_combination (norm := noncomm_ring) g * x * y * (e * k * (y * (e * x)) + h))
    (by linear_combination (norm := noncomm_ring) g * x * y * e * k) (by linear_combination (norm := noncomm_ring) g * k * (y * (e * x)))
  rw [show x - (e + (1 - e) * x * y * e) * x = x * (g * x - g * x * y * (e * x)) by
    linear_combination (norm := noncomm_ring) h - k + k * (y * (e * x))]
  refine (rank_mul_le_right ..).trans (this.trans_le (sub_le_sub (rank_mul_le_right ..) (le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_right (e * x) _))))
  linear_combination (norm := noncomm_ring) -(e * k * (y * (e * x)) + h)

theorem general_left {ρ : R →+* A} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {w : κ → A} (h : ∀ k, w k ∈ wild ρ S) (c : μ → R) (a : μ → ι → R)
    (k : ι → κ) (pos : 0 < ε) :
    ∃ x : κ → R, (∀ k, Lies Tᶜ (x k)) ∧ ∀ m, ‖ρ (c m) + ∑ i, ρ (a m i) * w (k i)‖ ≤ ‖c m + ∑ i, a m i * x (k i)‖ + ε := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨U, u, o⟩ := exists_lies (c, a)
  simp only [lies_prod, lies_pi] at o
  obtain ⟨E, V, units, v, off, l⟩ := exists_units (Option κ) R (s.union (t.union u))
  simp only [Set.disjoint_union_left] at off
  have cw (i j k) := wild_commute (h k) (l i j) off.1
  have cU {x : R} (o : Lies U x) (i j) := ((l i j).apart o off.2.2.symm).commute
  have lT (i j) : E i j ∈ lying R Tᶜ := (l i j).mono off.2.1.subset_compl_left
  have n0 : (0 : ℝ) < Fintype.card (Option κ) := by positivity
  have units' := units.map ρ
  let Γ := ρ (E none none) + ∑ k, ρ (E (some k) none) * w k
  let B (m) := c m * E none none + ∑ i, a m i * E none (k i)
  have mem (i j) : ρ (E i j) ∈ wild ρ (S ∪ V) := wild_of_lies ((l i j).mono (by simp))
  obtain ⟨x, ox, r, le⟩ := general_image (w := Γ) (s.union v) t (d.union_left off.2.1.symm)
    (add_mem (mem _ _) (sum_mem fun k _ => mul_mem (mem _ _) (wild_mono (h k) (by simp)))) (Option.elim · (E none none) B) (half_pos (div_pos pos n0))
  obtain ⟨y, oy, ey, ye, near⟩ := exists_graph_near t (lT none none) ox (by simp [units.mul])
  replace near : ‖x - y * x‖ ≤ ε / Fintype.card (Option κ) / 2 := by
    have a := le none; have b := IsRank.right Γ (ρ (E none none))
    rw [Option.elim, show ρ (E none none) * Γ = ρ (E none none) by simp [Γ, mul_add, mul_sum, units'.mul, units'.mul']] at a
    rw [show Γ * ρ (E none none) = Γ by simp [Γ, add_mul, sum_mul, mul_assoc, ← (cw _ _ _).eq, units'.mul, units'.mul']] at b
    linarith
  refine ⟨fun k => entry E k none y, fun k => mem_lying.1 (sum_mem fun _ _ => mul_mem (mul_mem (lT ..) oy) (lT ..)), fun m => ?_⟩
  have p : ρ (B m) * Γ = ρ (E none none) * (ρ (c m) + ∑ i, ρ (a m i) * w (k i)) := by
    simp only [B, map_add, map_sum, map_mul, add_mul, sum_mul]
    simp [Γ, mul_add, mul_sum, mul_assoc, units'.mul, units'.mul', ((cU (o.1 m) _ _).map ρ).eq, ((cU (o.2 m _) _ _).map ρ).left_comm]
  have q : B m * y = E none none * (c m + ∑ i, a m i * entry E (k i) none y) := by
    simp [B, add_mul, sum_mul, mul_add, mul_sum, mul_assoc, ey, ye, (cU (o.1 m) _ _).eq, (cU (o.2 m _) _ _).left_comm, units.mul_entry]
  have : ‖B m * x‖ ≤ ‖B m * y‖ + ‖x - y * x‖ := by
    rw [show B m * x = B m * y * x + B m * (x - y * x) by noncomm_ring]; exact norm_add_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)
  rw [← units'.norm_corner (x := ρ (c m) + ∑ i, ρ (a m i) * w (k i))
      (fun _ _ => ((cU (o.1 m) ..).map ρ).add_right (.sum_right _ _ _ fun i _ => ((cU (o.2 m i) ..).map ρ).mul_right (cw ..))) none,
    ← units.norm_corner (x := c m + ∑ i, a m i * entry E (k i) none y)
      (fun _ _ => (cU (o.1 m) ..).add_right (.sum_right _ _ _ fun i _ => (cU (o.2 m i) ..).mul_right (units.commute ..))) none, ← p, ← q,
    ← mul_div_cancel₀ ε n0.ne', ← mul_add]
  have k := le (some m); rw [Option.elim] at k
  gcongr; linarith

theorem norm_block [DecidableEq ι] {E : Option ι → Option ι → A} (h : IsUnits E) {u v : ι → A} (a : ∀ i j k, Commute (E i j) (u k))
    (b : ∀ i j k, Commute (E i j) (v k)) : ‖∑ i, u i * v i‖ =
      Fintype.card (Option ι) * (‖1 - E none none - ∑ i, E (some i) none * v i + ∑ i, E none (some i) * u i‖ - ‖1 - E none none‖) := by
  rw [IsRank.block, add_sub_cancel_right, ← h.norm_corner (x := ∑ i, u i * v i) (fun _ _ => .sum_right _ _ _ fun _ _ => (a ..).mul_right (b ..)) none]
  all_goals simp [mul_sum, sum_mul, mul_assoc, ← (a _ _ _).left_comm, ← (a _ _ _).eq, ← (b _ _ _).eq, h.mul, h.mul']

theorem exists_general {ρ : R →+* A} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {w : κ → A} (h : ∀ k, w k ∈ wild ρ S) (a b : μ → ι → R)
    (k : ι → κ) (pos : 0 < ε) :
    ∃ x : κ → R, (∀ k, Lies Tᶜ (x k)) ∧ ∀ m, ‖∑ i, ρ (a m i) * w (k i) * ρ (b m i)‖ ≤ ‖∑ i, a m i * x (k i) * b m i‖ + ε := by
  classical
  obtain ⟨U, u, o⟩ := exists_lies (a, b)
  simp only [lies_prod, lies_pi] at o
  obtain ⟨E, V, units, v, off, l⟩ := exists_units (Option ι) R (s.union u)
  rw [Set.disjoint_union_left] at off
  have cU {x : R} (o : Lies U x) (i j) := ((l i j).apart o off.2.symm).commute
  have n0 : (0 : ℝ) < Fintype.card (Option ι) := by positivity
  obtain ⟨x, ox, le⟩ := general_left s (t.union v) (d.union_right off.1) h (fun m => 1 - E none none - ∑ i, E (some i) none * b m i)
    (fun m i => E none (some i) * a m i) k (div_pos pos n0)
  refine ⟨x, fun k => (ox k).mono (by simp), fun m => ?_⟩
  rw [norm_block (units.map ρ) (fun _ _ _ => ((cU (o.1 m _) ..).map ρ).mul_right (wild_commute (h _) (l ..) off.1)) fun _ _ _ => (cU (o.2 m _) ..).map ρ,
    norm_block units (fun _ _ _ => (cU (o.1 m _) ..).mul_right ((l ..).apart (ox _) (by grind)).commute) fun _ _ _ => cU (o.2 m _) ..,
    ← mul_div_cancel₀ ε n0.ne', ← mul_add]
  have a := norm_act ρ (1 - E none none); have b := le m
  simp only [map_sub, ρ.map_one, map_sum, map_mul, mul_assoc] at a b
  gcongr _ * ?_; linarith

end FormsAsCovers.Hall
