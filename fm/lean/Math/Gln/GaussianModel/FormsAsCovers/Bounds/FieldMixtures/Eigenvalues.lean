import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Pieces

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Hall Filter Topology
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing)

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {C D : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D] {X : C} {Z : D}
  {S : Set Site} (ρ : 𝔄 →+* End X) (𝒰 : Ultrafilter (𝔄 × 𝔄))

def share (w : End X) : ℝ := limUnder (𝒰 : Filter (𝔄 × 𝔄)) (mean ρ · w)

theorem tendsto_mean (w : End X) : Tendsto (mean ρ · w) 𝒰 (𝓝 (share ρ 𝒰 w)) := by
  obtain ⟨r, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝒰.map (mean ρ · w)) <| Ultrafilter.mem_map.2 <| univ_mem' fun p =>
    ⟨div_nonneg (RamanujanBound.rank_nonneg _) (RamanujanBound.rank_nonneg _), div_le_one_of_le₀ (RamanujanBound.rank_comp_le_right ..) (RamanujanBound.rank_nonneg _)⟩
  exact tendsto_nhds_limUnder ⟨r, h⟩

structure IsEigen : Prop where
  le : ↑𝒰 ≤ fresh 𝔄
  dvd : ∀ᶠ p : 𝔄 × 𝔄 in 𝒰, p.1 ∣ p.2
  pos : ∀ᶠ p in 𝒰, 0 < rank (piece ρ p)
  mul {x y : 𝔄} : x ⫫ y → share ρ 𝒰 (ρ (x * y)) = share ρ 𝒰 (ρ x) * share ρ 𝒰 (ρ y)

variable {ρ 𝒰}

theorem IsMixture.exists_eigen (h : IsMixture ρ) (W : Words K 𝔄) (big : 0 < len X) {κ : Type} [Fintype κ] (s : S.Countable) {w : κ → End X}
    (ex : ∀ k, ExactOff ρ S (w k)) (c : κ → ℝ) : ∃ 𝒰, IsEigen ρ 𝒰 ∧ ∑ k, c k * size (w k) ≤ len X * ∑ k, c k * share ρ 𝒰 (w k) := by
  classical
  let I := ℕ × Finset (𝔄 × 𝔄) × Finset {T : Set Site // T.Countable}
  choose p off dvd pos bad mul using fun i : I => h.exists_piece W big (s.union (Set.countable_iUnion fun T : i.2.2 => T.1.2))
    (fun k => (ex k).mono Set.subset_union_left) c (fun t : i.2.1 => t.1.1) (·.1.2) (Nat.one_div_pos_of_nat (n := i.1))
  let V : Ultrafilter I := .of atTop
  have late (j : I) : ∀ᶠ i in V, j ≤ i := Ultrafilter.of_le _ (eventually_ge_atTop j)
  have zero : Tendsto (fun i : I => 1 / (i.1 + 1 : ℝ)) V (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun n => (late (n, ∅, ∅)).mono fun _ l => l.1)
  have lim (w) : Tendsto (fun i => mean ρ (p i) w) V _ := tendsto_mean ρ (V.map p) w
  refine ⟨V.map p, ⟨le_iInf₂ fun T t => le_principal_iff.2 ?_, eventually_map.2 (.of_forall dvd), eventually_map.2 (.of_forall pos), fun {x y} d => ?_⟩, ?_⟩
  · exact (late (0, ∅, {⟨T, t⟩})).mono fun i l => (off i).mono <| Set.compl_subset_compl.2 fun _ m =>
      .inr (Set.mem_iUnion.2 ⟨⟨_, l.2.2 (Finset.mem_singleton_self _)⟩, m⟩)
  · exact sub_eq_zero.1 <| tendsto_nhds_unique ((lim _).sub ((lim _).mul (lim _))) <|
      squeeze_zero_norm' ((late (0, {(x, y)}, ∅)).mono fun i l => mul i ⟨_, l.2.1 (Finset.mem_singleton_self _)⟩ d) zero
  · rw [← div_le_iff₀' big]
    simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub zero) (tendsto_finsetSum _ fun k _ => (lim (w k)).const_mul (c k)) bad

namespace IsEigen

variable (e : IsEigen ρ 𝒰)
include e

theorem share_one : share ρ 𝒰 1 = 1 := tendsto_nhds_unique (tendsto_mean ρ 𝒰 1) <| tendsto_const_nhds.congr' <| e.pos.mono fun p h =>
  (div_self h.ne').symm.trans (congrArg (rank · / rank (piece ρ p)) (Category.id_comp (piece ρ p)).symm)

theorem sum_eq_zero {κ : Type} [Fintype κ] (s : S.Countable) (w : κ → End X) (c : κ → ℝ) (ex : ∀ k, ExactOff ρ S (w k))
    (h : ∀ x, Lies Sᶜ x → ∑ k, c k * size (ρ x * w k) = 0) : ∑ k, c k * share ρ 𝒰 (w k) = 0 := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => (tendsto_mean ρ 𝒰 (w k)).const_mul (c k)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [e.dvd, e.le (eventually_off s)]
  rintro ⟨x, y⟩ ⟨a, rfl : y = x * a⟩ o
  obtain ⟨g, fix, oa⟩ := Lies.exists_copy o s (NRing.lies a)
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_mul'] at fix
  obtain ⟨ox, -⟩ := lies_prod.1 o
  rw [← fix.2, fix.1]
  simp only [mean, (ex _).rank_piece ox oa, part, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← map_mul, h _ ox,
    h _ (QuaternionForms.lies_mul ox oa), sub_self, zero_div]

theorem share_congr (s : S.Countable) {v w : End X} (a : ExactOff ρ S v) (b : ExactOff ρ S w) (h : ∀ x, Lies Sᶜ x → size (ρ x * v) = size (ρ x * w)) :
    share ρ 𝒰 v = share ρ 𝒰 w := by
  have := e.sum_eq_zero s ![v, w] ![1, -1] (by simp [a, b]) fun x o => by simp [-End.mul_def, h x o]
  simp at this; linarith

theorem isPure (h : IsMixture ρ) (W : Words K 𝔄) {σ : 𝔄 →+* End Z} (same : ∀ x, size (σ x) = share ρ 𝒰 (ρ x)) : IsPure σ := by
  have one : len Z = 1 := by simpa only [map_one, size_one, e.share_one] using same 1
  have key {x y t : 𝔄} (E : Bool → Bool → 𝔄) (k : ∀ u, u ⫫ x → u ⫫ y → (∀ i j, u ⫫ E i j) →
      2 * size (ρ u * ρ t) + size (ρ u * ρ x * ρ y) = size (ρ u * ρ x) + size (ρ u * ρ y)) : 2 * size (σ t) + size (σ x * σ y) = size (σ x) + size (σ y) := by
    obtain ⟨S, s, o⟩ := exists_lies (![t, x * y, x, y], E)
    obtain ⟨o, oE⟩ := lies_prod.1 o
    have := e.sum_eq_zero s (fun i => ρ (![t, x * y, x, y] i)) ![2, 1, -1, -1] (fun i => h.exactOff (o.apply i)) fun u l => by
      have := k u (l.apart (o.apply 2) disjoint_compl_left) (l.apart (o.apply 3) disjoint_compl_left) fun i j => l.apart ((oE.apply i).apply j) disjoint_compl_left
      simp only [Fin.sum_univ_four, Matrix.cons_val, map_mul, ← mul_assoc]; linarith
    simp only [Fin.sum_univ_four, Matrix.cons_val, ← same] at this
    rw [← map_mul]; linarith
  refine ⟨⟨fun g x => ?_, fun {x y} d => ?_, fun {x y} d => ?_⟩, by simp [one], fun {x y} d => ?_⟩
  · obtain ⟨A, -, o⟩ := (QuaternionForms.one_apart (A := 𝔄) (z := x)).symm.exists_frame
    obtain ⟨S, s, l⟩ := exists_lies (x, g • x, A, g • A)
    simp only [lies_prod] at l
    refine (same _).trans ((e.share_congr s (h.exactOff l.2.1) (h.exactOff l.1) fun u k => ?_).trans (same _).symm)
    obtain ⟨f, fix, m⟩ := Frame.exists_perm₁ (l.2.2.1.apart k disjoint_compl_right) (l.2.2.2.apart k disjoint_compl_right)
    have := h.symm f (u * x)
    rw [smul_mul', fix, o.congr (h := g) (Set.forall_mem_range.2 (Frame.smul_eq_iff.1 m))] at this
    rwa [← map_mul, ← map_mul]
  rotate_left 2
  · change _ * size (σ _) = size (σ x) * size (σ y); rw [one, one_mul, same, same, same, e.mul d]
  all_goals
    obtain ⟨E, un, -, a⟩ := W.exists_units Bool Set.countable_empty (x, y)
    simp only [prod_apart, forall_and] at a
  · change row (σ x) (σ y) + _ = _
    rw [row_units (un.map σ) (fun i j => commute_map σ (a.1 i j)) fun i j => commute_map σ (a.2 i j), ← map_mul, ← map_mul, ← map_add]
    refine key E fun u dx dy dE => ?_
    have c (i j) := commute_map ρ (dE i j)
    rw [map_add, map_mul, map_mul, mul_add, (c ..).left_comm, (c ..).left_comm,
      ← row_units (un.map ρ) (fun i j => (c i j).mul_left (commute_map ρ (a.1 i j))) fun i j => (c i j).mul_left (commute_map ρ (a.2 i j))]
    exact RightExact.row_mul (ρ.map_mul .. ▸ h.right (QuaternionForms.mul_apart dy d)) (commute_map ρ dy.symm) (commute_map ρ d.symm)
  · change column (σ x) (σ y) + _ = _
    rw [column_units (un.map σ) (fun i j => commute_map σ (a.1 i j)) fun i j => commute_map σ (a.2 i j), ← map_mul, ← map_mul, ← map_add]
    refine key E fun u dx dy dE => ?_
    have c (i j) := commute_map ρ (dE i j)
    rw [map_add, map_mul, map_mul, mul_add, (c ..).left_comm, (c ..).left_comm,
      ← column_units (un.map ρ) (fun i j => (c i j).mul_left (commute_map ρ (a.1 i j))) fun i j => (c i j).mul_left (commute_map ρ (a.2 i j))]
    exact LeftExact.column_mul (ρ.map_mul .. ▸ h.left (QuaternionForms.mul_apart dy d)) (commute_map ρ dy.symm) (commute_map ρ d.symm) (commute_map ρ dx)

end IsEigen

end FormsAsCovers.Bound.Field
