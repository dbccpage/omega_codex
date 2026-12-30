import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.MatrixLayout
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.Basic

open Finset Tensor Real Topology Filter TopologicalSpace Discrete
open Fintype (card)
open scoped Pointwise Classical

noncomputable section

namespace TopologicalSpace.NonemptyCompacts

variable (k : NonemptyCompacts Plane)

structure IsLowestRightmost (e : Plane) : Prop where
  mem : e ∈ k
  left_or_above : ∀ x ∈ k, x.1 < e.1 ∨ x.1 = e.1 ∧ e.2 ≤ x.2

theorem exists_isLowestRightmost : ∃ e, k.IsLowestRightmost e := by
  obtain ⟨p, hp, right⟩ := k.isCompact.exists_isMaxOn k.nonempty continuousOn_fst
  have face : IsCompact (k ∩ {x | x.1 = p.1} : Set Plane) :=
    k.isCompact.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨e, ⟨he, same : e.1 = p.1⟩, low⟩ := face.exists_isMinOn ⟨p, hp, rfl⟩ continuousOn_snd
  refine ⟨e, he, fun x hx => ?_⟩
  rw [same]
  exact (right hx).lt_or_eq.imp_right fun eq => ⟨eq, low ⟨hx, eq⟩⟩

variable {k} in
theorem IsLowestRightmost.eventually_mem_convexHull (corner : k.IsLowestRightmost 0) {δ : ℝ}
    (pos : 0 < δ) (lt_one : δ < 1) : ∀ᶠ φ in 𝓝 0, 0 < φ → ∀ x ∈ k,
      δ • (0, 2⁻¹) + x ∈ convexHull ℝ {0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x} := by
  let K : Set Plane := k ∩ {x | 2 * x.2 + δ ≤ 0}
  have compact : IsCompact K := k.isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)
  have strict : ∀ x ∈ K, x.1 < 0 := fun x ⟨hx, (low : 2 * x.2 + δ ≤ 0)⟩ =>
    (corner.2 x hx).resolve_right fun ⟨_, (high : 0 ≤ x.2)⟩ => by linarith
  have left : ∀ᶠ φ in 𝓝 0, ∀ x ∈ K, x.1 < φ * (2 * x.2 + δ) :=
    compact.eventually_forall_of_forall_eventually fun x hx =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [strict x hx])
  filter_upwards [left] with φ left hφ x hx
  have nonpos : x.1 ≤ 0 := (corner.2 x hx).elim le_of_lt (·.1.le)
  have below : x.1 ≤ φ * (2 * x.2 + δ) := by
    obtain low | high := le_total (2 * x.2 + δ) 0
    · exact (left x ⟨hx, low⟩).le
    · exact nonpos.trans (mul_nonneg hφ.le high)
  let w := ![φ * (1 - δ), -x.1 * (1 - δ), φ * (2 * x.2 + δ) - (1 + δ) * x.1]
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> nlinarith
  have total : 0 < ∑ i, w i := sum_pos' nonneg ⟨0, mem_univ _, mul_pos hφ (sub_pos.2 lt_one)⟩
  have mean : univ.centerMass w ![0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x] = δ • (0, 2⁻¹) + x := by
    rw [centerMass, inv_smul_eq_iff₀ total.ne']
    ext <;> simp [w, Fin.sum_univ_three] <;> ring
  exact mean ▸ centerMass_mem_convexHull _ nonneg total (by simp [Fin.forall_fin_succ])

end TopologicalSpace.NonemptyCompacts

namespace Gaussian

open Layout

variable {O κ ι : Type} [NormedDomain O] {F : GeodesicFunctional O} [F.IsHomogeneous]
  {k : NonemptyCompacts Plane}

theorem ghzRateOn_sub_gromovProduct_le {P : NonemptyCompacts Plane} {a b d : Plane}
    (inside : ↑P ⊆ convexHull ℝ ({0, a, b} : Set Plane))
    (mean : ∀ x ∈ k, d + x ∈ convexHull ℝ {0, a + x, b + x}) :
    F.ghzRateOn k - F.gromovProduct a d ≤
      F.ghzRateOn (insert 0 P ⊔ ({a} + k) ⊔ ({b} + k)) - F.ghzRateOn (insert 0 P) := by
  set Y := insert 0 P ⊔ ({a} + k) ⊔ ({b} + k)
  have spans : ↑({d, a, b} + k) ⊆ convexHull ℝ (Y : Set Plane) := by
    rintro _ ⟨p, hp, x, hx : x ∈ k, rfl⟩
    have corners : {0, a + x, b + x} ⊆ (Y : Set Plane) := by simp [Y, Set.insert_subset_iff, *]
    obtain rfl | vertex := hp
    · exact convexHull_mono corners (mean x hx)
    · exact subset_convexHull _ _ (corners (.inr (by simpa using vertex)))
  have sum : F.ghzRateOn {d, a, b} + F.ghzRateOn k ≤ F.ghzRateOn Y :=
    (F.ghzRateOn_add ..).ge.trans (F.ghzRateOn_le_of_subset_convexHull spans)
  have glued : F.ghzRateOn (insert 0 P) + F.ghzRateOn {a, d} ≤
      F.ghzRateOn {d, a, b} + F.ghzRateOn {0, a, d} := by
    grw [F.ghzRateOn_le_of_subset_convexHull (T := {0, a, b})
        (Set.insert_subset (subset_convexHull _ _ (by simp)) inside),
      F.ghzRateOn_mono (T := {d, a, b} ⊔ {0, a, d}), F.ghzRateOn_submodular] <;>
      simp [SetLike.le_def]
  rw [F.ghzRateOn_triangle a d, sub_zero, sub_zero] at glued
  linarith

variable [Fintype κ] [Fintype ι] {n : ℕ}

abbrev logCardMinRowsColumns {A : Type} [Fintype A] (x : Fin n → κ × ι × A) : ℝ :=
  min (log (card (Rearrangement (row ∘ x)))) (log (card (Rearrangement (Prod.snd ∘ x))))

theorem size_mul_exp_le_size_refineByFibres_block {S b a} {x : Fin n → κ × ι × Patterns S}
    (m : Matrix κ ι O) {P} (inside : S.sides ≤ P) (C R) :
    let E := blockLayout b a x
    let μ := blockCoeff x m
    E.size F μ * exp ((F.ghzRateOn (P ⊔ C ⊔ R) - F.ghzRateOn P) * logCardMinRowsColumns x) ≤
      ((E.refineByFibres Block.column C).refineByFibres Block.row R).size F μ := by
  intro E μ
  set L := E.refineByFibres Block.column C
  have coeff_smul (τ : Equiv.Perm (Fin n)) (y) : μ (τ • y) = μ y :=
    τ.symm.prod_comp fun l => m (y.1 l).1 (y.1 l).2.1
  have symmetric (τ : Equiv.Perm (Fin n)) (p s t) :
      E.partitionAt p s t ↔ E.partitionAt p (τ • s) (τ • t) := .symm <|
    τ.symm.forall_congr_right (q := fun l => (arrayLayout S b a).partitionAt p (s.1 l) (t.1 l))
  have symmetric' (τ : Equiv.Perm (Fin n)) (p s t) :
      L.partitionAt p s t ↔ L.partitionAt p (τ • s) (τ • t) :=
    and_congr (symmetric τ ..) (by simp [Setoid.ker_def])
  set V := F.ghzRateOn
  let columns := log (card (Rearrangement (Prod.snd ∘ x)))
  let rows := log (card (Rearrangement (row ∘ x)))
  have first : E.size F μ * exp ((V (P ⊔ C) - V P) * columns) ≤ L.size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F (inside (by simp)) blockLayout_column inside
      symmetric coeff_smul
  have second : L.size F μ * exp ((V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows) ≤
      (L.refineByFibres Block.row R).size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F (.inl (inside (by simp)))
      (inf_le_left.trans blockLayout_row) (sup_le_sup_right inside _) symmetric' coeff_smul
  have gains : (V (P ⊔ C ⊔ R) - V P) * min rows columns ≤
      (V (P ⊔ C) - V P) * columns + (V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows := by
    rw [← sub_add_sub_cancel' (V (P ⊔ C)), add_mul]
    gcongr <;> simp [V, F.ghzRateOn_mono]
  grw [gains, exp_add, ← mul_assoc, first, second]
  exact size_nonneg ..

variable [Nonempty κ] [F.IsCurved] {ε : ℝ}
  (corner : k.IsLowestRightmost 0) (hε : 0 < ε)
include corner hε

variable (κ) in
theorem eventually_ghzRateOn_sub_le : ∀ᶠ S in stageUltrafilter₂, ∃ η ≥ 0,
    η * log (card (κ × Patterns S)) ≤ ε ∧ F.ghzRateOn k - η ≤
      F.ghzRateOn (insert 0 S.sides ⊔ ({S.columnStart} + k) ⊔ ({S.rowStart} + k)) -
        F.ghzRateOn (insert 0 S.sides) := by
  apply eventually_stageUltrafilter₂
  filter_upwards [(eventually_mem_Ioo 0).prod_inl _] with ⟨u, I⟩ ⟨hu, (short : 2 * u < 1)⟩
  let ℓ := log (card (κ × Pattern I))
  have log_card {M : ℕ} (hM : 1 ≤ M) : log (card (κ × (Fin M → Pattern I))) ≤ M * ℓ := by
    simpa [ℓ, log_mul, Fintype.card_pi_const, -Fintype.card_pi, mul_add] using
      le_mul_of_one_le_left (by positivity) (mod_cast hM)
  let limit (δ : ℝ) := (1 + δ - (1 - δ) ^ 2 / (1 + δ)) / u ^ 4
  obtain ⟨δ, small, pos, lt_one⟩ : ∃ δ, limit δ * ℓ < ε ∧ 0 < δ ∧ δ < 1 := by
    have near : ∀ᶠ δ in 𝓝 0, limit δ * ℓ < ε :=
      ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by simpa [limit])
    exact ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  let A (M : ℕ) : Plane := -(width u M, 2⁻¹)
  let B : Plane := (0, 2⁻¹)
  let η (M) := F.gromovProduct (A M) (δ • B)
  have converges : Tendsto (fun M : ℕ => M * η M) atTop (𝓝 (limit δ)) := by
    simpa only [one_smul] using tendsto_mul_gromovProduct F u one_pos pos
  have error : ∀ᶠ M : ℕ in atTop, M * η M * ℓ ≤ ε :=
    (converges.mul_const ℓ).eventually_le_const small
  have thin : ∀ᶠ M in atTop, 0 < width u M →
      ∀ x ∈ k, δ • B + x ∈ convexHull ℝ {0, A M + x, B + x} :=
    (tendsto_width u).eventually (corner.eventually_mem_convexHull pos lt_one)
  filter_upwards [error, thin, eventually_ge_atTop 1] with M error thin hM
  have nonneg : 0 ≤ η M := div_nonneg (sub_nonneg.2 (by grw [map_sub_le_add, add_comm])) zero_le_two
  refine ⟨η M, nonneg, ?error, ?growth⟩
  case error =>
    calc η M * log (card (κ × (Fin M → Pattern I)))
      _ ≤ η M * (M * ℓ) := by grw [log_card hM]
      _ ≤ ε := by linarith
  case growth =>
    have wide : 0 < width u M := by positivity [show 0 < u by simpa using hu.1]
    exact ghzRateOn_sub_gromovProduct_le (edge_sup_edge_subset short.le) (thin wide)

theorem eventually_exists_lt_size_spread (b a) (m : Matrix κ ι O) :
    ∀ᶠ S in stageUltrafilter₂, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S) ζ,
      exp ζ < (blockLayout b a x).size F (blockCoeff x m) →
      ∃ P, exp (ζ + (F.ghzRateOn k * logCardMinRowsColumns x - n * ε)) <
        (((blockLayout b a x).partitionAt.restrict P).spread fun _ => k).size F
          (blockCoeff x m) := by
  filter_upwards
    [eventually_ghzRateOn_sub_le (F := F) κ corner hε] with S ⟨η, hη, thin, grows⟩ n x ζ lt
  set E := blockLayout b a x
  set μ := blockCoeff x m
  set A := S.columnStart
  set B := S.rowStart
  let L := (E.refineByFibres Block.column ({A} + k)).refineByFibres Block.row ({B} + k)
  have rows : (card (Rearrangement (row ∘ x)) : ℝ) ≤ card (κ × Patterns S) ^ n := by
    simpa using Rearrangement.card_mul_prod_le (row ∘ x) (a := 1) (by simp)
  have error : η * logCardMinRowsColumns x ≤ n * ε := by
    grw [← thin, mul_left_comm, ← log_pow, ← rows, logCardMinRowsColumns, min_le_left]
  have large : exp (ζ + (F.ghzRateOn k * logCardMinRowsColumns x - n * ε)) < L.size F μ := by
    grw [← error, ← sub_mul, grows, exp_add, lt]
    exact size_mul_exp_le_size_refineByFibres_block m le_sup_right ..
  obtain ⟨Q, large : _ < F (L.restrict μ Q)⟩ := exists_lt_of_lt_ciSup large
  let T := (E.partitionAt.restrict (Q ∪ {A, B})).spread fun _ => k
  have copied {p q} (hp : p ∈ Q ∪ {A, B}) (hq : q ∈ {p} + k) : T.partitionAt q ≤ E.partitionAt p :=
    fun _ _ known => Partitions.restrict_apply.1
      (known p (by simpa [← SetLike.mem_coe, neg_add_eq_sub] using hq)) hp
  have finer (q : Q) : T.partitionAt q ≤ L.partitionAt q := by
    refine fun s t known => ⟨⟨?own, fun hq => ?column⟩, fun hq => ?row⟩
    case own => exact copied (by simp) ⟨q, rfl, 0, corner.mem, by simp⟩ known
    case column => exact blockLayout_column (copied (by simp [A]) hq known)
    case row => exact blockLayout_row (copied (by simp [B]) hq known)
  exact ⟨_, large.trans_le (comap_le_size F finer)⟩

end Gaussian
