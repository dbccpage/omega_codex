import Gln.GaussianModel.AllRanks.EntryTimes.AdelicBumps
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real Grand Grand.Entry Grand.Limit Grand.𝔸 Set Metric
open Grand.Schwartz (size)
open scoped SchwartzMap

variable {n : ℕ} {P X : Type} [Divisors P]

structure HasUnits (c : P → Chain n) : Prop where
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

theorem exists_finite_net {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (F : X → V) {C ε : ℝ} (h : ∀ x, ‖F x‖ ≤ C) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (i : X → I), ∀ x y, i x = i y → ‖F x - F y‖ ≤ ε := by
  obtain ⟨s, fs, H⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : V) C).totallyBounded _ (half_pos hε)
  have (x : X) : ∃ i : s, dist (F x) i.1 < ε / 2 := by simpa using H (mem_closedBall_zero_iff.2 (h x))
  choose i hi using this
  refine ⟨s, fs, i, fun x y e => ?_⟩
  have := hi x
  rw [e] at this
  linarith [dist_triangle_right (F x) (F y) (i y), hi y, dist_eq_norm (F x) (F y)]

theorem exists_size_net (f : X → 𝓢(Euc (Fin n), ℝ)) (k : ℕ) {C ε : ℝ} (hC : 0 < C)
    (h : ∀ x, size (k + 1) (f x) ≤ C) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (i : X → I), ∀ x y, i x = i y → size k (f x - f y) ≤ ε := by
  obtain ⟨R, hR, e⟩ : ∃ R > 0, 2 * C = R * ε := ⟨2 * C / ε, by positivity, by field_simp⟩
  obtain ⟨δ, hδ, e'⟩ : ∃ δ > 0, (1 + R) ^ k * (δ + 2 * C * δ) = ε :=
    ⟨ε / ((1 + R) ^ k * (1 + 2 * C)), by positivity, by field_simp⟩
  obtain ⟨s, fs, H⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : Euc (Fin n)) R).totallyBounded _ hδ
  have := fs.fintype
  have low (g : 𝓢(Euc (Fin n), ℝ)) {j} (l : j ≤ k + 1) (u) : ‖iteratedFDeriv ℝ j g u‖ ≤ size (k + 1) g :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (Schwartz.le_size g l u)
  have (j : ℕ) : FiniteDimensional ℝ (Euc (Fin n) [×j]→L[ℝ] ℝ) :=
    .of_injective ContinuousMultilinearMap.toMultilinearMapLinear ContinuousMultilinearMap.toMultilinearMap_injective
  have (j : Fin (k + 1)) : FiniteDimensional ℝ (s → Euc (Fin n) [×j]→L[ℝ] ℝ) := inferInstance
  obtain ⟨I, fI, i, hi⟩ := exists_finite_net (fun x (j : Fin (k + 1)) (u : s) => iteratedFDeriv ℝ j (f x) u) (C := C)
    (fun x => (pi_norm_le_iff_of_nonneg hC.le).2 fun j => (pi_norm_le_iff_of_nonneg hC.le).2 fun u =>
      (low _ j.2.le _).trans (h x)) hδ
  refine ⟨I, fI, i, fun x y eq => Schwartz.size_le_iff.2 fun j hj u => ?_⟩
  have big : size (k + 1) (f x - f y) ≤ 2 * C := by
    grw [sub_eq_add_neg, Schwartz.size_add_le, Schwartz.size_neg, h, h, two_mul]
  obtain l | l := le_total R ‖u‖
  · have := (Schwartz.le_size (f x - f y) (hj.trans k.le_succ) u).trans big
    rw [pow_succ', mul_assoc, e] at this
    refine le_of_mul_le_mul_left (le_trans ?_ this) hR
    gcongr; linarith
  obtain ⟨v, hv, d⟩ := mem_iUnion₂.1 (H (mem_closedBall_zero_iff.2 l))
  have h₁ : ‖iteratedFDeriv ℝ j (f x - f y : 𝓢(_, ℝ)) v‖ ≤ δ := by
    rw [show ⇑(f x - f y) = ⇑(f x) - ⇑(f y) from rfl, iteratedFDeriv_sub_apply ((f x).contDiffAt _) ((f y).contDiffAt _)]
    exact (pi_norm_le_iff_of_nonneg hδ.le).1 ((pi_norm_le_iff_of_nonneg hδ.le).1 (hi x y eq) ⟨j, by omega⟩) ⟨v, hv⟩
  have h₂ := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j (f x - f y : 𝓢(_, ℝ)))
    (C := 2 * C) (x := v) (y := u)
    (fun _ _ => ((f x - f y).smooth (j + 1 : ℕ)).differentiable_iteratedFDeriv (mod_cast j.lt_succ_self) _)
    (fun a _ => by rw [norm_fderiv_iteratedFDeriv]; exact (low _ (by omega) _).trans big) trivial trivial
  grw [mem_ball_iff_norm.1 d] at h₂
  rw [← e']
  gcongr
  exact (norm_le_norm_add_norm_sub' ..).trans (add_le_add h₁ h₂.le)

structure IsFamily (U : X → P → ℝ) : Prop where
  unit (x) : U x ∈ units P
  net : ∀ ε > 0, ∃ (I : Type) (_ : Finite I) (i : X → I), ∀ x y, i x = i y → SizeLE (fun p => U x p - U y p) ε

namespace IsFamily

variable {U V : X → P → ℝ}

theorem add (h : IsFamily U) (k : IsFamily V) : IsFamily fun x p => U x p + V x p := by
  refine ⟨fun x => add_mem (h.unit x) (k.unit x), fun ε hε => ?_⟩
  obtain ⟨I, _, i, a⟩ := h.net _ (half_pos hε)
  obtain ⟨J, _, j, b⟩ := k.net _ (half_pos hε)
  exact ⟨I × J, inferInstance, fun x => (i x, j x), fun x y e =>
    (((a x y (congrArg (·.1) e)).add (b x y (congrArg (·.2) e))).mono (by simp)).congr fun p => by ring⟩

theorem of_unit {u : P → ℝ} (h : u ∈ units P) {a : X → ℝ} {C : ℝ} (l : ∀ x, |a x| ≤ C) :
    IsFamily fun x p => a x * u p := by
  refine ⟨fun x => Submodule.smul_mem _ (a x) h, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := (IsConvex.of_unit h).exists_size
  have := hM.nonneg
  obtain ⟨I, f, i, H⟩ := exists_finite_net a l (ε := ε / (M + 1)) (by positivity)
  refine ⟨I, f, i, fun x y e => ((hM.mul_left (a x - a y)).mono ?_).congr fun p => by ring⟩
  grw [H x y e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

theorem sum {ι : Type} (s : Finset ι) {U : ι → X → P → ℝ} (h : ∀ i, IsFamily (U i)) :
    IsFamily fun x p => ∑ i ∈ s, U i x p := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_unit (zero_mem (units P)) (a := fun _ : X => 0) fun _ => le_rfl
  | cons i s m ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem exists_finset (h : IsFamily U) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset X, ∀ x p, ∃ y ∈ s, U x p ≤ U y p + ε * majorant p := by
  obtain ⟨I, _, i, a⟩ := h.net ε hε
  refine ⟨(finite_range (rangeSplitting i)).toFinset, fun x p => ⟨rangeSplitting i ⟨_, x, rfl⟩,
    (Finite.mem_toFinset _).2 ⟨_, rfl⟩, ?_⟩⟩
  linarith [(a x _ (apply_rangeSplitting i ⟨_, x, rfl⟩).symm).le p]

theorem bddAbove (h : IsFamily U) (p : P) : BddAbove (range (U · p)) := by
  obtain ⟨s, H⟩ := h.exists_finset one_pos
  obtain ⟨C, hC⟩ := (s.finite_toSet.image fun y => U y p + 1 * majorant p).bddAbove
  exact ⟨C, forall_mem_range.2 fun x => (H x p).elim fun y k => k.2.trans (hC ⟨y, k.1, rfl⟩)⟩

theorem convex (h : IsFamily U) : IsConvex fun p => ⨆ x, U x p := by
  obtain _ | _ := isEmpty_or_nonempty X
  · simpa using IsConvex.zero (P := P)
  exact .of_nets (fun x => .of_unit (h.unit x)) (fun p => isLUB_ciSup (h.bddAbove p)) fun _ => h.exists_finset

end IsFamily

namespace HasUnits

variable {c : P → Chain n} (h : HasUnits c)
include h

theorem cells (f : X → 𝓢(Euc (Fin n), ℝ)) (bd : ∀ k, ∃ C, ∀ x, size k (f x) ≤ C) (M D : ℕ) [NeZero M] [NeZero D]
    (y : X → Fin n → 𝔸f) (hy : ∀ x, y x ∈ lattice (Fin n) (D : ℚ)⁻¹) :
    IsFamily fun x p => (c p).G (Test.cell (f x) (y x) M) := by
  refine ⟨fun x => h.unit _, fun ε hε => ?_⟩
  obtain ⟨k, A, H⟩ := h.bound
  obtain ⟨C, hC⟩ := bd (k + 1)
  have pM : (0 : ℝ) < (D * M : ℕ) := mod_cast NeZero.pos _
  obtain ⟨I, _, i, hi⟩ := exists_size_net f k (C := max C 1) (ε := ε / (max A 1 * (D * M : ℕ) ^ k)) (by positivity)
    (fun x => le_max_of_le_left (hC x)) (by positivity)
  obtain ⟨s, hs⟩ := (isCompact_lattice (ι := Fin n) (q := (D : ℚ)⁻¹)).elim_finite_subcover
    (fun a => (· - a) ⁻¹' lattice (Fin n) M) (fun a => (isOpen_lattice (NeZero.ne _)).preimage (by fun_prop))
    fun a _ => mem_iUnion.2 ⟨a, by simp⟩
  have (x : X) : ∃ a : s, y x - a.1 ∈ lattice (Fin n) M := by simpa using hs (hy x)
  choose j hj using this
  refine ⟨I × s, inferInstance, fun x => (i x, j x), fun x x' e p => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have m : y x - y x' ∈ lattice (Fin n) M := by simpa [e'] using sub_mem (hj x) (hj x')
  have : Test.cell (f x') (y x') M = Test.cell (f x') (y x) M := by
    ext u
    classical
    simp only [Test.cell_apply _ _ (NeZero.ne (M : ℚ))]
    exact if_congr (by rw [← add_mem_cancel_right (y := finite u - y x) m, sub_add_sub_cancel]) rfl rfl
  have l := Nat.le_of_dvd (NeZero.pos _) (Test.level_cell_dvd (N := D * M) (f x - f x') (a := y x) (M := M) (by
    have := nsmul_mem (hy x) M
    rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), ← mul_inv, mul_comm, ← Nat.cast_mul] at this) (by simp))
  have p₁ := majorant_pos p
  have p₂ := (Test.cell (f x - f x') (y x) M).seminorm_nonneg k
  dsimp only
  grw [this, ← map_sub, ← Test.cell_sub, norm_eq_abs, H, Test.gauge, le_max_left A 1, l, Test.seminorm_cell_le, hi x x' e]
  exact le_of_eq (by field_simp)

theorem convex_z : IsConvex fun p => (c p).z :=
  ((IsConvex.of_unit (neg_mem (h.unit _))).max .zero).div_const (log_pos one_lt_two).le

theorem exists_z : ∃ u ∈ units P, ∀ p, (c p).z = max (u p) 0 :=
  ⟨(log 2)⁻¹ • -fun p => (c p).anomaly 2, Submodule.smul_mem _ _ (neg_mem (h.unit _)), fun p => by
    rw [Chain.z, ← max_div_div_right (log_pos one_lt_two).le]; simp [div_eq_inv_mul]⟩

theorem bumps (a : ℝ) (f : 𝓢(Euc (Fin n), ℝ)) (M D : ℕ) [NeZero M] [NeZero D] (u : X → Fin n → 𝔸) {R : ℝ}
    (hu : ∀ x, finite (u x) ∈ lattice (Fin n) (D : ℚ)⁻¹ ∧ ‖real (u x)‖ ≤ R) :
    IsFamily fun x p => a * (c p).G (bump f M (u x)) := by
  convert h.cells (fun x => a • f.compSubConstCLM ℝ (real (u x))) (fun k =>
    ⟨‖a‖ * (((1 + R + 1) * (1 + 1⁻¹)) ^ k * size k f), fun x => ?_⟩) M D _ fun x => (hu x).1 using 3 with x p
  · rw [Test.cell_smul, map_smul, smul_eq_mul]
    congr 2; ext v
    rw [bump, Test.translate_apply, Test.cell_apply _ _ (NeZero.ne _), Test.cell_apply _ _ (NeZero.ne _)]
    classical exact if_congr (by simp) (by simp) rfl
  · have := Schwartz.size_nonneg k f
    grw [Schwartz.size_smul, size_stretch_le one_pos (f := f) (a := real (u x)) (by simp), (hu x).2]

theorem gaps {ι : Type} [Fintype ι] (a : ι → ℝ) (m : ι → ℤ) (f : 𝓢(Euc (Fin n), ℝ)) (M D : ℕ) [NeZero M] [NeZero D]
    {U : Set (Fin n → 𝔸)} {R : ℝ} (hU : ∀ u ∈ U, finite u ∈ lattice (Fin n) (D : ℚ)⁻¹ ∧ ‖real u‖ ≤ R) :
    (IsConvex fun p => -sInf ((fun u => ∑ i, a i * (c p).G (gap f M (m i • u))) '' U)) ∧
      ∀ p, BddBelow ((fun u => ∑ i, a i * (c p).G (gap f M (m i • u))) '' U) := by
  have F : IsFamily fun (u : U) p => -∑ i, a i * (c p).G (gap f M (m i • u.1)) := by
    convert IsFamily.sum .univ fun i => (h.bumps (-a i) f M D (fun _ : U => 0) (R := 0) (by simp)).add
      (h.bumps (a i) f M D (fun u : U => m i • u.1) (R := ‖(m i : ℝ)‖ * R) fun u => ?_) using 3
    · simp only [← Finset.sum_neg_distrib, gap_eq, map_sub]; congr! 1; ring
    · rw [map_zsmul, map_zsmul, norm_zsmul ℝ]
      exact ⟨zsmul_mem (hU u u.2).1 _, by grw [(hU u u.2).2]⟩
  refine ⟨F.convex.congr fun p => ?_, fun p => ?_⟩
  · rw [sInf_image']
    simpa using (Real.mul_iInf_of_nonpos (r := -1) (by simp) fun u : U => ∑ i, a i * (c p).G (gap f M (m i • u.1))).symm
  · obtain ⟨C, hC⟩ := F.bddAbove p
    exact ⟨-C, forall_mem_image.2 fun u hu => neg_le.1 (hC ⟨⟨u, hu⟩, rfl⟩)⟩

end HasUnits

end FormsAsCovers.Infinity.Patch
