import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.WeightSpaces

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.SimpleP
attribute [local instance 100] LieRing.ofAssociativeRing
open CompactLieGroupWeights
variable {d r : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {L : LieSubalgebra ℂ (Mat d)} {H : RealCoordinateSpace₂ r} {c c' : RealWeightSpace r} {x y : Mat d}

theorem lie_adj (x y : Mat d) : ⁅x, y⁆ᴴ = ⁅yᴴ, xᴴ⁆ := by simp [Ring.lie_def]
theorem wt_lie (h : HasWt T c x) (h' : HasWt T c' y) : HasWt T (c + c') ⁅x, y⁆ := fun Z => by
  rw [leibniz_lie, h, h', smul_lie, lie_smul, LinearMap.add_apply, add_smul]
theorem wt_adj (t : Toral T) (h : HasWt T c x) : HasWt T (-c) xᴴ := fun Z => by
  have := congrArg conjTranspose (h Z)
  rw [lie_adj, (t.2 Z).1.eq, conjTranspose_smul, star_trivial] at this
  rw [← lie_skew, this, LinearMap.neg_apply, neg_smul]
theorem tr_lie (x y z : Mat d) : (⁅x, y⁆ * z).trace = (x * ⁅y, z⁆).trace := by
  simp only [Ring.lie_def, mul_sub, sub_mul, trace_sub, mul_assoc]
  rw [trace_mul_comm y, mul_assoc]
theorem tr_lie_T (h : HasWt T c x) (y Z) : (⁅x, y⁆ * T Z).trace = c Z * (x * y).trace := by
  rw [trace_mul_comm, ← tr_lie, h, smul_mul_assoc, trace_smul, real_smul]
theorem zero_of_orth (C : Cartan T L H) (m : x ∈ L) (h : HasWt T c x) (z : c H = 0) (o : ∀ Z, (x * T Z).trace = 0) : x = 0 := by
  have k := C.2.2.2.2 _ (C.2.2.2.1 x m) (by rw [wt_adj C.1 h, LinearMap.neg_apply, z, neg_zero, zero_smul])
  refine trace_mul_conjTranspose_self_eq_zero_iff.1 ?_
  generalize xᴴ = y at k
  induction k using Submodule.span_induction with
  | mem _ k => obtain ⟨Z, rfl⟩ := k; exact o Z
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
  | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
theorem herm_mem (t : Toral T) (k : x ∈ Submodule.span ℂ (Set.range T)) (h : xᴴ = x) : ∃ Z, x = T Z := by
  have : ∃ p q, x = T p + I • T q := by
    clear h
    induction k using Submodule.span_induction with
    | mem _ k => obtain ⟨Z, rfl⟩ := k; exact ⟨Z, 0, by simp [t.1.map_zero]⟩
    | zero => exact ⟨0, 0, by simp [t.1.map_zero]⟩
    | add _ _ _ _ a b =>
      obtain ⟨p, q, rfl⟩ := a; obtain ⟨p', q', rfl⟩ := b
      exact ⟨p + p', q + q', by simp only [t.1.map_add]; module⟩
    | smul s _ _ a =>
      obtain ⟨p, q, rfl⟩ := a
      refine ⟨s.re • p - s.im • q, s.re • q + s.im • p, ?_⟩
      simp only [t.1.map_add, t.1.map_sub, t.1.map_smul, ← coe_smul]
      match_scalars <;> simp [Complex.ext_iff]
  obtain ⟨p, q, rfl⟩ := this
  refine ⟨p, ?_⟩
  rw [conjTranspose_add, conjTranspose_smul, (t.2 _).1.eq, (t.2 _).1.eq, star_def, conj_I] at h
  linear_combination (norm := module) (-1 / 2 : ℂ) • h

variable (T L H) in
def pos : Set (Mat d) := {x | x ∈ L ∧ ∃ c, HasWt T c x ∧ 0 < c H}
variable (T L H) in
def der : Set (Mat d) := {z | ∃ x ∈ pos T L H, ∃ y ∈ pos T L H, ⁅x, y⁆ = z}
theorem der_sub : der T L H ⊆ pos T L H := by
  rintro _ ⟨x, ⟨m, c, h, p⟩, y, ⟨m', c', h', p'⟩, rfl⟩
  exact ⟨L.lie_mem m m', _, wt_lie h h', add_pos p p'⟩
theorem span_inv {S : Set (Mat d)} (h : S ⊆ pos T L H) (Z) : ∀ x ∈ Submodule.span ℂ S, ⁅T Z, x⁆ ∈ Submodule.span ℂ S :=
  (Submodule.span_le (p := (Submodule.span ℂ S).comap (adT T Z))).2 fun x m => by
    obtain ⟨-, c, k, -⟩ := h m
    show ⁅T Z, x⁆ ∈ Submodule.span ℂ S
    rw [k]; exact Submodule.smul_mem _ (c Z : ℂ) (Submodule.subset_span m)

end SimpleP
open CompactLieGroupWeights SimpleP
attribute [local instance 100] LieRing.ofAssociativeRing
theorem s_simple : St_simple := by
  intro d r T L H C
  have t := C.1
  obtain ⟨l, e, a, he, orth, sup⟩ := exists_orthonormal_weightMatrices_complement t (Submodule.span_mono (der_sub (T := T) (L := L) (H := H))) (span_inv der_sub) (span_inv subset_rfl)
  obtain ⟨l', b, w, hb, -, supL⟩ := exists_orthonormal_weightMatrices_complement t (D := ⊥) (N := L.toSubmodule) bot_le (by simp) fun Z x m => L.lie_mem (C.2.2.1 Z) m
  rw [bot_sup_eq] at supL
  rw [← Submodule.span_union] at sup
  have ew : ∀ i, HasWt T (a i) (e i) := fun i => hasWt_iff.2 (he i).2.1
  have eL : ∀ i, e i ∈ L := fun i => (Submodule.span_le (p := L.toSubmodule)).2 (fun x m => m.1) (he i).1
  have e0 : ∀ i, e i ≠ 0 := fun i z => by simpa [z] using orth i i
  have ap : ∀ i, 0 < a i H := fun i => by
    obtain ⟨s, ⟨-, c, k, p⟩, n, m⟩ := extract' _ (comm_ad t) (S := pos T L H) (fun s ⟨_, c, k, _⟩ => ⟨c, hasWt_iff.1 k⟩) (he i).2.1 (he i).1 (e0 i)
    rwa [wt_eq _ m (hasWt_iff.1 k) n]
  have xw : ∀ i k, HasWt T (a i + -a k) ⁅e i, (e k)ᴴ⁆ := fun i k => wt_lie (ew i) (wt_adj t (ew k))
  have xL : ∀ i k, ⁅e i, (e k)ᴴ⁆ ∈ L := fun i k => L.lie_mem (eL i) (C.2.2.2.1 _ (eL k))
  have gt : ∀ i k, a k H < a i H → ⁅e i, (e k)ᴴ⁆ = 0 := fun i k g => by
    refine trace_mul_conjTranspose_self_eq_zero_iff.1 ?_
    rw [tr_lie, ← lie_adj]
    exact (he i).2.2 _ (Submodule.subset_span ⟨_, ⟨xL i k, _, xw i k, by simpa using g⟩, _, ⟨eL k, _, ew k, ap k⟩, rfl⟩)
  have : ∀ i, ∃ Z, ⁅e i, (e i)ᴴ⁆ = T Z := fun i => herm_mem t (C.2.2.2.2 _ (xL i i) (by rw [xw]; simp)) (by rw [lie_adj, conjTranspose_conjTranspose])
  choose h hh using this
  set K := LieSubalgebra.lieSpan ℂ (Mat d) (Set.range T ∪ Set.range e ∪ Set.range fun i => (e i)ᴴ)
  have fin : ∀ c, ∀ x ∈ L, x ≠ 0 → HasWt T c x → ∃ j, w j = c := fun c x m n k => by
    obtain ⟨_, ⟨j, rfl⟩, n, m⟩ := extract' _ (comm_ad t) (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hb j).2.1⟩) (hasWt_iff.1 k) (supL m) n
    exact ⟨j, wt_eq _ (hb j).2.1 m n⟩
  have key : ∀ j, ∀ x ∈ L, x ≠ 0 → HasWt T (w j) x → 0 < w j H → (x ∈ K ∧ xᴴ ∈ K) ∧ w j ∈ cone a := fun j => by
    have wf : WellFounded fun j k => w j H < w k H := @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩
    induction j using wf.induction with | _ j ih
    intro x m n k p
    have S : ∀ s ∈ der T L H ∪ Set.range e, s ≠ 0 → s ∈ ws (adT T) (w j) → (s ∈ K ∧ sᴴ ∈ K) ∧ w j ∈ cone a := by
      rintro _ (⟨y, ⟨m, c, k, p⟩, z, ⟨m', c', k', p'⟩, rfl⟩ | ⟨i, rfl⟩) n q
      · have y0 : y ≠ 0 := fun z => n (by simp [z])
        have z0 : z ≠ 0 := fun z => n (by simp [z])
        obtain ⟨j₁, rfl⟩ := fin c y m y0 k
        obtain ⟨j₂, rfl⟩ := fin c' z m' z0 k'
        have E := wt_eq _ q (hasWt_iff.1 (wt_lie k k')) n
        have A := ih j₁ (by rw [E]; simpa using p') y m y0 k p
        have B := ih j₂ (by rw [E]; simpa using p) z m' z0 k' p'
        exact ⟨⟨K.lie_mem A.1.1 B.1.1, lie_adj y z ▸ K.lie_mem B.1.2 A.1.2⟩, E ▸ add_mem A.2 B.2⟩
      · exact ⟨⟨LieSubalgebra.subset_lieSpan (.inl (.inr ⟨i, rfl⟩)), LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)⟩,
          AddSubmonoid.subset_closure ⟨i, wt_eq _ (he i).2.1 q n⟩⟩
    have W : ∀ s ∈ der T L H ∪ Set.range e, ∃ ν, s ∈ ws (adT T) ν := by
      rintro s (m | ⟨i, rfl⟩)
      · obtain ⟨-, c, k, -⟩ := der_sub m; exact ⟨c, hasWt_iff.1 k⟩
      · exact ⟨_, (he i).2.1⟩
    have xs := sup (Submodule.subset_span ⟨m, _, k, p⟩)
    obtain ⟨s, s1, s2, s3⟩ := extract' _ (comm_ad t) W (hasWt_iff.1 k) xs n
    refine ⟨?_, (S s s1 s2 s3).2⟩
    have := extract _ (comm_ad t) W (hasWt_iff.1 k) xs
    clear xs k n m
    induction this using Submodule.span_induction with
    | mem s k => by_cases z : s = 0; exacts [by simp [z], (S s k.1 z k.2).1]
    | zero => simp
    | add _ _ _ _ a b => rw [conjTranspose_add]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
    | smul _ _ _ a => rw [conjTranspose_smul]; exact ⟨K.smul_mem _ a.1, K.smul_mem _ a.2⟩
  refine ⟨l, a, h, e, ⟨t, ew, fun i k => ?_⟩, fun i Z => ?_, ap, le_antisymm (fun x m => ?_) (LieSubalgebra.lieSpan_le.2 ?_), fun c x m n k p => ?_⟩
  · split_ifs with q
    · exact q ▸ hh i
    rcases lt_trichotomy (a k H) (a i H) with g | g | g
    · exact gt i k g
    · exact zero_of_orth C (xL i k) (xw i k) (by simp [g]) fun Z => by rw [tr_lie_T (ew i), orth, ite_eq_right (Ne.symm q), mul_zero]
    · simpa [lie_adj] using congrArg conjTranspose (gt k i g)
  · rw [← hh, tr_lie_T (ew i), orth, ite_eq_left rfl, mul_one]
  · refine (Submodule.span_le (p := K.toSubmodule)).2 ?_ (supL m)
    rintro _ ⟨j, rfl⟩
    by_cases n : b j = 0
    · simp [n]
    have k := hasWt_iff.2 (hb j).2.1
    rcases lt_trichotomy 0 (w j H) with g | g | g
    · exact (key j _ (hb j).1 n k g).1.1
    · exact (Submodule.span_le (p := K.toSubmodule)).2 (fun y m => LieSubalgebra.subset_lieSpan (.inl (.inl m)))
        (C.2.2.2.2 _ (hb j).1 (by rw [k, ← g, zero_smul]))
    · have n' : (b j)ᴴ ≠ 0 := by simpa using n
      obtain ⟨j', E⟩ := fin _ _ (C.2.2.2.1 _ (hb j).1) n' (wt_adj t k)
      simpa using (key j' _ (C.2.2.2.1 _ (hb j).1) n' (E ▸ wt_adj t k) (by rw [E]; simpa using g)).1.2
  · rintro _ ((⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [C.2.2.1 Z, eL i, C.2.2.2.1 _ (eL i)]
  · obtain ⟨j, rfl⟩ := fin c x m n k
    exact (key j x m n k p).2

end GeneralLinearForms.Unique
