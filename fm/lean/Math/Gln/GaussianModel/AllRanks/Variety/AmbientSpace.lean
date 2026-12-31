import Gln.GaussianModel.AllRanks.Variety.Systems
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {n : ℕ} {S S' T T' : Set F}

theorem exists_module {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N] (m : Module R M) (π : R →+* S) (q : M →+ N)
    (a : Surjective π) (b : Surjective q) (h : ∀ r x, π r = 0 → q (r • x) = 0) (k : ∀ (r : R) x, q x = 0 → q (r • x) = 0) :
    ∃ _ : Module S N, ∀ r x, π r • q x = q (r • x) := by
  let _ : SMul S N := ⟨fun s x => q (surjInv a s • surjInv b x)⟩
  have e r x : π r • q x = q (r • x) := by
    have u := h (surjInv a (π r) - r) (surjInv b (q x)) (by simp [surjInv_eq])
    have v := k r (surjInv b (q x) - x) (by simp [surjInv_eq])
    simp only [sub_smul, smul_sub, map_sub, sub_eq_zero] at u v
    exact u.trans v
  refine ⟨.ofMinimalAxioms ?_ ?_ ?_ ?_, e⟩ <;>
    simp only [a.forall, b.forall, ← map_add, ← map_mul, ← map_one π, e, smul_add, add_smul, mul_smul, one_smul, implies_true]

@[simp] theorem norm_hom {F' : Type} [OpField F'] (φ : F →+* F') (s : F) : ‖φ s‖ = ‖s‖ := Bezout.rkOf_hom φ s

@[simp] theorem map_ev {F' : Type} [OpField F'] (φ : F →ₒ F') (s : F) : φ (ev s) = ev (φ s) := map_move _ φ (by simp) s

@[simp] theorem map_oddEmbedding {F' : Type} [OpField F'] (φ : F →ₒ F') (s : F) : φ (od s) = od (φ s) := map_move _ φ (by simp) s

theorem lies_ev (s : F) : Lies (range GaussianFoundations.TestsBoundedBy.even) (ev s) := image_univ ▸ lies_move _ (Nominal.lies s)

theorem lies_range_odd_oddEmbedding (s : F) : Lies (range GaussianFoundations.TestsBoundedBy.odd) (od s) := image_univ ▸ lies_move _ (Nominal.lies s)

theorem disjoint_halves : Disjoint (range GaussianFoundations.TestsBoundedBy.even) (range GaussianFoundations.TestsBoundedBy.odd) := by
  simp [Set.disjoint_left, GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd]

theorem evenEmbedding_apart_oddEmbedding {F' : Type} [OpField F'] (s : F) (t : F') : ev s ⫫ od t := (lies_ev s).apart (lies_range_odd_oddEmbedding t) disjoint_halves

variable (K) in
def corner (n : ℕ) : K := (exists_idempotent K (r := (n : ℝ)⁻¹) (by positivity) (Nat.cast_inv_le_one n)).choose

theorem corner_spec : corner K n * corner K n = corner K n ∧ ‖corner K n‖ = (n : ℝ)⁻¹ := 
  (exists_idempotent K (r := (n : ℝ)⁻¹) (by positivity) (Nat.cast_inv_le_one n)).choose_spec

variable (K) in
def size (n : ℕ) (z : F) : ℝ := n * excess K n {od (emb K F (corner K n)) * z} ∅

theorem size_nonneg (z : F) : 0 ≤ size K n z := mul_nonneg n.cast_nonneg excess_nonneg

theorem size_add_le (z w : F) : size K n (z + w) ≤ size K n z + size K n w := by
  grw [size, size, size, ← mul_add, ← excess_union, mul_add _ z]
  exact mul_le_mul_of_nonneg_left (excess_le_of_span (singleton_subset_iff.2 (add_mem (subset_span (by simp)) (subset_span (by simp)))) (by simp))
    n.cast_nonneg

theorem size_mul_le (z : F) (a : K) : size K n (z * emb K F a) ≤ size K n z :=
  mul_le_mul_of_nonneg_left (excess_le_of_span (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨op a, mul_assoc ..⟩)) (by simp)) n.cast_nonneg

theorem size_ev_le (s z : F) : size K n (ev s * z) ≤ size K n z := by
  rw [size, ← (evenEmbedding_apart_oddEmbedding s _).commute.left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using excess_lmul (K := K) (ev s) {od (emb K F (corner K n)) * z} ∅) n.cast_nonneg

theorem size_le_norm (z : F) : size K n z ≤ n * ‖od (emb K F (corner K n)) * z‖ :=
  mul_le_mul_of_nonneg_left (excess_le_norm (by simp)) n.cast_nonneg

theorem size_ev_le_norm (s z : F) : size K n (ev s * z) ≤ ‖s‖ := by
  grw [size_le_norm, ← mul_assoc, rank_mul_le_left, (evenEmbedding_apart_oddEmbedding s _).symm.rank_mul, norm_hom, norm_hom, OpHom.rank_map, corner_spec.2, ← mul_assoc,
    mul_inv_le_one, one_mul]

theorem Rk_smul_le {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] (a : K) (z : M) (Y) : Rk (Kᵐᵒᵖ ∙ op a • z) Y ≤ .ofReal ‖a‖ := by
  obtain ⟨b, h⟩ := OpField.regular a
  refine (Bezout.Rk_span_le (a := 1 - b * a) ?_).trans ?_
  · rw [← mul_smul, ← op_mul, mul_sub, ← mul_assoc, h]; simp
  · rw [rkOf_field, rank_one_sub (by rw [mul_assoc, ← mul_assoc a, h]), rank_quasi_mul h, sub_sub_cancel]

theorem size_mul_le_norm (z : F) (a : K) : size K n (z * emb K F a) ≤ ‖a‖ := by
  obtain rfl | p := n.eq_zero_or_pos
  · simp [size]
  rw [size, ← mul_assoc, ← le_div_iff₀' (by positivity)]
  exact (excess_le (y := 0) (r := ‖a‖ / n) (by positivity) ((Rk_smul_le a (_ : F) _).trans (by rw [mul_div_cancel₀ _ (by positivity)]))).trans (by simp)

variable (K F) (U : Ultrafilter I) (κ : I → ℕ)

def null : AddSubgroup (I → F) where
  carrier := {z | Tendsto (fun i => size K (κ i) (z i)) U (𝓝 0)}
  zero_mem' := by simp [size, excess_eq_zero]
  add_mem' h k := squeeze_zero (fun _ => size_nonneg _) (fun _ => size_add_le ..) (by simpa using Tendsto.add h k)
  neg_mem' {z} h := squeeze_zero (fun _ => size_nonneg _) (fun i => by simpa using size_mul_le (z i) (-1 : K)) h

def Ambient : Type := (I → F) ⧸ null K F U κ

namespace Ambient

instance instAddCommGroup : AddCommGroup (Ambient K F U κ) := inferInstanceAs (AddCommGroup (_ ⧸ _))

variable {F}

def mk : (I → F) →+ Ambient K F U κ := QuotientAddGroup.mk' _

theorem mk_surjective : Surjective (mk (F := F) K U κ) := QuotientAddGroup.mk'_surjective _

variable {K U κ}

theorem mk_eq_zero {z : I → F} : mk K U κ z = 0 ↔ Tendsto (fun i => size K (κ i) (z i)) U (𝓝 0) := QuotientAddGroup.eq_zero_iff z

theorem mk_eq_zero_of_le {z : I → F} {f : I → ℝ} (h : ∀ i, size K (κ i) (z i) ≤ f i) (t : Tendsto f U (𝓝 0)) : mk K U κ z = 0 :=
  mk_eq_zero.2 (squeeze_zero (fun _ => size_nonneg _) h t)

variable [Countable I]

theorem exists_left : ∃ _ : Module (UltraPower F U) (Ambient K F U κ), ∀ s z : I → F,
    UltraPower.mk U s • mk K U κ z = mk K U κ fun i => ev (s i) * z i :=
  exists_module (.compHom (I → F) ((ev (F := F)).compLeft I)) _ _ (UltraPower.mk_surjective U) (mk_surjective K U κ)
    (fun _ _ h => mk_eq_zero_of_le (fun _ => size_ev_le_norm ..) (tendsto_zero_iff_norm_tendsto_zero.1 ((UltraPower.mk_eq_zero U).1 h)))
    fun _ _ h => mk_eq_zero_of_le (fun _ => size_ev_le ..) (mk_eq_zero.1 h)

theorem exists_right : ∃ _ : Module (UltraPower K U)ᵐᵒᵖ (Ambient K F U κ), ∀ (a : (I → K)ᵐᵒᵖ) (z : I → F),
    op (UltraPower.mk U a.unop) • mk K U κ z = mk K U κ fun i => z i * emb K F (a.unop i) :=
  exists_module (.compHom (I → F) ((emb K F).toRingHom.compLeft I).op) (UltraPower.mk U).op _
    (op_surjective.comp ((UltraPower.mk_surjective U).comp unop_surjective)) (mk_surjective K U κ)
    (fun _ _ h => mk_eq_zero_of_le (fun _ => size_mul_le_norm ..)
      (tendsto_zero_iff_norm_tendsto_zero.1 ((UltraPower.mk_eq_zero U).1 (congrArg unop h))))
    fun _ _ h => mk_eq_zero_of_le (fun _ => size_mul_le ..) (mk_eq_zero.1 h)

instance : Module (UltraPower F U) (Ambient K F U κ) := exists_left.choose

instance : Module (UltraPower K U)ᵐᵒᵖ (Ambient K F U κ) := exists_right.choose

theorem mk_smul (s z : I → F) : UltraPower.mk U s • mk K U κ z = mk K U κ fun i => ev (s i) * z i := exists_left.choose_spec s z

theorem op_smul (a : I → K) (z : I → F) : op (UltraPower.mk U a) • mk K U κ z = mk K U κ fun i => z i * emb K F (a i) :=
  exists_right.choose_spec (op a) z

instance : SMulCommClass (UltraPower F U) (UltraPower K U)ᵐᵒᵖ (Ambient K F U κ) :=
  ⟨by simp [(UltraPower.mk_surjective U).forall, (mk_surjective K U κ).forall, mk_smul, op_smul, mul_assoc]⟩

variable (U κ) in
def lim (A : I → Submodule Kᵐᵒᵖ F) : Submodule (UltraPower K U)ᵐᵒᵖ (Ambient K F U κ) where
  carrier := {ξ | ∃ z, (∀ i, z i ∈ A i) ∧ mk K U κ z = ξ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨z, m, e⟩ ⟨w, n, f⟩ => ⟨z + w, fun i => add_mem (m i) (n i), by simp [e, f]⟩
  smul_mem' := by
    rintro c _ ⟨z, m, rfl⟩
    obtain ⟨a, e⟩ := UltraPower.mk_surjective U c.unop
    exact ⟨_, fun i => (A i).smul_mem (op (a i)) (m i), (op_smul a z).symm.trans (by simp [e])⟩

end Ambient

end Grand.Variety
