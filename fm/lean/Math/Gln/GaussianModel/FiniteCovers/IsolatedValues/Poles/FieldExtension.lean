import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Defs
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace FiniteCoverTheory.Isolation
open Set Filter Module
variable {K : Type} [Field K] {k k' : Subfield K}

namespace Poles

theorem exists_folner (le : k ≤ k') (s : Finset k') : ∃ Φ Ψ : Submodule k K, (Φ : Set K) ⊆ k' ∧ (Ψ : Set K) ⊆ k' ∧ 0 < finrank k Φ ∧ FiniteDimensional k Ψ ∧
    finrank k Ψ ≤ 2 * finrank k Φ ∧ ∀ c ∈ s, ∀ x ∈ Φ, x * c ∈ Ψ := by
  classical
  let m (i : ℕ) (e : s → Fin (i + 1)) : K := ∏ c : s, (c.1 : K) ^ (e c : ℕ)
  let Φ (i : ℕ) := Submodule.span k (range (m i))
  have fin (i) : FiniteDimensional k (Φ i) := .span_of_finite k (finite_range _)
  have pos (i) : 0 < finrank k (Φ i) := finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, Submodule.subset_span ⟨0, by simp [m]⟩⟩, by simp⟩
  obtain ⟨i, h⟩ : ∃ i, finrank k (Φ (i + 1)) ≤ 2 * finrank k (Φ i) := by
    by_contra! h
    have a (i) : 2 ^ i ≤ finrank k (Φ i) := by
      induction i with
      | zero => exact pos 0
      | succ i ih => have := h i; omega
    obtain ⟨i, b⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt s.card one_lt_two).comp (tendsto_add_atTop_nat 1)).eventually_lt_const one_half_pos).exists
    have c : 2 ^ i ≤ (i + 1) ^ s.card := ((a i).trans (finrank_range_le_card (m i))).trans (by simp)
    rw [Function.comp_apply, div_lt_iff₀ (by positivity), pow_succ] at b
    rify at c; push_cast at b; linarith
  have sub (i) : (Φ i : Set K) ⊆ k' := fun x h => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨e, rfl⟩ := h; exact prod_mem (S := k') fun c _ => pow_mem c.1.2 _
    | zero => exact zero_mem k'
    | add _ _ _ _ a b => exact k'.add_mem a b
    | smul a _ _ b => exact k'.mul_mem (le a.2) b
  refine ⟨Φ i, Φ (i + 1), sub _, sub _, pos i, fin _, h, fun c mem x h => ?_⟩
  refine (Submodule.span_le (p := (Φ (i + 1)).comap (LinearMap.mulRight k (c : K)))).2 ?_ h
  rintro _ ⟨e, rfl⟩
  refine Submodule.subset_span ⟨fun d => ⟨e d + if d = ⟨c, mem⟩ then 1 else 0, by have := (e d).2; split <;> omega⟩, ?_⟩
  simp [m, pow_add, Finset.prod_mul_distrib, -mul_ite]

theorem exists_list (U : Submodule k' K) : ∃ b : Fin (finrank k' U) → K, (∀ i, b i ∈ U) ∧ LinearIndependent k' b ∧
    (FiniteDimensional k' U → ∃ c : Fin (finrank k' U) → K →ₗ[k'] k', ∀ x ∈ U, ∑ i, c i x • b i = x) := by
  by_cases h : FiniteDimensional k' U
  · let b := finBasis k' U
    choose c e using fun i => (b.coord i).exists_extend
    refine ⟨U.subtype ∘ b, fun i => (b i).2, b.linearIndependent.map' _ U.ker_subtype, fun _ => ⟨c, fun x m => ?_⟩⟩
    have e (i) : c i x = b.repr ⟨x, m⟩ i := congr($(e i) ⟨x, m⟩)
    simpa only [e, map_sum, map_smul] using! congrArg U.subtype (b.sum_repr ⟨x, m⟩)
  · rw [finrank_of_infinite_dimensional h]
    exact ⟨0, by simp, linearIndependent_empty_type, (h · |>.elim)⟩

variable (Φ : Submodule k K) (U : Submodule k' K)

def combine : (Fin (finrank k' U) → Φ) →ₗ[k] K := ∑ i, LinearMap.mulRight k ((exists_list U).choose i) ∘ₗ Φ.subtype ∘ₗ .proj i

theorem combine_apply (x) : combine Φ U x = ∑ i, x i * (exists_list U).choose i := by simp [combine]

def box : Submodule k K := (combine Φ U).range

variable {Φ U}

theorem box_subset (sub : (Φ : Set K) ⊆ k') : (box Φ U : Set K) ⊆ U := by
  rintro _ ⟨x, rfl⟩; rw [combine_apply]
  exact U.sum_mem fun i _ => U.smul_mem ⟨_, sub (x i).2⟩ ((exists_list _).choose_spec.1 i)

theorem dim_box [FiniteDimensional k Φ] {e e' : ℝ} (h : DimLE U e) (l : finrank k Φ ≤ e') : DimLE (box Φ U) (e * e') := by
  have : finrank k (box Φ U) ≤ finrank k' U * finrank k Φ := (LinearMap.finrank_range_le _).trans (by simp [finrank_pi_fintype])
  exact ⟨LinearMap.finiteDimensional_range _, le_trans (mod_cast this) (mul_le_mul h.2 l (by simp) (le_trans (by simp) h.2))⟩

theorem finrank_box [FiniteDimensional k Φ] (sub : (Φ : Set K) ⊆ k') : finrank k (box Φ U) = finrank k' U * finrank k Φ := by
  refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (by simp [finrank_pi_fintype])
  ext i
  rw [combine_apply] at e
  have := Fintype.linearIndependent_iff.1 (exists_list U).choose_spec.2.1 (fun i => ⟨x i, sub (x i).2⟩) e i
  exact congrArg k'.subtype this

theorem eventually_box (V U : Submodule k' K) [fin : FiniteDimensional k' U] (T : K →ₗ[k'] K) : ∀ᶠ s : Finset k' in atTop, ∀ Φ Ψ : Submodule k K,
    (Φ : Set K) ⊆ k' → (∀ c ∈ s, ∀ x ∈ Φ, x * c ∈ Ψ) → ∀ y ∈ box Φ V, T y ∈ U → T y ∈ box Ψ U := by
  obtain ⟨c, sum⟩ := (exists_list U).choose_spec.2.2 fin
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ({c i (T ((exists_list V).choose j))} : Finset k')]
  rintro s mem Φ Ψ sub mul _ ⟨x, rfl⟩ m
  refine ⟨fun i => ⟨c i (T (combine Φ V x)), ?_⟩, (combine_apply ..).trans (sum _ m)⟩
  have : combine Φ V x = ∑ j, (⟨x j, sub (x j).2⟩ : k') • (exists_list V).choose j := combine_apply ..
  simp only [this, map_sum, map_smul, AddSubmonoidClass.coe_finsetSum]
  exact sum_mem fun j _ => mul _ (Finset.singleton_subset_iff.1 (mem i j)) _ (x j).2

end Poles
open Poles

theorem Realisable.of_le [Algebra ℝ K] {C : ℕ} (h : Realisable k C) (le : k ≤ k') : Realisable k' (2 * C) := by
  intro V L R₀ R anti bot dim pos less
  choose Φ Ψ sub sub' dimΦ fin two mul using exists_folner le
  have finΦ (s) : FiniteDimensional k (Φ s) := Module.finite_of_finrank_pos (dimΦ s)
  let W (s j) : Submodule k K := box (Φ s) (V 0) ⊓ ⟨(V j).toAddSubmonoid, fun c _ m => (V j).smul_mem ⟨c, le c.2⟩ m⟩
  have rank (s) : finrank k (W s 0) = finrank k' (V 0) * finrank k (Φ s) := by
    rw [← finrank_box (sub s), show W s 0 = box (Φ s) (V 0) from inf_eq_left.2 (box_subset (sub s))]
  choose l r using fun s => h (W s) L (2 * R₀) (2 * R) (fun i j l _ m => ⟨m.1, anti l m.2⟩) (eq_bot_iff.2 fun _ m => bot.le m.2)
    (rank s ▸ Nat.mul_pos dim (dimΦ s)) (by omega) (by omega)
  have small (s) {U : Submodule k' K} {e : ℝ} (d : DimLE U (e * finrank k' (V 0))) : DimLE (box (Ψ s) U) (2 * e * finrank k (W s 0)) := by
    convert dim_box (Φ := Ψ s) d (e' := 2 * finrank k (Φ s)) (mod_cast two s) using 1
    rw [rank]; push_cast; ring
  let F (s) (w : Words k) : Words k' := ⟨w.read, w.n₀, w.n, w.t, fun U => {u ∈ w.kill (box (Ψ s) U) | FiniteDimensional k' U}⟩
  have ev {P : Words k' → Prop} : (∀ᶠ w in atTop.bind fun s => (l s).map (F s), P w) ↔ ∀ᶠ s in atTop, ∀ᶠ w in l s, P (F s w) := Iff.rfl
  refine ⟨atTop.bind fun s => (l s).map (F s), ⟨fun e => ?_⟩, ev.2 (.of_forall fun s => (r s).levels.mono fun w a => ?_),
    fun Q q => ev.2 (.of_forall fun s => (r s).long Q q), fun {j U g e δ} near lt => ev.2 ?_,
    fun d => ev.2 (.of_forall fun s => by simpa [F, d.1] using (r s).sweep (U := box (Ψ s) _) (by simpa using small s d)), fun {j U g} d only Q δ pos => ev.2 ?_⟩
  · obtain ⟨s, e⟩ := (ev.1 (eventually_false_iff_eq_bot.2 e)).exists
    exact (r s).neBot.ne (eventually_false_iff_eq_bot.1 e)
  · simpa only [F, Nat.cast_mul, mul_assoc, mul_left_comm] using a
  · obtain ⟨X, d, near⟩ := near
    by_cases fin : FiniteDimensional k' U
    swap
    · have : 0 ≤ e := nonneg_of_mul_nonneg_left (le_trans (by simp) d.2) (mod_cast dim)
      refine .of_forall fun s => ((r s).long 1 le_rfl).mono fun w a => ⟨⟨0, le_rfl, ?_, by simp [F, fin]⟩, by simp [F, fin, Real.exp_nonneg]⟩
      simpa using mul_nonneg (le_trans (by positivity) lt.le) a.1.pos.le
    obtain ⟨Y, c⟩ := U.exists_isCompl
    have := d.1
    let P := Y.projection U c.symm
    have d' : DimLE (X.map P) (e * finrank k' (V 0)) := ⟨inferInstance, le_trans (mod_cast X.finrank_map_le P) d.2⟩
    filter_upwards [eventually_box (k := k) (V 0) U (g • .id - P ∘ₗ (g • .id)), eventually_box (k := k) (V 0) (X.map P) (P ∘ₗ (g • .id))] with s a b
    suffices n : Nearly g (W s j) (box (Ψ s) U) (2 * e * finrank k (W s 0)) by simpa [F, fin] using (r s).silent n (by push_cast at lt; linarith)
    refine ⟨_, small s d', fun y m => Submodule.mem_sup.2 ⟨_, a _ _ (sub s) (mul s) y m.1 (Y.sub_projection_mem ..), _, b _ _ (sub s) (mul s) y m.1 ?_, by simp⟩⟩
    obtain ⟨u, mu, x, mx, e⟩ := Submodule.mem_sup.1 (near y m.2)
    exact ⟨x, mx, show _ = P (g • y) by rw [← e, map_add, (Y.projection_apply_eq_zero_iff _).2 mu, zero_add]⟩
  · refine .of_forall fun s => ?_
    simpa [F, d.1] using (r s).audible (j := j) (U := box (Ψ s) U) (by simpa using small s d) (fun y m u => ⟨m.1, only y m.2 (box_subset (sub' s) u)⟩) Q δ pos

end FiniteCoverTheory.Isolation
