import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem s0_ind {k : Type} [Field k] [CharP k p] (s : k) (hs : ∀ b : k, b ^ p ≠ s) (b : Fin p → k) (h : ∑ i, s ^ i.1 * b i ^ p = 0) (j : Fin p) : b j = 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) s) hp.out.pos
  have hm : X ^ p - C s = minpoly k t := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out hs) (by simp [ht])
    (monic_X_pow_sub_C s hp.out.ne_zero)
  have hd : (minpoly k t).natDegree = p := by rw [← hm, natDegree_X_pow_sub_C]
  have hl := linearIndependent_pow (K := k) t
  rw [hd] at hl
  refine Fintype.linearIndependent_iff.1 hl b ?_ j
  apply pow_eq_zero_iff hp.out.ne_zero |>.1
  have := congrArg (algebraMap k (AlgebraicClosure k)) h
  rw [map_zero, map_sum] at this
  rw [sum_pow_char, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, ← ht]
  ring

theorem s0_span {k : Type} [Field k] [CharP k p] (s a : k) (hs : ∀ x : k, ∃ b : Fin p → k, x = ∑ i, s ^ i.1 * b i ^ p) (ha : ∀ b : k, b ^ p ≠ a) (x : k) :
    ∃ b : Fin p → k, x = ∑ i, a ^ i.1 * b i ^ p := by
  let K := (frobenius k p).fieldRange
  have h1 : Submodule.span K (Set.range fun i : Fin p => s ^ i.1) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨b, rfl⟩ := hs y
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨b i ^ p, b i, rfl⟩ : K) (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite K k := ⟨by rw [← h1]; exact Submodule.fg_span (Set.finite_range _)⟩
  have h2 : LinearIndependent K fun i : Fin p => a ^ i.1 := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    choose b hb using fun i => (c i).2
    have := s0_ind a ha b (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; exact congrArg (· * a ^ i.1) (hb i)) j
    apply Subtype.ext
    rw [← hb j, this]; simp
  have h3 := h2.span_eq_top_of_card_eq_finrank' (le_antisymm h2.fintype_card_le_finrank (finrank_le_of_span_eq_top h1))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (h3 ▸ Submodule.mem_top : x ∈ _)
  choose b hb using fun i => (c i).2
  refine ⟨b, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; exact (congrArg (· * a ^ i.1) (hb i)).symm

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv
theorem s0_sum {ι : Type} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) : v (∑ i ∈ s, f i) ≤ r :=
  Finset.sum_induction f (fun x => v x ≤ r) (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simpa using hr) h

theorem valuation_sum_lt {ι : Type} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, v (f i) < r) : v (∑ i ∈ s, f i) < r :=
  Finset.sum_induction f (fun x => v x < r) (fun a b ha hb => (hv a b).trans_lt (max_lt ha hb)) (by simpa using hr) h

theorem s0_sub (a b : F) : v (a - b) ≤ max (v a) (v b) := by
  simpa [sub_eq_add_neg] using hv a (-b)

theorem s0_add_pow (b c : F) {r : ℝ} (hb : v b ^ p ≤ r) (hc : v c ^ p ≤ r) : v ((b + c) ^ p - b ^ p - c ^ p) ≤ r * v (p : F) := by
  rw [add_pow_prime_eq' hp.out, add_assoc, add_sub_cancel_left, add_sub_cancel_left, map_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (s0_sum hv _ _ (le_trans (by positivity) hb) fun k hk => ?_) (v.nonneg _)
  have hk' := (Finset.mem_Ioo.1 hk).2
  have hm : max (v b) (v c) ^ p ≤ r := by
    rcases max_choice (v b) (v c) with h | h <;> rw [h] <;> assumption
  rw [map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ max (v b) (v c) ^ k * max (v b) (v c) ^ (p - k) * 1 := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one hv)
    _ ≤ r := by rwa [mul_one, ← pow_add, Nat.add_sub_cancel' hk'.le]

theorem s0_res (hp1 : v (p : F) < 1) (N : Subfield F) : ∃ (O : Subring F) (k : Type) (_ : Field k) (_ : CharP k p) (π : O →+* k),
    (∀ x, x ∈ O ↔ x ∈ N ∧ v x ≤ 1) ∧ Function.Surjective π ∧ ∀ x, π x = 0 ↔ v x < 1 := by
  let O : Subring F :=
    { carrier := {x | x ∈ N ∧ v x ≤ 1}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by rw [map_mul]; exact mul_le_one₀ ha.2 (v.nonneg _) hb.2⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, (hv _ _).trans (max_le ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, by simpa using ha.2⟩ }
  let m : Ideal O :=
    { carrier := {x | v x < 1}
      add_mem' := fun ha hb => (hv _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show v (c.1 * x.1) < 1
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2.2 (v.nonneg _) hx }
  have hm : m.IsMaximal := Ideal.isMaximal_iff.2 ⟨fun h : v (1 : F) < 1 => by simp at h, fun J x _ hx hJ => by
    have h1 : v x = 1 := le_antisymm x.2.2 (not_lt.1 hx)
    have h0 : x.1 ≠ 0 := fun h => by simp [h] at h1
    have := J.mul_mem_left ⟨x.1⁻¹, inv_mem x.2.1, by rw [map_inv₀, h1, inv_one]⟩ hJ
    convert this using 1
    exact Subtype.ext (inv_mul_cancel₀ h0).symm⟩
  letI := Ideal.Quotient.field m
  refine ⟨O, O ⧸ m, inferInstance, (CharP.charP_iff_prime_eq_zero hp.out).2 ?_, Ideal.Quotient.mk m, fun _ => Iff.rfl, Ideal.Quotient.mk_surjective, fun x => Ideal.Quotient.eq_zero_iff_mem⟩
  rw [← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem]
  show v ((p : O) : F) < 1
  simpa using hp1

theorem s0_one (hp1 : v (p : F) < 1) (N : Subfield F) {s : F} (hs : s ∈ N) (h1 : v s ≤ 1) (h2 : ∀ b ∈ N, 1 ≤ v (s - b ^ p)) (b : Fin p → F) (hb : ∀ i, b i ∈ N) (j : Fin p) :
    v (b j) ^ p ≤ v (∑ i, s ^ i.1 * b i ^ p) := by
  obtain ⟨O, k, _, _, π, hO, hπ, h0⟩ := s0_res hv hp1 N
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (b i)) ⟨j, Finset.mem_univ _⟩
  refine (pow_le_pow_left₀ (v.nonneg _) (hm j (Finset.mem_univ _)) p).trans ?_
  by_cases hb0 : b m = 0
  · rw [hb0, map_zero, zero_pow hp.out.ne_zero]; exact v.nonneg _
  have hpos := v.pos hb0
  let c : Fin p → O := fun i => ⟨b i / b m, (hO _).2 ⟨div_mem (hb _) (hb _), by rw [map_div₀, div_le_one hpos]; exact hm i (Finset.mem_univ _)⟩⟩
  let s' : O := ⟨s, (hO _).2 ⟨hs, h1⟩⟩
  by_contra hlt
  have := s0_ind (π s') (fun x hx => by
    obtain ⟨y, rfl⟩ := hπ x
    have := (h0 (s' - y ^ p)).1 (by rw [map_sub, map_pow, hx, sub_self])
    exact absurd (h2 y ((hO _).1 y.2).1) (not_le.2 this)) (fun i => π (c i)) (by
    simp only [← map_pow, ← map_mul, ← map_sum]
    rw [h0]
    have : ((∑ i, s' ^ i.1 * c i ^ p : O) : F) = (∑ i, s ^ i.1 * b i ^ p) / b m ^ p := by
      simp [s', c, Finset.sum_div, div_pow, mul_div_assoc]
    rw [this, map_div₀, map_pow, div_lt_one (by positivity)]
    exact not_le.1 hlt) m
  rw [h0] at this
  simp [c, div_self hb0] at this

theorem s0_chg (hp1 : v (p : F) < 1) (N : Subfield F) {s a : F} (hs : s ∈ N) (h1 : v s ≤ 1) (h2 : ∀ b ∈ N, 1 ≤ v (s - b ^ p))
    (ha : a ∈ N) (h3 : v a ≤ 1) (h4 : ∀ b ∈ N, 1 ≤ v (a - b ^ p)) (h : ∀ x ∈ N, v x ≤ 1 → ∃ b : Fin p → N, v (x - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1)
    (x : F) (hx : x ∈ N) (hx1 : v x ≤ 1) : ∃ b : Fin p → N, v (x - ∑ i, a ^ i.1 * (b i).1 ^ p) < 1 := by
  obtain ⟨O, k, _, _, π, hO, hπ, h0⟩ := s0_res hv hp1 N
  let s' : O := ⟨s, (hO _).2 ⟨hs, h1⟩⟩
  let a' : O := ⟨a, (hO _).2 ⟨ha, h3⟩⟩
  obtain ⟨b, hb⟩ := s0_span (p := p) (π s') (π a') (fun y => by
    obtain ⟨y, rfl⟩ := hπ y
    obtain ⟨b, hb⟩ := h y ((hO _).1 y.2).1 ((hO _).1 y.2).2
    have hb1 : ∀ j, v (b j) ≤ 1 := fun j => by
      refine (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s0_one hv hp1 N hs h1 h2 (fun i => (b i).1) (fun i => (b i).2) j).trans ?_)
      have := s0_sub hv y.1 (y.1 - ∑ i, s ^ i.1 * (b i).1 ^ p)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le ((hO _).1 y.2).2 hb.le)
    refine ⟨fun i => π ⟨b i, (hO _).2 ⟨(b i).2, hb1 i⟩⟩, ?_⟩
    rw [← sub_eq_zero]
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_sub]
    rw [h0]
    simpa [s'] using hb) (fun x hx => by
    obtain ⟨y, rfl⟩ := hπ x
    have := (h0 (a' - y ^ p)).1 (by rw [map_sub, map_pow, hx, sub_self])
    exact absurd (h4 y ((hO _).1 y.2).1) (not_le.2 this)) (π ⟨x, (hO _).2 ⟨hx, hx1⟩⟩)
  choose c hc using fun i => hπ (b i)
  refine ⟨fun i => ⟨c i, ((hO _).1 (c i).2).1⟩, ?_⟩
  rw [← sub_eq_zero] at hb
  simp only [← hc, ← map_pow, ← map_mul, ← map_sum, ← map_sub] at hb
  rw [h0] at hb
  simpa [a'] using hb
end ProPGrothendieck.CurveTowers.F
