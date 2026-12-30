import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.FiniteSubfields
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ResidueFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace ConstantSetSubfieldComparison

open FiniteConstantSubfield

variable (p : ℕ) [hp : Fact p.Prime] {K : Type} [Field K] [CharP (HE.Cl K) p]

theorem constantSet_sub_aux {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (n : ℕ) :
    ∃ t, 1 ≤ t ∧ x ∈ sub (C := HE.Cl K) p (n * t) := by
  obtain ⟨m, hm, hx⟩ := hx
  refine ⟨m, hm, ?_⟩
  rw [mem_sub, mul_comm]
  exact pow_mul_fix p hx n

theorem mem_kSet_of_mem_sub {x : HE.Cl K} {m : ℕ} (hm : 1 ≤ m) (hx : x ∈ sub (C := HE.Cl K) p m) :
    x ∈ HE.kSet (K := K) p :=
  ⟨m, hm, (mem_sub p).1 hx⟩

theorem adj_mono (n : ℕ) {t t' : ℕ} :
    IntermediateField.adjoin K ((sub (C := HE.Cl K) p (n * t) : Subfield (HE.Cl K)) : Set (HE.Cl K)) ≤
      IntermediateField.adjoin K ((sub (C := HE.Cl K) p (n * (t * t')) : Subfield (HE.Cl K)) : Set (HE.Cl K)) := by
  apply IntermediateField.adjoin.mono
  intro x hx
  have := sub_le (C := HE.Cl K) p (n := n * t) t'
  rw [← mul_assoc]
  exact this hx

theorem fin_stage (n : ℕ) {z : HE.Cl K} (hz : z ∈ ConstantFieldCompositum₂ p (K' := K)) :
    ∃ t, 1 ≤ t ∧ z ∈ IntermediateField.adjoin K
      ((sub (C := HE.Cl K) p (n * t) : Subfield (HE.Cl K)) : Set (HE.Cl K)) := by
  unfold ConstantFieldCompositum₂ at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, hxt⟩ := constantSet_sub_aux p hx n
    exact ⟨t, ht, IntermediateField.subset_adjoin _ _ hxt⟩
  | algebraMap x => exact ⟨1, le_rfl, IntermediateField.algebraMap_mem _ x⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨t, ht, hx⟩ := ihx
    obtain ⟨t', ht', hy⟩ := ihy
    refine ⟨t * t', Nat.one_le_iff_ne_zero.2 (by positivity), add_mem (adj_mono p n hx) ?_⟩
    rw [mul_comm t t']; exact adj_mono p n hy
  | inv x _ ihx =>
    obtain ⟨t, ht, hx⟩ := ihx
    exact ⟨t, ht, inv_mem hx⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨t, ht, hx⟩ := ihx
    obtain ⟨t', ht', hy⟩ := ihy
    refine ⟨t * t', Nat.one_le_iff_ne_zero.2 (by positivity), mul_mem (adj_mono p n hx) ?_⟩
    rw [mul_comm t t']; exact adj_mono p n hy

omit hp [CharP (HE.Cl K) p] in
theorem agree_adj (g g' : HE.GK K) (S : Set (HE.Cl K)) (h : ∀ c ∈ S, g c = g' c) {z : HE.Cl K}
    (hz : z ∈ IntermediateField.adjoin K S) : g z = g' z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | inv x _ ihx => simp [ihx]
  | mul x y _ _ ihx ihy => simp [ihx, ihy]

omit [CharP (HE.Cl K) p] in
theorem constantSet_map (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    g x ∈ HE.kSet (K := K) p := by
  obtain ⟨m, hm, hx⟩ := hx
  exact ⟨m, hm, by rw [← map_pow, hx]⟩

omit [CharP (HE.Cl K) p] in
theorem map_of_mem_constantFieldCompositum (g : HE.GK K) {z : HE.Cl K} (hz : z ∈ ConstantFieldCompositum₂ p (K' := K)) :
    g z ∈ ConstantFieldCompositum₂ p (K' := K) := by
  unfold ConstantFieldCompositum₂ at hz ⊢
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ (constantSet_map p g hx)
  | algebraMap x => simpa using IntermediateField.algebraMap_mem _ x
  | add x y _ _ ihx ihy => simpa using add_mem ihx ihy
  | inv x _ ihx => simpa using inv_mem ihx
  | mul x y _ _ ihx ihy => simpa using mul_mem ihx ihy

theorem frob_k (φ : HE.GK K) (s0 : ValuationSubring (HE.Cl K)) (n : ℕ) (hF : HE.Fr p φ s0 n)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : φ c = c ^ p ^ n := by
  obtain ⟨m, hm, hc⟩ := hc
  have h2 : 2 ≤ p ^ m := one_lt p m hm
  have hcs : c ∈ s0 := ChebotarevResidueCount.mem_of_pow s0 h2 hc
  have hlt := hF.2.2 c hcs
  by_contra hne
  have hd0 : φ c - c ^ p ^ n ≠ 0 := sub_ne_zero.2 hne
  have hd : (φ c - c ^ p ^ n) ^ p ^ m = φ c - c ^ p ^ n := by
    rw [sub_pow_char_pow, ← map_pow, hc, ← pow_mul, mul_comm, pow_mul, hc]
  have h1 : (φ c - c ^ p ^ n) ^ (p ^ m - 1) = 1 := by
    have e : (φ c - c ^ p ^ n) ^ (p ^ m - 1) * (φ c - c ^ p ^ n) = 1 * (φ c - c ^ p ^ n) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hd, one_mul]
    exact mul_right_cancel₀ hd0 e
  have h3 := congrArg s0.valuation h1
  rw [map_pow, map_one] at h3
  have h4 := pow_lt_one₀ zero_le hlt (show p ^ m - 1 ≠ 0 by omega)
  rw [h3] at h4
  exact lt_irrefl _ h4

omit hp [CharP (HE.Cl K) p] in
theorem constantSet_pow {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (a : ℕ) : c ^ a ∈ HE.kSet (K := K) p := by
  obtain ⟨m, hm, hc⟩ := hc
  exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hc]⟩

omit hp in
theorem pow_iter (φ : HE.GK K) (n : ℕ) (hφ : ∀ c ∈ HE.kSet (K := K) p, φ c = c ^ p ^ n)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (k : ℕ) : (φ ^ k) c = c ^ (p ^ n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, hφ _ (constantSet_pow p hc _), ← pow_mul, pow_succ]

omit hp [CharP (HE.Cl K) p] in
theorem stab_iter (φ : HE.GK K) (s0 : ValuationSubring (HE.Cl K)) (hst : ∀ a, φ a ∈ s0 ↔ a ∈ s0)
    (k : ℕ) (a : HE.Cl K) : (φ ^ k) a ∈ s0 ↔ a ∈ s0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, hst, ih]

theorem tl {n : ℕ} (hn : 1 ≤ n) (φ : HE.GK K) (hφ : ∀ c ∈ HE.kSet (K := K) p, φ c = c ^ p ^ n)
    (h : HE.GK K) (hfix : ∀ c ∈ sub (C := HE.Cl K) p n, h c = c) {z : HE.Cl K}
    (hz : z ∈ ConstantFieldCompositum₂ p (K' := K)) : ∃ k : ℕ, h z = (φ ^ k) z := by
  obtain ⟨t, ht, hz'⟩ := fin_stage p n hz
  obtain ⟨k, hk⟩ := gal p hn ht (h.toAlgHom.toRingHom) hfix
  refine ⟨k, agree_adj h (φ ^ k) _ (fun c hc => ?_) hz'⟩
  have e1 := hk c hc
  have hcK : c ∈ HE.kSet (K := K) p := mem_kSet_of_mem_sub p (m := n * t) (by nlinarith) hc
  rw [pow_iter p φ n hφ hcK k]
  exact e1

theorem kl {n : ℕ} (hn : 1 ≤ n) (φ : HE.GK K) (hφ : ∀ c ∈ HE.kSet (K := K) p, φ c = c ^ p ^ n)
    (s0 : ValuationSubring (HE.Cl K)) (hst : ∀ a, φ a ∈ s0 ↔ a ∈ s0) (g g' : HE.GK K)
    (hgg : ∀ c ∈ sub (C := HE.Cl K) p n, g c = g' c) :
    (HE.act g s0).comap (ConstantFieldCompositum₂ p (K' := K)).val.toRingHom =
      (HE.act g' s0).comap (ConstantFieldCompositum₂ p (K' := K)).val.toRingHom := by
  ext y
  change g.symm (y : HE.Cl K) ∈ s0 ↔ g'.symm (y : HE.Cl K) ∈ s0
  have hz : g'.symm (y : HE.Cl K) ∈ ConstantFieldCompositum₂ p (K' := K) := map_of_mem_constantFieldCompositum p g'.symm y.2
  have hfix : ∀ c ∈ sub (C := HE.Cl K) p n, (g.symm * g') c = c := by
    intro c hc
    rw [AlgEquiv.mul_apply, ← hgg c hc, AlgEquiv.symm_apply_apply]
  obtain ⟨k, hk⟩ := tl p hn φ hφ (g.symm * g') hfix hz
  rw [AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply] at hk
  rw [hk, stab_iter φ s0 hst]

end ConstantSetSubfieldComparison
end G
end PadicSections
