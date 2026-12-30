import Gln.ArtinConjecture.GaloisFields.LocalFields.TeichmullerExpansion.Expansion
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.TeichmuellerExpansion
open DworkFamily.St (Ql)
open ArtinGaloisProofs.F8R_O

variable {B : Base} {R : Subring ℂ_[B.p]} {π : ℂ_[B.p]}

theorem stepP (h : Good R π) (hT : ∀ t, IsTeichmuellerElement B.p t → t ∈ R) (e : ℕ) {u : ℂ_[B.p]} (hu : u ∈ R)
    (he : π ^ e = B.p * u) {y : ℂ_[B.p]} (hy : y ∈ R) :
    ∃ c : ℕ → ℂ_[B.p], (∀ i, IsTeichmuellerElement B.p (c i)) ∧
      ∃ z ∈ R, y = ∑ i ∈ Finset.range e, c i * π ^ i + B.p * z := by
  obtain ⟨c, hc, z, hz, ey⟩ := exists_teichmuller_expansion_truncated h hT e hy
  exact ⟨c, hc, u * z, mul_mem hu hz, by rw [ey, he]; ring⟩

theorem expand (h : Good R π) (hT : ∀ t, IsTeichmuellerElement B.p t → t ∈ R) (e : ℕ) {u : ℂ_[B.p]} (hu : u ∈ R)
    (he : π ^ e = B.p * u) {x : ℂ_[B.p]} (hx : x ∈ R) :
    ∃ a : ℕ → ℂ_[B.p], (∀ i, a i ∈ ArtinSoluble.Z.WittSubring B.p) ∧ x = ∑ i ∈ Finset.range e, a i * π ^ i := by
  choose c hc z hz ez using fun y : R => stepP h hT e hu he y.2
  let f : R → R := fun y => ⟨z y, hz y⟩
  let sq : ℕ → R := fun k => f^[k] ⟨x, hx⟩
  have hsq : ∀ k, sq (k + 1) = f (sq k) := fun k => Function.iterate_succ_apply' f k _
  let A : ℕ → ℕ → ℂ_[B.p] := fun K i => ∑ k ∈ Finset.range K, (B.p : ℂ_[B.p]) ^ k * c (sq k) i
  have hx' : ∀ K, x = ∑ i ∈ Finset.range e, A K i * π ^ i + (B.p : ℂ_[B.p]) ^ K * sq K := by
    intro K
    induction K with
    | zero => simp [A, sq]
    | succ K ih =>
      refine ih.trans ?_
      have e1 := ez (sq K)
      rw [hsq K]
      conv_lhs => rw [e1]
      simp only [A, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, f]
      rw [mul_add, Finset.mul_sum]
      have : ∀ i ∈ Finset.range e, (B.p : ℂ_[B.p]) ^ K * (c (sq K) i * π ^ i) =
          (B.p : ℂ_[B.p]) ^ K * c (sq K) i * π ^ i := fun i _ => by ring
      rw [Finset.sum_congr rfl this]
      ring
  set r := ‖(B.p : ℂ_[B.p])‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := norm_prime_padicComplex_lt_one₅
  have hsum : ∀ i, Summable fun k => (B.p : ℂ_[B.p]) ^ k * c (sq k) i := fun i =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr1) fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg hr0 k) (twistedNorm_le (hc _ i))
  refine ⟨fun i => ∑' k, (B.p : ℂ_[B.p]) ^ k * c (sq k) i, fun i => ?_, ?_⟩
  · refine (Subring.isClosed_topologicalClosure _).mem_of_tendsto (hsum i).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun K => Subring.sum_mem _ fun k _ =>
        mul_mem (pow_mem (natCast_mem _ _) _) (teichmuller_mem_wittRing (hc _ i)))
  · have t1 : Tendsto (fun K => ∑ i ∈ Finset.range e, A K i * π ^ i) atTop
        (𝓝 (∑ i ∈ Finset.range e, (∑' k, (B.p : ℂ_[B.p]) ^ k * c (sq k) i) * π ^ i)) :=
      tendsto_finsetSum _ fun i _ => ((hsum i).hasSum.tendsto_sum_nat).mul_const _
    have t0 : Tendsto (fun K => (B.p : ℂ_[B.p]) ^ K * sq K) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg hr0 K) (h.le_one _ (sq K).2)
    have t2 : Tendsto (fun K => ∑ i ∈ Finset.range e, A K i * π ^ i) atTop (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).sub t0
      rw [sub_zero] at this
      refine this.congr fun K => ?_
      exact (eq_sub_of_add_eq (hx' K).symm).symm
    exact tendsto_nhds_unique t2 t1

end ArtinGaloisProofs.TeichmuellerExpansion
