import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Filter Metric Set Topology States
open scoped Pointwise

variable {E I J A : Type*} [NormedAddCommGroup E] {r : ℝ} {B : Set E} {a : I → E} {b : J → E}

structure IsTiling (r : ℝ) (B : Set E) (a : I → E) : Prop where
  pos : 0 < r
  mem_iff : ∀ x, x ∈ B ↔ ∃ i, ‖x - a i‖ ≤ r
  eq_of_le : ∀ i j, ‖a i - a j‖ ≤ r → i = j

theorem norm_sub_le_of_both [IsUltrametricDist E] {x y z : E} (hy : ‖x - y‖ ≤ r)
    (hz : ‖x - z‖ ≤ r) : ‖y - z‖ ≤ r := by
  rw [← sub_add_sub_cancel y x z]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_sub_rev]) hz)

namespace IsTiling

theorem mem (h : IsTiling r B a) (i : I) : a i ∈ B := (h.mem_iff _).2 ⟨i, by simp [h.pos.le]⟩

theorem vadd (h : IsTiling r B a) (y : E) : IsTiling r (y +ᵥ B) fun i => y + a i where
  pos := h.pos
  mem_iff x := by simp [mem_vadd_set_iff_neg_vadd_mem, h.mem_iff, neg_add_eq_sub, sub_sub]
  eq_of_le i j := by simpa using h.eq_of_le i j

theorem map {R : ℝ} (h : IsTiling r (closedBall 0 R) a) (f : E →+ E) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (hs : Function.Surjective f) : IsTiling r (closedBall 0 R) fun i => f (a i) where
  pos := h.pos
  mem_iff := hs.forall.2 fun x => by
    simpa only [mem_closedBall_zero_iff, ← map_sub, hf] using h.mem_iff x
  eq_of_le i j := by simpa only [← map_sub, hf] using h.eq_of_le i j

theorem pi {ι : Type*} [Fintype ι] {B : ι → Set E} {a : ι → I → E} (hr : 0 < r)
    (h : ∀ i, IsTiling r (B i) (a i)) : IsTiling r (univ.pi B) fun (k : ι → I) i => a i (k i) where
  pos := hr
  mem_iff x := by simp [pi_norm_le_iff_of_nonneg hr.le, (h _).mem_iff, Classical.skolem]
  eq_of_le k l hkl := funext fun i => (h i).eq_of_le _ _ ((pi_norm_le_iff_of_nonneg hr.le).1 hkl i)

theorem subtype (h : IsTiling r B a) {P : E → Prop} (hP : ∀ x y, ‖x - y‖ ≤ r → P x → P y) :
    IsTiling r {x | x ∈ B ∧ P x} fun i : {i // P (a i)} => a i where
  pos := h.pos
  mem_iff x := ⟨fun ⟨hx, hp⟩ => let ⟨i, hi⟩ := (h.mem_iff x).1 hx; ⟨⟨i, hP _ _ hi hp⟩, hi⟩,
    fun ⟨i, hi⟩ => ⟨(h.mem_iff x).2 ⟨i, hi⟩, hP _ _ (by rwa [norm_sub_rev]) i.2⟩⟩
  eq_of_le i j hij := Subtype.ext (h.eq_of_le _ _ hij)

variable [IsUltrametricDist E] [Fintype I] [Fintype J]

theorem sum_ite [AddCommMonoid A] (h : IsTiling r B a) {F : E → A}
    (hF : ∀ x y, ‖x - y‖ ≤ r → F x = F y) (x : E) :
    ∑ i, (if ‖x - a i‖ ≤ r then F (a i) else 0) = B.indicator F x := by
  by_cases hx : x ∈ B
  · obtain ⟨i, hi⟩ := (h.mem_iff x).1 hx
    rw [Fintype.sum_eq_single i fun j hj => ite_eq_right fun hx =>
      hj (h.eq_of_le _ _ (norm_sub_le_of_both hx hi)), ite_eq_left hi, indicator_of_mem hx, hF _ _ hi]
  · rw [indicator_of_notMem hx]
    exact Fintype.sum_eq_zero _ fun i => ite_eq_right fun hi => hx ((h.mem_iff x).2 ⟨i, hi⟩)

theorem sum_eq [AddCommMonoid A] (ha : IsTiling r B a) (hb : IsTiling r B b) {F : E → A}
    (hF : ∀ x y, ‖x - y‖ ≤ r → F x = F y) : ∑ i, F (a i) = ∑ j, F (b j) := by
  calc _ = ∑ i, ∑ j, if ‖a i - b j‖ ≤ r then F (b j) else 0 := by simp [hb.sum_ite hF, ha.mem]
    _ = ∑ j, ∑ i, if ‖b j - a i‖ ≤ r then F (a i) else 0 :=
      Finset.sum_comm.trans <| Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i =>
        ite_congr (by rw [norm_sub_rev]) (hF _ _) fun _ => rfl
    _ = _ := by simp [ha.sum_ite hF, hb.mem]

theorem mass_eq [ProperSpace E] [AddCommGroup A] (h : IsTiling r B a) {μ : Set E → A}
    (hμ : IsAdditive μ) : μ B = ∑ i, μ (closedBall (a i) r) := by
  classical
  rw [show B = ⋃ i ∈ Finset.univ, closedBall (a i) r by ext; simp [h.mem_iff, dist_eq_norm]]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using hμ ∅ ∅ ⟨isCompact_empty, isOpen_empty⟩ ⟨isCompact_empty, isOpen_empty⟩
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← ih]
    exact hμ _ _ (isCompactOpen_closedBall _ h.pos)
      ⟨s.isCompact_biUnion fun _ _ => isCompact_closedBall _ r,
        isOpen_biUnion fun _ _ => (isCompactOpen_closedBall _ h.pos).2⟩
      (disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 fun x hx hx' => hi <|
        h.eq_of_le j i (norm_sub_le_of_both (mem_closedBall_iff_norm.1 hx')
          (mem_closedBall_iff_norm.1 hx)) ▸ hj)

end IsTiling

theorem eventually_exists_isTiling [IsUltrametricDist E] (hB : IsCompactOpen B) :
    ∀ᶠ r in 𝓝[>] 0, ∃ s : Finset E, IsTiling r B ((↑) : s → E) := by
  classical
  filter_upwards [nhdsWithin_le_nhds hB.eventually_closedBall_subset, self_mem_nhdsWithin]
    with r hsub (hr : 0 < r)
  obtain ⟨s, ⟨hs, hcov⟩, hmin⟩ := exists_minimal_of_wellFoundedLT _
    (hB.1.elim_nhds_subcover (closedBall · r) fun x _ => closedBall_mem_nhds x hr)
  refine ⟨s, hr, fun x => ⟨fun hx => by simpa [dist_eq_norm] using hcov hx,
    fun ⟨i, hi⟩ => hsub i (hs i i.2) (mem_closedBall_iff_norm.2 hi)⟩, fun i j hij => ?_⟩
  by_contra hne
  refine s.notMem_erase i.1 (hmin ⟨fun x hx => hs x (s.erase_subset _ hx),
    hcov.trans (iUnion₂_subset fun x hx => ?_)⟩ (s.erase_subset i.1) i.2)
  obtain rfl | hxi := eq_or_ne x i
  · exact subset_iUnion₂_of_subset j.1 (by simpa using Ne.symm hne)
      (closedBall_subset_of_mem (mem_closedBall_iff_norm.2 hij) le_rfl)
  · exact subset_iUnion₂_of_subset x (by simp [hxi, hx]) subset_rfl

theorem tendsto_norm_pow {K : Type*} [NormedField K] {δ : K} (h0 : δ ≠ 0) (h : ‖δ‖ < 1) :
    Tendsto (fun j : ℕ => ‖δ ^ j‖) atTop (𝓝[>] 0) := by
  simpa only [norm_pow] using tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (norm_pos_iff.2 h0) h

variable {p : ℕ} [Fact p.Prime] {d : Type*} {c : ℚ_[p]}

abbrev modulus (c : ℚ_[p]) : ℕ := p ^ c.valuation.toNat

theorem modulus_pos (c : ℚ_[p]) : 0 < modulus c := NeZero.pos _

theorem norm_eq_inv_modulus (h0 : c ≠ 0) (h : ‖c‖ ≤ 1) : ‖c‖ = (modulus c : ℝ)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation h0, Nat.cast_pow, ← zpow_natCast,
    Int.toNat_of_nonneg ((Padic.norm_le_one_iff_val_nonneg c).1 h), zpow_neg]

theorem norm_modulus (h0 : c ≠ 0) (h : ‖c‖ ≤ 1) : ‖(modulus c : ℚ_[p])‖ = ‖c‖ := by
  rw [norm_eq_inv_modulus h0 h, Nat.cast_pow, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]

def digits (c : ℚ_[p]) (a : d → Fin (modulus c)) : d → ℚ_[p] := fun i => (a i : ℕ)

theorem isTiling_natCast (h0 : c ≠ 0) (h : ‖c‖ ≤ 1) :
    IsTiling ‖c‖ (closedBall 0 1) fun a : Fin (modulus c) => ((a : ℕ) : ℚ_[p]) := by
  have e : ‖c‖ = (p : ℝ) ^ (-(c.valuation.toNat : ℤ)) := by
    rw [norm_eq_inv_modulus h0 h, zpow_neg, zpow_natCast, Nat.cast_pow]
  refine ⟨norm_pos_iff.2 h0, fun x => ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩, fun a b hab => ?_⟩
  · let z : ℤ_[p] := ⟨x, mem_closedBall_zero_iff.1 hx⟩
    exact ⟨⟨_, z.appr_lt _⟩, e ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (z.appr_spec _)⟩
  · exact closedBall_subset_of_mem
      (mem_closedBall_zero_iff.2 (IsUltrametricDist.norm_natCast_le_one _ _)) h
      (mem_closedBall_iff_norm.2 ha)
  · have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((a : ℕ) - (b : ℕ)) c.valuation.toNat).1
      (by rw [← e]; simpa using hab)
    exact Fin.ext ((Nat.modEq_iff_dvd.2 (by simpa using this)).eq_of_lt_of_lt b.2 a.2).symm

theorem isTiling_digits [Fintype d] (h0 : c ≠ 0) (h : ‖c‖ ≤ 1) :
    IsTiling ‖c‖ (closedBall 0 1) (digits (d := d) c) := by
  rw [closedBall_pi _ zero_le_one]
  exact .pi (norm_pos_iff.2 h0) fun _ => isTiling_natCast h0 h

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
