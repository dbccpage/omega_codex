import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.Bern
open ArtinSoluble ArtinSoluble.L Filter Topology
variable {p N q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {k : GL (Fin N) K} {ϖ : Kˣ}
  {x y : Matrix (Fin N) (Fin N) K} {r c d : ℝ}

scoped instance ultra : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]

def HasValuationPattern (ϖ : Kˣ) (β : Fin N → Fin N → ℤ) (g : GL (Fin N) K) : Prop := ‖(g.det : K)‖ = 1 ∧ ∀ i j, ‖g i j‖ ≤ ‖(ϖ : K)‖ ^ β i j

def lo (i j : Fin N) : ℤ := if j.1 < i.1 then 1 else 0

def HasGradedEntryBound (r c : ℝ) (x : Matrix (Fin N) (Fin N) K) : Prop := ∀ i j, ‖x i j‖ ≤ c * r ^ ((i.1 : ℤ) - j.1)

theorem HasGradedEntryBound.mul (a : HasGradedEntryBound r c x) (b : HasGradedEntryBound r d y) (hr : 0 < r) : HasGradedEntryBound r (c * d) (x * y) := fun i j => by
  have this (l) : ‖x i l * y l j‖ ≤ c * d * r ^ ((i.1 : ℤ) - j.1) :=
    (norm_mul_le_of_le (a i l) (b l j)).trans_eq (by rw [mul_mul_mul_comm, ← zpow_add₀ hr.ne', sub_add_sub_cancel])
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (this i)) fun l _ => this l

variable (h : IsUnif ϖ q)
include h

theorem lt_one : ‖(ϖ : K)‖ < 1 := (h.lt _).2 le_rfl

theorem mem_iwahori_iff_hasValuationPattern : k ∈ iwahoriSubgroup₈ K N ↔ HasValuationPattern ϖ lo k := by
  have this (i j) : ‖k i j‖ ≤ ‖(ϖ : K)‖ ^ lo i j ↔ ‖k i j‖ ≤ 1 ∧ (j < i → ‖k i j‖ < 1) := by
    unfold lo; split_ifs with l
    · rw [zpow_one, ← h.lt]; exact ⟨fun a => ⟨a.le, fun _ => a⟩, fun a => a.2 l⟩
    · rw [zpow_zero]; exact (and_iff_left fun a => (l a).elim).symm
  simp only [mem_iwahori_iff₆, HasValuationPattern, this, forall_and]
  exact ⟨fun a => ⟨a.1.2, a.1.1, a.2⟩, fun a => ⟨⟨a.2.1, a.1⟩, a.2.2⟩⟩

theorem exists_of_le (hk : k ∈ iwahoriSubgroup₈ K N) (le : ∀ i j, ‖x i j‖ ≤ ‖k i j‖) (dg : ∀ i, ‖x i i‖ = 1) : ∃ b ∈ iwahoriSubgroup₈ K N, b.1 = x := by
  have int (i j) := (le i j).trans ((mem_iwahori_iff₆.1 hk).1.1 i j)
  have low (i j l) := (le i j).trans_lt ((mem_iwahori_iff₆.1 hk).2 i j l)
  have D : ‖x.det‖ = 1 := by
    have a : ‖Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) • ∏ i, x ((1 : Equiv.Perm (Fin N)) i) i‖ = 1 := by
      rw [norm_units_zsmul, norm_prod]; exact Finset.prod_eq_one fun i _ => dg i
    have b : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), Equiv.Perm.sign σ • ∏ i, x (σ i) i‖ < 1 := by
      refine (h.lt _).2 (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ hσ => ?_)
      obtain ⟨i, hi⟩ : ∃ i, i < σ i := by
        by_contra! n
        exact Finset.ne_of_mem_erase hσ (Equiv.ext fun i => Fin.ext
          ((Finset.sum_eq_sum_iff_of_le fun i _ => Fin.le_def.1 (n i)).1 (Equiv.sum_comp σ Fin.val) i (Finset.mem_univ _)))
      rw [norm_units_zsmul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => int _ _)).trans ((h.lt _).1 (low _ _ hi))
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (a.trans_ne b.ne'), a, max_eq_left b.le]
  exact ⟨.mkOfDetNeZero x (norm_ne_zero_iff.1 (D.trans_ne one_ne_zero)), mem_iwahori_iff₆.2 ⟨⟨int, D⟩, low⟩, rfl⟩

theorem factor {B C : Subgroup (GL (Fin N) K)} {β γ} (hB : ∀ g, HasValuationPattern ϖ β g → g ∈ B) (hC : ∀ g, HasValuationPattern ϖ γ g → g ∈ C)
    (dB : ∀ i, β i i = lo i i) (dC : ∀ i, γ i i = lo i i) (H : ∀ i j, β i j = lo i j ∨ γ i j = lo i j) (hk : k ∈ iwahoriSubgroup₈ K N) :
    ∃ c ∈ iwahoriSubgroup₈ K N, c ∈ C ∧ k * c⁻¹ ∈ B := by
  have pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ (N + 1) = ‖(ϖ : K)‖ :=
    ⟨_, Real.rpow_pos_of_pos pos _, Real.rpow_lt_one pos.le (lt_one h) (by positivity), Real.rpow_inv_natCast_pow pos.le N.succ_ne_zero⟩
  have off {k} (hk : k ∈ iwahoriSubgroup₈ K N) {i j} (n : i ≠ j) : ‖k i j‖ ≤ r * r ^ ((i.1 : ℤ) - j.1) := by
    refine (((mem_iwahori_iff_hasValuationPattern h).1 hk).2 i j).trans ?_
    rw [← hr, ← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ r0.ne']
    exact zpow_le_zpow_right_of_le_one₀ r0 r1.le (by unfold lo; split_ifs <;> omega)
  have sm {k} (hk : k ∈ iwahoriSubgroup₈ K N) : HasGradedEntryBound r 1 k.1 := fun i j => by
    by_cases n : i = j
    · rw [n, norm_diag hk]; simp
    · exact (off hk n).trans (by gcongr)
  have step {k e} (hk : k ∈ iwahoriSubgroup₈ K N) (s : HasGradedEntryBound r e (k.1 - 1)) : ∃ b ∈ iwahoriSubgroup₈ K N ⊓ B, ∃ c ∈ iwahoriSubgroup₈ K N ⊓ C, HasGradedEntryBound r (e * r) ((b⁻¹ * k * c⁻¹).1 - 1) := by
    have one (i j) : ‖(1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ ‖k i j‖ := by
      by_cases n : i = j
      · rw [n, norm_diag hk]; simp
      · simp [n]
    have mask (P : Fin N → Fin N → Prop) [DecidableRel P] (β : Fin N → Fin N → ℤ) (hP : ∀ i j, P i j ∨ i = j → β i j = lo i j) :
        ∃ b ∈ iwahoriSubgroup₈ K N, HasValuationPattern ϖ β b ∧ ∀ i j, b i j = if P i j then k i j else (1 : Matrix (Fin N) (Fin N) K) i j := by
      have le (i j) : ‖if P i j then k i j else (1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ ‖k i j‖ := by
        split_ifs; exacts [le_rfl, one i j]
      obtain ⟨b, hb, e⟩ := exists_of_le h hk le fun i => by split_ifs; exacts [norm_diag hk i, by simp]
      refine ⟨b, hb, ⟨((mem_iwahori_iff_hasValuationPattern h).1 hb).1, fun i j => ?_⟩, congrFun₂ e⟩
      rw [congrFun₂ e]
      by_cases n : P i j ∨ i = j
      · rw [hP i j n]; exact (le i j).trans (((mem_iwahori_iff_hasValuationPattern h).1 hk).2 i j)
      · rw [if_neg (not_or.1 n).1, Matrix.one_apply_ne (not_or.1 n).2, norm_zero]; positivity
    obtain ⟨b, b1, b2, b3⟩ := mask (fun i j => β i j = lo i j) β (by rintro i j (a | rfl); exacts [a, dB i])
    obtain ⟨c, c1, c2, c3⟩ := mask (fun i j => ¬β i j = lo i j) γ (by rintro i j (a | rfl); exacts [(H i j).resolve_left a, dC i])
    refine ⟨b, ⟨b1, hB b b2⟩, c, ⟨c1, hC c c2⟩, ?_⟩
    have sb : HasGradedEntryBound r e (b.1 - 1) := fun i j => le_trans (by simp only [Matrix.sub_apply, b3]; split_ifs <;> simp) (s i j)
    have sc : HasGradedEntryBound r r (1 - c.1) := fun i j => by
      simp only [Matrix.sub_apply, c3]; split_ifs with a
      · rw [sub_self, norm_zero]; positivity
      · have n : i ≠ j := by rintro rfl; exact a (dB i)
        rw [Matrix.one_apply_ne n, zero_sub, norm_neg]; exact off hk n
    have e1 : k.1 = b.1 + c.1 - 1 := Matrix.ext fun i j => by simp only [Matrix.sub_apply, Matrix.add_apply, b3, c3]; split_ifs <;> simp
    have e2 {R : Type} [Ring R] (b c : Rˣ) : b⁻¹.1 * (b.1 + c.1 - 1) * c⁻¹.1 - 1 = b⁻¹.1 * ((b.1 - 1) * (1 - c.1)) * c⁻¹.1 := by
      simp [mul_sub, sub_mul, mul_add, add_mul]; abel
    rw [Units.val_mul, Units.val_mul, e1, e2]
    simpa only [one_mul, mul_one] using ((sm (inv_mem b1)).mul (sb.mul sc r0) r0).mul (sm (inv_mem c1)) r0
  have iter (n : ℕ) : ∃ b ∈ iwahoriSubgroup₈ K N ⊓ B, ∃ c ∈ iwahoriSubgroup₈ K N ⊓ C, HasGradedEntryBound r (r ^ n) ((b⁻¹ * k * c⁻¹).1 - 1) := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, 1, one_mem _, fun i j => ?_⟩
      rw [inv_one, one_mul, mul_one, pow_zero, Matrix.sub_apply, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (sm hk i j) ((norm_neg _).trans_le (sm (one_mem _) i j)))
    | succ n ih =>
      obtain ⟨b, hb, c, hc, s⟩ := ih
      obtain ⟨b', hb', c', hc', s⟩ := step (mul_mem (mul_mem (inv_mem hb.1) hk) (inv_mem hc.1)) s
      exact ⟨_, mul_mem hb hb', _, mul_mem hc' hc, by simpa only [mul_inv_rev, mul_assoc, pow_succ] using s⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i j : Fin N, r ^ n * r ^ ((i.1 : ℤ) - j.1) ≤ ‖(ϖ : K)‖ ^ β i j :=
    (eventually_all.2 fun i => eventually_all.2 fun j => ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).mul_const _).eventually_le_const
      (by rw [zero_mul]; positivity)).exists
  obtain ⟨b, hb, c, hc, s⟩ := iter n
  refine ⟨c, hc.1, hc.2, (B.mul_mem_cancel_left (inv_mem hb.2)).1 ?_⟩
  rw [← mul_assoc]
  have m := (mem_iwahori_iff_hasValuationPattern h).1 (mul_mem (mul_mem (inv_mem hb.1) hk) (inv_mem hc.1))
  refine hB _ ⟨m.1, fun i j => ?_⟩
  by_cases e : i = j
  · rw [e, dB]; exact m.2 j j
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne e, sub_zero] using (s i j).trans (hn i j)

end ArtinAllFields.EF.An.Bern
