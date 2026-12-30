import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.CommutingPrimitives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.IndependentBrackets

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type} {wt : Y → ℕ} {K : ℕ → Subgroup G} {ld : ℕ → G → T l Y}

theorem exists_leadingForm_eq_bracket_iterate (hL : Lead l wt K ld) {H : Subgroup G} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {g h : G} (hg : g ∈ H) (hgm : g ∈ K m) (hh : h ∈ H) (hhn : h ∈ K n) (i : ℕ) :
    ∃ c ∈ H, c ∈ K (m * i + n) ∧ ld (m * i + n) c = (br (ld m g))^[i] (ld n h) := by
  induction i with
  | zero => exact ⟨h, hh, by simpa using hhn, by simp⟩
  | succ i ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    have h4 := hL.comm m (m * i + n) hm (by omega) g hgm c h2
    have e : m * (i + 1) + n = m + (m * i + n) := by ring
    rw [e, Function.iterate_succ_apply', ← h3]
    exact ⟨_, H.mul_mem (H.mul_mem (H.mul_mem hg h1) (H.inv_mem hg)) (H.inv_mem h1), h4.1, h4.2⟩

theorem exists_linearIndependent_leadingForms (hw : ∀ y : Y, 1 ≤ wt y) (hL : Lead l wt K ld) {H : Subgroup G} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {g h : G} (hg : g ∈ H) (hgm : g ∈ K m) (hh : h ∈ H) (hhn : h ∈ K n)
    (hne : ld m g * ld n h ≠ ld n h * ld m g) (R : ℕ) :
    ∃ (d : ℕ) (f : Fin R → G), 1 ≤ d ∧ (∀ i : Fin R, f i ∈ H ∧ f i ∈ K d) ∧
      LinearIndependent (ZMod l) fun i : Fin R => ld d (f i) := by
  have hf : IsFreePair l (ld m g) (ld n h) := by
    rcases homogeneousPairFreeOrPowers_holds l Y wt hw m n _ _ hm hn (hL.hom m hm g hgm) (hL.hom n hn h hhn)
      (fun h0 => hne (by simp [h0])) (fun h0 => hne (by simp [h0])) with
      hf | ⟨k, p, q, z, α, β, _, _, _, _, h1, h2⟩
    · exact hf
    · refine absurd ?_ hne
      rw [h1, h2, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add, mul_comm α,
        add_comm p]
  have hc : ∀ i : Fin R, ∃ c : G, (c ∈ H ∧ c ∈ K (m * (2 * R) + 2 * n)) ∧
      ld (m * (2 * R) + 2 * n) c = br ((br (ld m g))^[(i : ℕ)] (ld n h))
        ((br (ld m g))^[2 * R - (i : ℕ)] (ld n h)) := by
    intro i
    obtain ⟨a, a1, a2, a3⟩ := exists_leadingForm_eq_bracket_iterate hL hm hn hg hgm hh hhn (i : ℕ)
    obtain ⟨b, b1, b2, b3⟩ := exists_leadingForm_eq_bracket_iterate hL hm hn hg hgm hh hhn (2 * R - (i : ℕ))
    have h4 := hL.comm _ _ (by omega) (by omega) a a2 b b2
    have e : m * (2 * R) + 2 * n = (m * (i : ℕ) + n) + (m * (2 * R - (i : ℕ)) + n) := by
      have : 2 * R = (i : ℕ) + (2 * R - (i : ℕ)) := by have := i.2; omega
      conv_lhs => rw [this]
      ring
    rw [e, ← a3, ← b3]
    exact ⟨_, ⟨H.mul_mem (H.mul_mem (H.mul_mem a1 b1) (H.inv_mem a1)) (H.inv_mem b1), h4.1⟩, h4.2⟩
  choose f h1 h2 using hc
  refine ⟨m * (2 * R) + 2 * n, f, by omega, h1, ?_⟩
  simp only [h2]
  exact independentBracketsOneBidegree_holds l _ _ _ hf R

theorem leadingFiltration_add_le (hL : Lead l wt K ld) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : K (m + k) ≤ K m := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (hL.anti (m + k) (by omega)).trans ih

theorem leadingForm_pow_eq_nsmul (hL : Lead l wt K ld) {m : ℕ} (hm : 1 ≤ m) {g : G} (hg : g ∈ K m) (j : ℕ) :
    ld m (g ^ j) = j • ld m g := by
  induction j with
  | zero =>
    have := hL.add m hm 1 (K m).one_mem 1 (K m).one_mem
    rw [mul_one] at this
    simpa using this
  | succ j ih => rw [pow_succ, hL.add m hm _ ((K m).pow_mem hg j) g hg, ih, succ_nsmul]

theorem leadingForm_pow_prime_pow (hL : Lead l wt K ld) {m : ℕ} (hm : 1 ≤ m) {g : G} (hg : g ∈ K m) (c : ℕ) :
    g ^ l ^ c ∈ K (m * l ^ c) ∧ ld (m * l ^ c) (g ^ l ^ c) = ld m g ^ l ^ c := by
  induction c with
  | zero => simpa using hg
  | succ c ih =>
    have hl : l.Prime := Fact.out
    have := hL.pow (m * l ^ c) (Nat.mul_pos hm (pow_pos hl.pos c)) _ ih.1
    rw [pow_succ, ← mul_assoc, pow_mul, pow_mul, ← ih.2]
    exact this

theorem exists_pow_inv_mul_mem_of_leadingForms_commute (hw : ∀ y : Y, 1 ≤ wt y) (hL : Lead l wt K ld) {H : Subgroup G} {m : ℕ}
    (hm : 1 ≤ m) (hH : H ≤ K m) {h : G} (hh : h ∈ H) (h0 : ld m h ≠ 0)
    (hc : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ H, g ∈ K n → ld m h * ld n g = ld n g * ld m h)
    {x : G} (hx : x ∈ H) (n : ℕ) : ∃ j : ℕ, (h ^ j)⁻¹ * x ∈ K (m + n) := by
  induction n with
  | zero => exact ⟨0, by simpa using hH hx⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    have hn : 1 ≤ m + n := by omega
    have hx' : (h ^ j)⁻¹ * x ∈ H := H.mul_mem (H.inv_mem (H.pow_mem hh j)) hx
    by_cases hz : ld (m + n) ((h ^ j)⁻¹ * x) = 0
    · exact ⟨j, (hL.ker _ hn _ hj).mp hz⟩
    obtain ⟨c, β, e1, e2⟩ := commutingPrimitiveHomogeneous_holds l Y wt hw m (m + n) _ _ hm (by omega)
      (hL.hom m hm h (hH hh)) (hL.hom _ hn _ hj) h0 hz (hL.prim m hm h (hH hh))
      (hL.prim _ hn _ hj) (hc _ hn _ hx' hj)
    obtain ⟨p1, p2⟩ := leadingForm_pow_prime_pow hL hm (hH hh) c
    rw [← e1] at p1 p2
    have q1 := (K (m + n)).pow_mem p1 β.val
    have q2 := (K (m + n)).mul_mem ((K (m + n)).inv_mem q1) hj
    have q3 := hL.add _ hn _ q1 _ q2
    rw [mul_inv_cancel_left, leadingForm_pow_eq_nsmul hL hn p1, p2, e2, ← Nat.cast_smul_eq_nsmul (ZMod l),
      ZMod.natCast_zmod_val] at q3
    have q4 := (hL.ker _ hn _ q2).mp (left_eq_add.mp q3)
    refine ⟨j + l ^ c * β.val, ?_⟩
    rw [pow_add, pow_mul, mul_inv_rev, mul_assoc]
    exact q4

end

theorem nonProcyclicManyLeadingForms_holds (l : ℕ) [Fact l.Prime] : NonProcyclicManyLeadingForms l := by
  intro G _ _ _ _ _ Y wt K ld hW hL H hcl hD hP R
  by_cases hc : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ g ∈ H, g ∈ K m → ∀ h ∈ H, h ∈ K n →
      ld m g * ld n h = ld n h * ld m g
  swap
  · push Not at hc
    obtain ⟨m, n, hm, hn, g, hg, hgm, h, hh, hhn, hne⟩ := hc
    exact exists_linearIndependent_leadingForms hW.1 hL hm hn hg hgm hh hhn hne R
  exfalso
  apply hP
  by_cases hall : ∀ n : ℕ, H ≤ K (n + 1)
  · refine ⟨1, le_antisymm (fun x hx => ?_) ?_⟩
    · have : x = 1 := hL.sep x fun n hn => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact hall k hx
      rw [this]; exact Subgroup.one_mem _
    · exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem H.one_mem) hcl
  obtain ⟨m, hm, hH, hnot⟩ : ∃ m : ℕ, 1 ≤ m ∧ H ≤ K m ∧ ¬ H ≤ K (m + 1) := by
    by_contra hn
    refine hall fun n => ?_
    induction n with
    | zero => rw [zero_add, hL.one]; exact hD
    | succ n ih => exact by_contra fun h => hn ⟨n + 1, by omega, ih, h⟩
  obtain ⟨h, hh, hh'⟩ := SetLike.not_le_iff_exists.mp hnot
  have h0 : ld m h ≠ 0 := fun h0 => hh' ((hL.ker m hm h (hH hh)).mp h0)
  refine ⟨h, le_antisymm (fun x hx => ?_)
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem hh) hcl)⟩
  have hcls : ∀ n : ℕ, IsClosed (((Subgroup.zpowers h).topologicalClosure : Set G) ∩
      (fun y : G => y⁻¹ * x) ⁻¹' (K (m + n) : Set G)) := fun n =>
    (Subgroup.isClosed_topologicalClosure _).inter
      ((hL.closed _ (by omega)).preimage (by fun_prop))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => ((Subgroup.zpowers h).topologicalClosure : Set G) ∩
      (fun y : G => y⁻¹ * x) ⁻¹' (K (m + n) : Set G))
    (fun n y hy => ⟨hy.1, hL.anti (m + n) (by omega) hy.2⟩)
    (fun n => by
      obtain ⟨j, hj⟩ := exists_pow_inv_mul_mem_of_leadingForms_commute hW.1 hL hm hH hh h0
        (fun n hn g hg hgn => hc m n hm hn h hh (hH hh) g hg hgn) hx n
      exact ⟨h ^ j, Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers h j), hj⟩)
    (hcls 0).isCompact hcls
  rw [Set.mem_iInter] at hy
  have h1 : y⁻¹ * x = 1 := hL.sep _ fun n hn => by
    refine leadingFiltration_add_le hL hn m ?_
    rw [add_comm]
    exact (hy n).2
  rw [← inv_mul_eq_one.mp h1]
  exact (hy 0).1

end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
