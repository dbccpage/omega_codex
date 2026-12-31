import Gln.ArtinConjecture.AllFields.IwahoriLevel.Membership
import Gln.ArtinConjecture.AllFields.IwahoriLevel.BruhatIwasawa
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriGroup₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedField F] {U : Subgroup Fˣ}
variable [LinearOrder ι] [IsUltrametricDist F]

theorem exists_lower_mul_unip' (hU : IsTame U) {g : GL ι F} (hg : g ∈ iwahoriSubgroupWithDiagonal ι U) :
    ∃ b ∈ iwahoriSubgroupWithDiagonal ι U, ∃ n ∈ unip ι F, (∀ i j, i < j → b.val i j = 0) ∧ g = b * n := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ k ∉ s, ∀ i ≤ k, ∀ j, i < j → g.val i j = 0 := ⟨.univ, by simp⟩
  induction s using Finset.induction_on_min generalizing g with
  | empty => exact ⟨g, hg, 1, (unipotentSubmonoid ι F).one_mem, fun i => hs i (by simp) i le_rfl, by simp⟩
  | insert a s ha ih =>
    have hn := norm_diag hU hg a
    have h0 : g.val a a ≠ 0 := fun e => by simp [e] at hn
    let r : ι → F := fun j => if a < j then g.val a j / g.val a a else 0
    have r0 : ∀ j, j < a → r j = 0 := fun j c => if_neg c.not_gt
    have r1 : rowOp a r ∈ iwahoriSubgroupWithDiagonal ι U := rowOp_mem (fun j => by
      simp only [r]; split_ifs <;> simp [hn, ((mem_iw' hU).1 hg).1.1 a j]) fun j c => by simp [r0 j c]
    obtain ⟨b, hb, n, hn, h1, h2⟩ := ih (mul_mem hg (inv_mem r1)) fun k hk i hi j hj => by
      rw [mul_rowOp_inv]
      rcases lt_trichotomy i a with c | rfl | c
      · have := hs i (by simpa using ⟨c.ne, fun h => (ha i h).not_gt c⟩) i le_rfl
        simp [this j hj, this a c]
      · simp [r, hj, hj.ne', h0]
      · have := hs k (by simp [hk, (c.trans_le hi).ne'])
        simp [r, this i hi j hj, this a (c.le.trans hi) j (c.trans hj)]
    exact ⟨b, hb, _, (unipotentSubmonoid ι F).mul_mem hn (rowOp_unip r0), h1, by rw [← mul_assoc, ← h2, inv_mul_cancel_right]⟩

theorem dominant (hU : IsTame U) {b : GL ι F} (hb : b ∈ iwahoriSubgroupWithDiagonal ι U ∨ b ∈ unip ι F) :
    (∀ i, ∃ u ∈ U, b.val i i = u) ∧ ∀ v w : Equiv.Perm ι, v ≠ w → ∏ i, ‖b.val (v i) (w i)‖ < 1 := by
  refine ⟨hb.elim (fun h => ((mem_iw' hU).1 h).2) fun h i => ⟨1, one_mem _, h.2 i⟩, fun v w c => ?_⟩
  have c : v * w⁻¹ ≠ 1 := mt mul_inv_eq_one.1 c
  rw [← norm_prod, Fintype.prod_equiv w _ (fun i => b.val ((v * w⁻¹) i) i) (by simp)]
  rcases hb with h | h
  · exact term_lt ((mem_iw' hU).1 h).1 c
  · obtain ⟨i, hi⟩ := exists_lt_perm c
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by exact h.1 _ _ hi)]; simp

theorem monomial_unique' (hU : IsTame U) {a b m m' : GL ι F} (ha : a ∈ iwahoriSubgroupWithDiagonal ι U) (hb : b ∈ iwahoriSubgroupWithDiagonal ι U ∨ b ∈ unip ι F)
    (hm : m ∈ monomials ι F) (hm' : m' ∈ monomials ι F) (h : a * m = m' * b) :
    ∃ t : ι → Fˣ, (∀ i, t i ∈ U) ∧ m' = m * diag t := by
  obtain ⟨t, w, rfl⟩ := hm
  obtain ⟨s, v, rfl⟩ := hm'
  obtain ⟨a1, a2⟩ := dominant hU (.inl ha)
  obtain ⟨b1, b2⟩ := dominant hU hb
  have e : ∀ i j, a.val (v i) (w j) * t (w j) = s (v i) * b.val i j := fun i j => by
    rw [← mul_mono_apply, h, mono_mul_apply]
  obtain rfl : v = w := by
    by_contra c
    have e1 : (∏ i, ‖a.val (v i) (w i)‖) * ∏ i, ‖(t i : F)‖ = ∏ i, ‖(s i : F)‖ := by
      rw [← Equiv.prod_comp w fun i => ‖(t i : F)‖, ← Equiv.prod_comp v fun i => ‖(s i : F)‖, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simpa [norm_eq_one_of_mem_tame hU (b1 i)] using congrArg norm (e i i)
    have e2 : ∏ i, ‖(t i : F)‖ = (∏ i, ‖(s i : F)‖) * ∏ i, ‖b.val (v⁻¹ i) (w⁻¹ i)‖ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simpa [norm_eq_one_of_mem_tame hU (a1 i)] using congrArg norm (e (v⁻¹ i) (w⁻¹ i))
    have p : ∀ t : ι → Fˣ, 0 < ∏ i, ‖(t i : F)‖ := fun t => Finset.prod_pos (by simp)
    nlinarith [a2 v w c, b2 v⁻¹ w⁻¹ (inv_injective.ne c), p s, p t]
  choose x hx ex using a1
  choose y hy ey using b1
  refine ⟨fun i => x (v i) / y i, fun i => div_mem (hx _) (hy _), ?_⟩
  ext i j
  obtain ⟨i, rfl⟩ := v.surjective i
  rw [mono_mul_apply, mono_apply, diag_val]
  by_cases c : i = j
  · subst c
    have := e i i
    rw [ex, ey] at this
    rw [if_pos rfl, Matrix.diagonal_apply_eq, Units.val_div_eq_div_val, ← mul_div_assoc, eq_div_iff (y i).ne_zero, ← this, mul_comm]
  · simp [c]

def proj (g : GL ι F) (i : ι) : Matrix ι ι F := g⁻¹.val * Matrix.diagonal (Pi.single i 1) * g.val

theorem proj_apply (g : GL ι F) (i k l : ι) : proj g i k l = g⁻¹.val k i * g.val i l := by
  rw [proj, Matrix.mul_apply]; simp only [Matrix.mul_diagonal]; simp [Pi.single_apply]

theorem proj_mul_self (g : GL ι F) (i : ι) : proj g i * proj g i = proj g i := by
  simp only [proj, mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  ext k; by_cases c : k = i <;> simp [c]

theorem conj_val (g : GL ι F) (i : ι) (u : Fˣ) : (g⁻¹ * diag (Pi.mulSingle i u) * g).val = 1 + ((u : F) - 1) • proj g i := by
  have : (diag (Pi.mulSingle i u)).val = 1 + ((u : F) - 1) • Matrix.diagonal (Pi.single i (1 : F)) := by
    rw [diag_val, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 1
    ext k; by_cases c : k = i <;> simp [c]
  rw [Units.val_mul, Units.val_mul, this, mul_add, add_mul, mul_one, g.inv_mul, Matrix.mul_smul, Matrix.smul_mul, proj]

theorem fixed_iff {G : Type} [Group G] {J : Subgroup G} (d g : G) : d • (g : G ⧸ J) = g ↔ g⁻¹ * d * g ∈ J := by
  rw [eq_comm, mul_assoc]; exact QuotientGroup.eq

section
variable {α : Type} [LinearOrder α] {f : ι → α} {g : GL ι F} {i : ι} {u : Fˣ}
theorem proj_mem (h1 : ‖(u : F) - 1‖ = 1) (h : (g⁻¹ * diag (Pi.mulSingle i u) * g).val ∈ order F f) : proj g i ∈ order F f := by
  have := smul_mem_order (sub_mem h (one_mem _)) (c := ((u : F) - 1)⁻¹) (by simp [h1])
  rwa [conj_val, add_sub_cancel_left, inv_smul_smul₀ fun e => by simp [e] at h1] at this

theorem conj_mem (h1 : ‖(u : F)‖ = 1) (h : proj g i ∈ order F f) : (g⁻¹ * diag (Pi.mulSingle i u) * g).val ∈ order F f := by
  rw [conj_val, sub_eq_add_neg]
  exact add_mem (one_mem _) (smul_mem_order h (add_le h1.le (by simp)))
end

theorem fixed_of_fixed' (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) {ζ u : Fˣ} (hu : u ∈ U)
    (h1 : ‖(ζ : F) - 1‖ = 1) {x : GL ι F ⧸ J} {i : ι} (h : diag (Pi.mulSingle i ζ) • x = x) :
    diag (Pi.mulSingle i u) • x = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [fixed_iff] at h ⊢
  rcases hJ with rfl | rfl
  · rw [mem_iw' hU] at h ⊢
    have hp := proj_mem h1 h.1
    refine ⟨conj_mem (hU.norm_eq u hu) hp, fun k => ?_⟩
    have n : ‖(u : F) - 1‖ ≤ 1 := by rw [sub_eq_add_neg]; exact add_le (hU.norm_eq u hu).le (by simp)
    rw [conj_val, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rcases (hp.1 k k).lt_or_eq with c | c
    · exact mem_tame_of_norm_sub_lt_one hU ⟨1, one_mem _, rfl⟩ (by simpa using mul_lt n c)
    · have := mul_diag_near hp hp k
      rw [proj_mul_self, norm_sub_rev, ← mul_sub_one, norm_mul, c, one_mul] at this
      exact mem_tame_of_norm_sub_lt_one hU ⟨u, hu, rfl⟩ (lt_of_eq_of_lt (congrArg norm (by ring)) (mul_lt n this))
  · rw [maxCompact_eq] at h
    refine mem_maxCompact_iff_det.2 ⟨(conj_mem (hU.norm_eq u hu) (proj_mem (f := fun _ => (0 : ℕ)) h1 h.1)).1, ?_⟩
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj', diag_val, Matrix.det_diagonal, ← Units.coe_prod,
      Fintype.prod_pi_mulSingle', hU.norm_eq u hu]

theorem mem_apartment' (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) {ζ : Fˣ}
    (h1 : ‖(ζ : F) - 1‖ = 1) {x : GL ι F ⧸ J} (h : ∀ i : ι, diag (Pi.mulSingle i ζ) • x = x) :
    ∃ m ∈ monomials ι F, x = (m : GL ι F ⧸ J) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, m, hm, b, hb, rfl⟩ := bruhat' (U := U) g
  have hb : b ∈ J := by rcases hJ with rfl | rfl; exacts [hb, iwahori_le_maxCompact_of_isTame hU hb]
  rw [QuotientGroup.mk_mul_of_mem _ hb] at h ⊢
  simp only [fixed_iff] at h
  refine ⟨m, hm, (QuotientGroup.eq.2 ?_).symm⟩
  obtain ⟨t, w, em⟩ := hm
  have e : ∀ (y : GL ι F) k l, (m⁻¹ * y).val k l = (t (w k) : F)⁻¹ * y.val (w k) l := fun y k l => by
    rw [eq_inv_mul_iff_mul_eq₀ (t _).ne_zero, ← mono_mul_apply, ← em, mul_inv_cancel_left]
  have n : ∀ k l, ‖(m⁻¹ * (a * m)).val k l‖ = ‖proj (a * m) (w k) k l‖ := fun k l => by
    rw [proj_apply, mul_inv_rev, e, e, norm_mul, norm_mul, norm_mul, norm_diag hU (inv_mem ha), mul_one]
  rcases hJ with rfl | rfl
  · have hp := fun i => proj_mem h1 ((mem_iw' hU).1 (h i)).1
    refine (mem_iw' hU).2 ⟨⟨fun k l => (n k l).trans_le ((hp _).1 k l), fun k l c => (n k l).trans_lt ((hp _).2 k l c)⟩, fun k => ?_⟩
    rw [e, em, mul_mono_apply, mul_comm, mul_inv_cancel_right₀ (t _).ne_zero]
    exact ((mem_iw' hU).1 ha).2 _
  · rw [maxCompact_eq] at h
    refine mem_maxCompact_iff_det.2 ⟨fun k l => (n k l).trans_le ((proj_mem (f := fun _ => (0 : ℕ)) h1 (h _).1).1 k l), ?_⟩
    rw [← mul_assoc, Units.val_mul, Units.val_mul, Matrix.det_units_conj']
    exact (mem_maxCompact_iff_det.1 (iwahori_le_maxCompact_of_isTame hU ha)).2

theorem exists_subgroup_iwahori_panel_of_covBy (hU : IsTame (units F)) {i j : ι} (h : i ⋖ j) : ∃ P : Subgroup (GL ι F), ∀ g, g ∈ P ↔ g ∈ iwahoriSubgroupWithDiagonal ι (units F) ∨
    ∃ a ∈ iwahoriSubgroupWithDiagonal ι (units F), ∃ b ∈ iwahoriSubgroupWithDiagonal ι (units F), g = a * perm (Equiv.swap i j) * b := by
  have hij := h.1
  obtain ⟨f, hf⟩ : ∃ f : ι → ι, ∀ k l, f l < f k ↔ l < k ∧ ¬ (k = j ∧ l = i) :=
    ⟨fun k => if k = j then i else k, fun k l => by have := @h.2 k; have := @h.2 l; grind⟩
  let P : Subgroup (GL ι F) := (order F f).toSubmonoid.units
  have o : ∀ g ∈ iwahoriSubgroupWithDiagonal ι (units F), g.val ∈ order F f := fun g hg =>
    have := ((mem_iw' hU).1 hg).1
    ⟨this.1, fun k l c => this.2 k l ((hf k l).1 c).1⟩
  have le : iwahoriSubgroupWithDiagonal ι (units F) ≤ P := fun g hg => ⟨o g hg, o _ (inv_mem hg)⟩
  set s : GL ι F := perm (Equiv.swap i j) with es
  have s1 : s⁻¹ = s := by rw [es, ← map_inv, Equiv.swap_inv]
  have s2 : s.val ∈ order F f := by
    refine ⟨fun k l => ?_, fun k l c => ?_⟩ <;> rw [es, perm_apply]
    · split_ifs <;> simp
    · rw [hf] at c
      rw [if_neg (by rw [Equiv.swap_apply_def]; clear * - c hij; grind)]; simp
  have sP : s ∈ P := Submonoid.mem_units_of_val_mem_inv_val_mem _ s2 (by rw [s1]; exact s2)
  have key : ∀ g ∈ P, ‖g.val j i‖ < 1 → g ∈ iwahoriSubgroupWithDiagonal ι (units F) := fun g hg c => by
    have o : g.val ∈ order F id := ⟨hg.1.1, fun k l d => by
      by_cases e : k = j ∧ l = i
      · rwa [e.1, e.2]
      · exact hg.1.2 k l ((hf k l).2 ⟨d, e⟩)⟩
    have n := (mem_maxCompact_iff_diag o).1 (mem_maxCompact'.2 fun k l => ⟨hg.1.1 k l, hg.2.1 k l⟩)
    exact (mem_iw' hU).2 ⟨o, fun k => ⟨Units.mk0 (g.val k k) fun e => by simpa [e] using n k, n k, rfl⟩⟩
  refine ⟨P, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · rcases (show ‖g.val j i‖ ≤ 1 from hg.1.1 j i).lt_or_eq with c | c
    · exact .inl (key g hg c)
    have h0 : g.val j i ≠ 0 := fun e => by simp [e] at c
    have ha : colOp j (fun k => if k = i then g.val i i / g.val j i else 0) ∈ iwahoriSubgroupWithDiagonal ι (units F) :=
      colOp_mem (fun k => by split_ifs; exacts [div_le ((hg.1.1 i i).trans c.ge), by simp]) fun k d => by simp [(hij.trans d).ne']
    refine .inr ⟨_, ha, _, key _ (mul_mem (inv_mem sP) (mul_mem (inv_mem (le ha)) hg)) ?_, by group⟩
    have : ∀ y : GL ι F, (s * y).val j i = y.val i i := fun y => by simpa [es] using mono_mul_apply y 1 (Equiv.swap i j) i i
    rw [s1, this, colOp_inv_mul]
    simp [hij.ne, h0]
  · rintro (hg | ⟨a, ha, b, hb, rfl⟩)
    exacts [le hg, mul_mem (mul_mem (le ha) sP) (le hb)]
end ArtinAllFields.Loc.IwahoriGroup₂
