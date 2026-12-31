import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.JacquetIntegrals
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
def HasUnitriangularRows (l : ℕ) (g : GL (Fin n) (Fv F v)) : Prop :=
  ∀ a b : Fin n, l ≤ a → b ≤ a → g.val a b = (1 : Matrix _ _ (Fv F v)) a b
theorem HasUnitriangularRows.inv_row {c : Fin n} {g : GL (Fin n) (Fv F v)} (h : HasUnitriangularRows c g) (b) (hb : b ≤ c) :
    (g⁻¹).val c b = (1 : Matrix _ _ (Fv F v)) c b := by
  let m : Matrix (Fin n) (Fin n) (Fv F v) := fun a b => if c ≤ a then g.val a b else (1 : Matrix _ _ (Fv F v)) a b
  have h1 : ∀ a b, b ≤ a → m a b = (1 : Matrix _ _ (Fv F v)) a b := fun a b e => by
    simp only [m]; split_ifs with k
    exacts [h a b k e, rfl]
  have hd : m.det = 1 := by
    rw [det_of_isUpperTriangular (M := m) fun a b e => by rw [h1 a b (le_of_lt e)]; exact one_apply_ne (ne_of_gt e)]
    exact Finset.prod_eq_one fun a _ => by rw [h1 a a le_rfl, one_apply_eq]
  let u := GeneralLinearGroup.mkOfDetNeZero m (by simp [hd])
  have hu : UniT u⁻¹ := UniT.inv (u := u) h1
  have : (u⁻¹).val c ᵥ* g.val = (u⁻¹).val c ᵥ* u.val := funext fun j => by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases k : c ≤ a
    · rw [show u.val a j = g.val a j from if_pos k]
    · rw [hu c a (not_le.1 k).le, one_apply_ne (not_le.1 k).ne']; simp
  have e : (u⁻¹).val c = (g⁻¹).val c := by
    have := congrArg (· ᵥ* (g⁻¹).val) this
    simp only [vecMul_vecMul, Units.mul_inv, vecMul_one] at this
    rw [this, ← vecMul_vecMul, show (u⁻¹).val c ᵥ* u.val = ((u⁻¹).val * u.val) c from rfl, Units.inv_mul]
    ext j; simp [vecMul, dotProduct, one_apply]
  rw [← e, hu c b hb]
def VC (v : Pl F) (c : Fin n) : Subgroup (GL (Fin n) (Fv F v)) :=
  unipotentRadicalGL (om n c) _ ⊓ unipotentRadicalGL (fun a => if a = c then 0 else 1) _
theorem mem_columnSubgroup_iff {c : Fin n} {x} : x ∈ VC v c ↔ ∀ a b, (b = c → c ≤ a) → x.val a b = (1 : Matrix _ _ (Fv F v)) a b := by
  simp only [VC, Subgroup.mem_inf, mem_unipotentRadicalGL, Rad, om]
  refine ⟨fun h a b k => ?_, fun h => ⟨fun a b k => h a b fun e => ?_, fun a b k => h a b fun e => ?_⟩⟩
  · by_cases e : b = c
    · exact h.1 a b (by have : (c : ℕ) ≤ a := k e; split_ifs <;> omega)
    · exact h.2 a b (by rw [if_neg e]; split_ifs <;> omega)
  · subst e; by_contra k'; simp [show (a : ℕ) < b from not_le.1 k'] at k
  · by_contra k'; simp [e, (not_le.1 k').ne] at k
theorem columnSubgroup_le_upperUnipotentGroup (c : Fin n) : VC v c ≤ UpperUnipotentGroup n v := fun _ h a b k => mem_columnSubgroup_iff.1 h a b fun e => e ▸ k
theorem columnSubgroup_conj_superdiagonalSum {l c : Fin n} (hc : (c : ℕ) = l + 1) {g x : GL (Fin n) (Fv F v)} (hg : HasUnitriangularRows c g) (hx : x ∈ VC v c) :
    UniT (g * x * g⁻¹) ∧ supA (g * x * g⁻¹).val = ∑ i, g.val l i * (x.val - 1) i c := by
  have e : ∀ a b, (g * x * g⁻¹).val a b = (1 : Matrix _ _ (Fv F v)) a b +
      (∑ i, g.val a i * (x.val - 1) i c) * (g⁻¹).val c b := fun a b => by
    have : (g * x * g⁻¹).val = 1 + g.val * (x.val - 1) * (g⁻¹).val := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; simp
    rw [this, Matrix.add_apply, mul_apply, Finset.sum_eq_single c (fun k _ e => by
      rw [mul_apply, Finset.sum_eq_zero fun i _ => by
        rw [Matrix.sub_apply, mem_columnSubgroup_iff.1 hx i k fun z => (e z).elim, sub_self, mul_zero], zero_mul]) (by simp)]
    rfl
  have z : ∀ a, c ≤ a → ∑ i, g.val a i * (x.val - 1) i c = 0 := fun a k => Finset.sum_eq_zero fun i _ => by
    by_cases k' : c ≤ i
    · rw [Matrix.sub_apply, mem_columnSubgroup_iff.1 hx i c fun _ => k', sub_self, mul_zero]
    · have := (not_le.1 k').trans_le k
      rw [hg a i k this.le, one_apply_ne this.ne', zero_mul]
  refine ⟨fun a b k => ?_, ?_⟩
  · rw [e]
    by_cases k' : c ≤ a
    · rw [z a k']; simp
    · have := k.trans_lt (not_le.1 k')
      rw [hg.inv_row b this.le, one_apply_ne this.ne']; simp
  · rw [superdiagonalSum_fin, Finset.sum_eq_single l, Finset.sum_eq_single c]
    · rw [if_pos hc, e, hg.inv_row c le_rfl, one_apply_ne (by intro k; rw [k] at hc; omega)]; simp
    · exact fun b _ k => if_neg fun k' => k (Fin.ext (by omega))
    · simp
    · refine fun a _ k => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with k'
      · rw [e, one_apply_ne (by intro k; rw [k] at k'; omega), zero_add]
        by_cases k2 : c ≤ a
        · rw [z a k2, zero_mul]
        · have : b < c := by
            have : (a : ℕ) ≠ l := fun x => k (Fin.ext x)
            have : (a : ℕ) < c := not_le.1 k2
            show (b : ℕ) < c; omega
          rw [hg.inv_row b this.le, one_apply_ne this.ne', mul_zero]
      · rfl
    · simp
theorem HasUnitriangularRows.step {l : Fin n} {m : ℕ} (hm : 0 < m) {g : GL (Fin n) (Fv F v)} (hg : HasUnitriangularRows (l + 1) g)
    (h : ∀ i ≤ l, ‖(g.val - 1) l i‖ ≤ (qv v)⁻¹ ^ m) : ∃ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, HasUnitriangularRows l (g * j⁻¹) := by
  obtain ⟨j, hj, e⟩ := Cong.exists_gl (v := v) hm
    (g := of fun a b => if a = l ∧ b ≤ l then g.val a b else (1 : Matrix _ _ (Fv F v)) a b) fun a b => by
      rw [Matrix.sub_apply, of_apply]; split_ifs with k
      · obtain ⟨rfl, k⟩ := k; exact h b k
      · simpa using (pow_pos (inv_residueCard_pos₂ v) m).le
  refine ⟨j, hj, fun a b k k' => ?_⟩
  let ρ : Fin n → Fv F v := fun b => if b ≤ a then (1 : Matrix _ _ (Fv F v)) a b else g.val a b
  have : ρ ᵥ* j.val = g.val a := funext fun x => by
    rw [← sub_add_cancel j.val 1, vecMul_add, vecMul_one, Pi.add_apply, vecMul, dotProduct,
      Finset.sum_eq_single l (fun y _ k => by simp [e, k]) (by simp)]
    have k : l ≤ a := k
    simp only [ρ, if_pos k, e, Matrix.sub_apply, of_apply, true_and]
    rcases k.eq_or_lt with rfl | k
    · split_ifs <;> simp
    · rw [one_apply_ne k.ne', zero_mul, zero_add]
      split_ifs with k2
      exacts [(hg a x k k2).symm, rfl]
  have : (g * j⁻¹).val a = ρ := by
    rw [← vecMul_one ρ, ← j.mul_inv, ← vecMul_vecMul, this]; rfl
  rw [this]; exact if_pos k'
def KirillovInductiveClaim (ψ : AddChar (Fv F v) Circle) (J : Subgroup (GL (Fin n) (Fv F v))) (l : ℕ) (W : FnL n v) : Prop :=
  W 1 = 1 ∧ ∀ g, HasUnitriangularRows l g → W g ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * g ∈ J ∧ W g = ψ (supA u.val)
theorem kirillov_succ (hc : Continuous ψ) (hψ : ψ ≠ 1) {P : Submodule ℂ (FnL n v)} (hR : IsRightInvariantSpace P)
    (hs : ∀ W ∈ P, FSmooth W) (hW : IsWhittakerSpace ψ P) {J : Subgroup (GL (Fin n) (Fv F v))}
    (ho : IsOpen (J : Set (GL (Fin n) (Fv F v)))) {l c : Fin n} (e : (c : ℕ) = l + 1) {W} (m : W ∈ P)
    (h : KirillovInductiveClaim ψ J l W) : ∃ W' ∈ P, KirillovInductiveClaim ψ J c W' := by
  obtain ⟨κ, hκ, eκ⟩ := exists_kappa (n := n) hc
  have cV : IsClosed (VC v c : Set (GL (Fin n) (Fv F v))) := (isClosed_unipotentRadicalGL _).inter (isClosed_unipotentRadicalGL _)
  have hB : Big (VC v c) := (big_of isClosed_unitriangularGroup (by rw [show unitriangularSubgroup _ _ = UpperUnipotentGroup n v from rfl, upperUnipotentGroup_eq_comap_siegelLevi]; exact exh isClosedEmbedding_mSH _)).sub
    cV (columnSubgroup_le_upperUnipotentGroup c)
  have hκ' : Ch (VC v c) κ := ⟨hκ.lc, fun a ha => hκ.mul' a (columnSubgroup_le_upperUnipotentGroup c ha), hκ.one⟩
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hB
  have := hν.fin
  obtain ⟨y0, hy⟩ : ∃ y, ψ y ≠ 1 := by
    by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ h)
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (inter_mem (ho.mem_nhds J.one_mem) ((hs W m).mem_nhds (rightTranslate_one₃ W)))
  have ne : ∀ i : {i // i ≤ l}, i.1 ≠ c := fun i k => by have : (i.1 : ℕ) ≤ l := i.2; rw [k] at this; omega
  have tV : ∀ i : {i // i ≤ l}, ∀ t, tv (ne i) t ∈ VC v c := fun i t => mem_columnSubgroup_iff.2 fun a b k => by
    rw [transvectionGL_val_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    have : (i.1 : ℕ) ≤ l := i.2
    have : (c : ℕ) ≤ i.1 := k rfl
    omega
  have t0 : ∀ i : Fin n, Continuous (transvection i c : Fv F v → _) := fun i => continuous_matrix fun a b => by
    simp only [transvection, Matrix.add_apply, single_apply]; split_ifs <;> fun_prop
  have tc : ∀ i, Continuous (tv (v := v) (ne i)) := fun i => Units.continuous_iff.2
    ⟨t0 i, (t0 i).comp continuous_neg⟩
  obtain ⟨J', hJ, hC⟩ := hB (⋃ i, tv (ne i) '' Metric.closedBall 0 (‖y0‖ * qv v ^ (M + 1)))
    (isCompact_iUnion fun i => (isCompact_closedBall _ _).image (tc i))
    (Set.iUnion_subset fun i => by rintro _ ⟨t, -, rfl⟩; exact tV i t)
  obtain ⟨s, r, a, h1, -, h3⟩ := exists_finite_sum_twisted_average (hs W m) hκ.lc ν J' hJ.2.1
  have p0 : ((ν.real J' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hν.real_pos hJ).ne'
  have mW : ∑ x ∈ s, a x • κ (r x) • rt (r x) W ∈ P :=
    P.sum_mem fun x _ => P.smul_mem _ (P.smul_mem _ (hR _ _ m))
  replace h3 : ∀ g, TwistedAverage ν κ J' LinearMap.id W g = (∑ x ∈ s, a x • κ (r x) • rt (r x) W) g := h3 _
  generalize ∑ x ∈ s, a x • κ (r x) • rt (r x) W = W' at mW h3
  have val : ∀ g, HasUnitriangularRows c g → (∀ x ∈ J', κ x * ψ (supA (g * x * g⁻¹).val) = 1) → W' g = ν.real J' * W g :=
    fun g hg H => by
      rw [← h3, TwistedAverage, setIntegral_congr_fun hJ.meas (g := fun _ => W g) fun x hx => by
        have := hW W m _ (columnSubgroup_conj_superdiagonalSum (l := l) e hg (hJ.1 hx)).1 g
        rw [inv_mul_cancel_right] at this
        simp only [LinearMap.id_apply, this, ← mul_assoc, H x hx, one_mul]]
      simp
  refine ⟨((ν.real J' : ℝ) : ℂ)⁻¹ • W', P.smul_mem _ mW, ?_, fun g hg h0 => ?_⟩
  · rw [Pi.smul_apply, val 1 (fun _ _ _ _ => rfl) fun x hx => by simp [eκ x (columnSubgroup_le_upperUnipotentGroup c (hJ.1 hx))], h.1]
    simp [p0]
  have h0 : W' g ≠ 0 := fun z => h0 (by simp [z])
  have H : ∀ x ∈ J', κ x * ψ (supA (g * x * g⁻¹).val) = 1 := fun x hx => by
    have a1 := char_mul_II_mul_right hν hκ' hJ hx LinearMap.id W g
    have a2 := hW W' mW _ (columnSubgroup_conj_superdiagonalSum (l := l) e hg (hJ.1 hx)).1 g
    rw [inv_mul_cancel_right] at a2
    rw [h3, h3, a2, ← mul_assoc] at a1
    exact mul_right_cancel₀ h0 (a1.trans (one_mul _).symm)
  obtain ⟨j, hj, q⟩ := HasUnitriangularRows.step (l := l) (Nat.succ_pos M) (e ▸ hg) fun i hi => not_lt.1 fun k => by
    have q0 := residueCard_pos₃ v
    have a0 : (g.val - 1) l i ≠ 0 := norm_pos_iff.1 ((pow_pos (inv_residueCard_pos₂ v) _).trans k)
    have := H (tv (ne ⟨i, hi⟩) (y0 / (g.val - 1) l i)) (hC (Set.mem_iUnion.2 ⟨⟨i, hi⟩, _, by
      rw [mem_closedBall_zero_iff, norm_div, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [inv_pow] at k
      exact (inv_lt_of_inv_lt₀ (by positivity) k).le, rfl⟩))
    have s1 := (columnSubgroup_conj_superdiagonalSum (l := l) (g := 1) e (fun _ _ _ _ => rfl) (tV ⟨i, hi⟩ (y0 / (g.val - 1) l i))).2
    rw [one_mul, inv_one, mul_one] at s1
    rw [eκ _ (columnSubgroup_le_upperUnipotentGroup c (tV _ _)), (columnSubgroup_conj_superdiagonalSum (l := l) e hg (tV _ _)).2, s1, inv_mul_eq_one₀ (Circle.coe_ne_zero _),
      Circle.coe_inj, eq_comm, ← mul_inv_eq_one, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at this
    refine hy (this.symm ▸ congrArg ψ ?_)
    rw [Finset.sum_eq_single i (fun b _ k => by simp [transvectionGL_val_apply, k.symm]) (by simp), ← sub_mul]
    simp only [Matrix.sub_apply, transvectionGL_val_apply, Units.val_one] at a0 ⊢
    simp; field_simp
  have hj := hM j (principalCongruenceSubgroupGL_anti (Nat.le_succ M) hj)
  have e1 : W g = W (g * j⁻¹) := by rw [← congrFun (show rt j W = W from hj.2) (g * j⁻¹)]; simp [rt]
  have e2 : (((ν.real J' : ℝ) : ℂ)⁻¹ • W') g = W (g * j⁻¹) := by
    rw [Pi.smul_apply, val g hg H, smul_eq_mul, inv_mul_cancel_left₀ p0, e1]
  obtain ⟨u, a, b, d⟩ := h.2 _ q fun z => h0 (by rw [val g hg H, e1, z, mul_zero])
  exact ⟨u, a, by simpa [mul_assoc] using J.mul_mem b hj.1, e2.trans d⟩
def Mirabolic₂ (n : ℕ) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) where
  carrier := {p | eA n _ ᵥ* p.val = eA n _}
  one_mem' := vecMul_one _
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => show _ = _ by rw [Units.val_mul, ← vecMul_vecMul, ha, hb]
  inv_mem' := fun {a} (ha : _ = _) => show _ = _ by
    conv_lhs => rw [← ha, vecMul_vecMul, Units.mul_inv, vecMul_one]
theorem inKirS (n : ℕ) (hc : Continuous ψ) (hψ : ψ ≠ 1) : KirillovRestrictionOnto n ψ := by
  intro P h0 hR hs hW J ho hK hJ
  have ind : ∀ l, l ≤ n - 1 → ∃ W ∈ P, KirillovInductiveClaim ψ J l W := fun l => by
    induction l with
    | zero =>
      obtain ⟨W, m, n0⟩ := (Submodule.ne_bot_iff P).1 h0
      obtain ⟨g, hg⟩ := Function.ne_iff.1 n0
      have m' := P.smul_mem (W g)⁻¹ (hR g W m)
      have e : ((W g)⁻¹ • rt g W) 1 = 1 := by simpa [rt] using inv_mul_cancel₀ hg
      exact fun _ => ⟨_, m', e, fun u hu _ => ⟨u, fun a b => hu a b (Nat.zero_le _), by simp, by
        simpa [e] using hW _ m' u (fun a b => hu a b (Nat.zero_le _)) 1⟩⟩
    | succ l ih =>
      intro k
      obtain ⟨W, m, h⟩ := ih (by omega)
      exact kirillov_succ hc hψ hR hs hW ho (l := ⟨l, by omega⟩) (c := ⟨l + 1, by omega⟩) rfl m h
  obtain ⟨W, m, w1, h⟩ := ind _ le_rfl
  have mq : ∀ p ∈ Mirabolic₂ n v, HasUnitriangularRows (n - 1) p := fun p hp a b k _ => by
    have := congrFun (show _ = _ from hp) b
    have e : eA n (Fv F v) = Pi.single a 1 := funext fun i => by
      have := i.2; have := a.2
      simp only [eA, Pi.single_apply, Fin.ext_iff]; congr 1; ext; omega
    simpa [e, one_apply, Pi.single_apply, eq_comm] using this
  let H := J ⊓ Mirabolic₂ n v
  have cl : IsClosed (H : Set (GL (Fin n) (Fv F v))) := (Subgroup.isClosed_of_isOpen _ ho).inter
    (isClosed_eq (continuous_const.matrix_vecMul Units.continuous_val) continuous_const)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (integralGLSubgroup_compact.of_isClosed_subset cl (inf_le_left.trans hK))
  obtain ⟨s, r, c, -, e⟩ := quad (G := H) _ ((isLocallyConstant_rt_of_fSmooth (hs W m)).comp_continuous continuous_subtype_val)
    (normalizedHaar H Set.univ) _ isCompact_univ
  have k : ∀ g, (∑ x ∈ s, c x • rt (r x).1 W) g = ∫ j : H, W (g * j.1) ∂normalizedHaar H Set.univ :=
    fun g => by simpa [rt] using (e fun f => f g).symm
  have oA : IsOpen {j : H | W j.1 ≠ 0} :=
    isOpen_ne.preimage ((hs W m).isLocallyConstant.continuous.comp continuous_subtype_val)
  have c0 : ∫ j : H, W j.1 ∂normalizedHaar H Set.univ ≠ 0 := by
    have : (fun j : H => W j.1) = {j : H | W j.1 ≠ 0}.indicator fun _ => 1 := funext fun j => by
      by_cases z : W j.1 = 0
      · simp [z]
      · obtain ⟨u, a, b, d⟩ := h _ (mq _ j.2.2) z
        rw [Set.indicator_of_mem z, d, hJ u (by simpa using J.mul_mem j.2.1 (J.inv_mem b)) a]; rfl
    rw [this, integral_indicator_const _ oA.measurableSet]
    simpa [Measure.real] using ENNReal.toReal_ne_zero.2 ⟨oA.measure_ne_zero _ ⟨1, by simp [w1]⟩, measure_ne_top _ _⟩
  refine ⟨(∫ j : H, W j.1 ∂normalizedHaar H Set.univ)⁻¹ • ∑ x ∈ s, c x • rt (r x).1 W,
    P.smul_mem _ (P.sum_mem fun x _ => P.smul_mem _ (hR _ _ m)), fun p hp => ⟨fun hj => ?_, fun z => ?_⟩⟩
  · rw [Pi.smul_apply, k, smul_eq_mul, inv_mul_eq_one₀ c0]
    exact (integral_mul_left_eq_self (fun j : H => W j.1) ⟨p, hj, hp⟩).symm
  · obtain ⟨j, hj⟩ : ∃ j : H, W (p * j.1) ≠ 0 := by
      by_contra c; push Not at c; exact z (by simp [k, c])
    obtain ⟨u, a, b, -⟩ := h _ (mq _ (mul_mem hp j.2.2)) hj
    exact ⟨u, a, by simpa [mul_assoc] using J.mul_mem b (J.inv_mem j.2.1)⟩
end WhittakerFunctionals
