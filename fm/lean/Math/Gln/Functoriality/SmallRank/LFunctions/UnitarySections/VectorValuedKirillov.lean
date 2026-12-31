import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]
def WhY (ψ : AddChar (Fv F v) Circle) (P : Submodule ℂ (GL (Fin n) (Fv F v) → Y)) : Prop :=
  ∀ W ∈ P, ∀ u, UniT u → ∀ g, W (u * g) = (ψ (supA u.val) : ℂ) • W g
def KirillovSupportCondition (ψ : AddChar (Fv F v) Circle) (J : Subgroup (GL (Fin n) (Fv F v))) (l : ℕ) (W : GL (Fin n) (Fv F v) → Y) :
    Prop := W 1 ≠ 0 ∧ ∀ g, HasUnitriangularRows l g → W g ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * g ∈ J ∧ W g = (ψ (supA u.val) : ℂ) • W 1
theorem dual_ext' {x y : Y} (h : ∀ ℓ : Y →ₗ[ℂ] ℂ, ℓ x = ℓ y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun ℓ => by rw [map_sub, h, sub_self]
theorem exists_dual_ne {x : Y} (h : x ≠ 0) : ∃ ℓ : Y →ₗ[ℂ] ℂ, ℓ x ≠ 0 := by
  by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff ℂ x).1 hc)
theorem kirillovSupportCondition_succ (hc : Continuous ψ) (hψ : ψ ≠ 1) {P : Submodule ℂ (GL (Fin n) (Fv F v) → Y)} (hR : IsRightInvariantSpace P)
    (hs : ∀ W ∈ P, FSmooth W) (hW : WhY ψ P) {J : Subgroup (GL (Fin n) (Fv F v))}
    (ho : IsOpen (J : Set (GL (Fin n) (Fv F v)))) {l c : Fin n} (e : (c : ℕ) = l + 1) {W} (m : W ∈ P)
    (h : KirillovSupportCondition ψ J l W) : ∃ W' ∈ P, KirillovSupportCondition ψ J c W' := by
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
  generalize ∑ x ∈ s, a x • κ (r x) • rt (r x) W = W' at mW h3
  have val : ∀ g, HasUnitriangularRows c g → (∀ x ∈ J', κ x * ψ (supA (g * x * g⁻¹).val) = 1) →
      W' g = ((ν.real J' : ℝ) : ℂ) • W g := fun g hg H => dual_ext' fun ℓ => by
    rw [← h3, WhittakerFunctionals.TwistedAverage, setIntegral_congr_fun hJ.meas (g := fun _ => ℓ (W g)) fun x hx => by
      have := hW W m _ (columnSubgroup_conj_superdiagonalSum (l := l) e hg (hJ.1 hx)).1 g
      rw [inv_mul_cancel_right] at this
      simp only [this, map_smul, smul_eq_mul, ← mul_assoc, H x hx, one_mul]]
    simp
  have e3 : (((ν.real J' : ℝ) : ℂ)⁻¹ • W') 1 = W 1 := by
    rw [Pi.smul_apply, val 1 (fun _ _ _ _ => rfl) fun x hx => by simp [eκ x (columnSubgroup_le_upperUnipotentGroup c (hJ.1 hx))], smul_smul,
      inv_mul_cancel₀ p0, one_smul]
  refine ⟨((ν.real J' : ℝ) : ℂ)⁻¹ • W', P.smul_mem _ mW, by rw [e3]; exact h.1, fun g hg h0 => ?_⟩
  have h0' : W' g ≠ 0 := fun z => h0 (by simp [z])
  have H : ∀ x ∈ J', κ x * ψ (supA (g * x * g⁻¹).val) = 1 := fun x hx => by
    obtain ⟨ℓ, hℓ⟩ := exists_dual_ne h0'
    have a1 := char_mul_II_mul_right hν hκ' hJ hx ℓ W g
    have a2 := hW W' mW _ (columnSubgroup_conj_superdiagonalSum (l := l) e hg (hJ.1 hx)).1 g
    rw [inv_mul_cancel_right] at a2
    rw [h3, h3, a2, map_smul, smul_eq_mul, ← mul_assoc] at a1
    exact mul_right_cancel₀ hℓ (a1.trans (one_mul _).symm)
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
    rw [Pi.smul_apply, val g hg H, smul_smul, inv_mul_cancel₀ p0, one_smul, e1]
  obtain ⟨u, a, b, d⟩ := h.2 _ q fun z => h0 (by rw [e2, z])
  exact ⟨u, a, by simpa [mul_assoc] using J.mul_mem b hj.1, by rw [e2, d, e3]⟩

theorem exists_kirillov_vector_valued (hc : Continuous ψ) (hψ : ψ ≠ 1) (P : Submodule ℂ (GL (Fin n) (Fv F v) → Y)) (h0 : P ≠ ⊥)
    (hR : IsRightInvariantSpace P) (hs : ∀ W ∈ P, FSmooth W) (hW : WhY ψ P) (J : Subgroup (GL (Fin n) (Fv F v)))
    (ho : IsOpen (J : Set (GL (Fin n) (Fv F v)))) (hK : J ≤ IntegralGLSubgroup v _) (hJ : ∀ u ∈ J, UniT u → ψ (supA u.val) = 1) :
    ∃ W ∈ P, W 1 ≠ 0 ∧ ∀ p : GL (Fin n) (Fv F v), eA n _ ᵥ* p.val = eA n _ →
      (p ∈ J → W p = W 1) ∧ (W p ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J) := by
  have ind : ∀ l, l ≤ n - 1 → ∃ W ∈ P, KirillovSupportCondition ψ J l W := fun l => by
    induction l with
    | zero =>
      obtain ⟨W, m, n0⟩ := (Submodule.ne_bot_iff P).1 h0
      obtain ⟨g, hg⟩ := Function.ne_iff.1 n0
      have m' := hR g W m
      refine fun _ => ⟨_, m', by simpa [rt] using hg, fun u hu _ => ⟨u, fun a b => hu a b (Nat.zero_le _), by simp, ?_⟩⟩
      have := hW _ m' u (fun a b => hu a b (Nat.zero_le _)) 1
      rwa [mul_one] at this
    | succ l ih =>
      intro k
      obtain ⟨W, m, h⟩ := ih (by omega)
      exact kirillovSupportCondition_succ hc hψ hR hs hW ho (l := ⟨l, by omega⟩) (c := ⟨l + 1, by omega⟩) rfl m h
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
  have k : ∀ (ℓ : Y →ₗ[ℂ] ℂ) g, ℓ ((∑ x ∈ s, c x • rt (r x).1 W) g) = ∫ j : H, ℓ (W (g * j.1)) ∂normalizedHaar H Set.univ :=
    fun ℓ g => by simpa [rt, map_sum, map_smul] using (e fun f => ℓ (f g)).symm
  have oA : IsOpen {j : H | W j.1 ≠ 0} :=
    ((hs W m).isLocallyConstant.comp_continuous continuous_subtype_val) {y | y ≠ 0}
  have val : ∀ j : H, W j.1 ≠ 0 → W j.1 = W 1 := fun j z => by
    obtain ⟨u, a, b, d⟩ := h _ (mq _ j.2.2) z
    rw [d, hJ u (by simpa using J.mul_mem j.2.1 (J.inv_mem b)) a]; simp
  set ν := (normalizedHaar H Set.univ).real {j : H | W j.1 ≠ 0}
  have νpos : ν ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨oA.measure_ne_zero _ ⟨1, by simpa using w1⟩, measure_ne_top _ _⟩
  have k1 : ∀ ℓ : Y →ₗ[ℂ] ℂ, ∫ j : H, ℓ (W j.1) ∂normalizedHaar H Set.univ = ν * ℓ (W 1) := fun ℓ => by
    have : (fun j : H => ℓ (W j.1)) = {j : H | W j.1 ≠ 0}.indicator fun _ => ℓ (W 1) := funext fun j => by
      by_cases z : W j.1 = 0
      · simp [z]
      · rw [Set.indicator_of_mem z, val j z]
    rw [this, integral_indicator_const _ oA.measurableSet]; simp [ν]
  refine ⟨∑ x ∈ s, c x • rt (r x).1 W, P.sum_mem fun x _ => P.smul_mem _ (hR _ _ m), ?_, fun p hp => ⟨fun hj => ?_, fun z => ?_⟩⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_dual_ne w1
    intro z
    have := k ℓ 1
    rw [z, map_zero] at this
    simp only [one_mul] at this
    rw [k1] at this
    exact mul_ne_zero (by exact_mod_cast νpos) hℓ this.symm
  · refine dual_ext' fun ℓ => ?_
    rw [k, k]
    simp only [one_mul]
    exact integral_mul_left_eq_self (fun j : H => ℓ (W j.1)) ⟨p, hj, hp⟩
  · obtain ⟨j, hj⟩ : ∃ j : H, W (p * j.1) ≠ 0 := by
      by_contra c0; push Not at c0
      exact z (dual_ext' fun ℓ => by rw [k]; simp [c0])
    obtain ⟨u, a, b, -⟩ := h _ (mq _ (mul_mem hp j.2.2)) hj
    exact ⟨u, a, by simpa [mul_assoc] using J.mul_mem b (J.inv_mem j.2.1)⟩
end UnitaryLift.Sec
