import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C MulAut
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb PreservesSubgroupFamily PowerHasSingleRoot IsIsotropicSubgroup PrimePowerUnipotentOnLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k s : MulAut Y.Q} {l m : Y.Q → ℂ_[p]} {e β : ℂ_[p]}
variable (s e) in
def otherWeightAnnihilator (U : Subgroup Y.Q) : Subgroup Y.Q where
  carrier := {y | y ∈ U ∧ ∀ l, isFormOfOtherWeight U s e l → l y = 0}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun l w => by rw [w.1.2.2 _ a.1 _ b.1, a.2 l w, b.2 l w, add_zero]⟩
  one_mem' := ⟨one_mem _, fun _ w => form_apply_one_eq_zero w.1⟩
  inv_mem' a := ⟨inv_mem a.1, fun l w => by rw [form_apply_inv w.1 a.1, a.2 l w, neg_zero]⟩
theorem otherWeightAnnihilator_saturated : IsSaturatedLatticePreimage U (otherWeightAnnihilator s e U) := fun _ => ⟨fun a => ⟨a.1, fun _ _ z => z _ a⟩, fun a => ⟨a.1, fun l w => a.2 l w.1 fun _ m => m.2 l w⟩⟩
theorem form_comp_of_form_map (c : Continuous k) (a : IsZeroExtendedHom (U.map k.toMonoidHom) l) : IsZeroExtendedHom U (l ∘ k) := ⟨a.1.comp c, fun _ n => a.2.1 _ (mt (Subgroup.mem_map_iff_mem k.injective).1 n), fun x u y v => (congrArg l (map_mul k x y)).trans (a.2.2 _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩)⟩
theorem ks_otherWeightAnnihilator (c : Continuous k) (w : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → IsOpen (U.map k.toMonoidHom : Set Y.Q) → ∀ l β, β ≠ e → IsZeroExtendedHom (U.map k.toMonoidHom) l → HasGeneralizedWeight s β l → HasGeneralizedWeight s β (l ∘ k)) : PreservesSubgroupFamily (otherWeightAnnihilator s e) k :=
  fun U o y m => ⟨⟨y, m.1, rfl⟩, fun l ⟨a, β, n, b⟩ => m.2 (l ∘ k) ⟨form_comp_of_form_map c a, β, n, w U o (by rw [Subgroup.map_equiv_eq_comap_symm']; exact o.preimage (continuous_inv_mulAut_of_t2 c)) l β n a b⟩⟩
theorem exists_conj_mul_pow_eq_conj_mul_pow [O.Normal] (t : ∀ y, k y * y⁻¹ ∈ O) (c : Y.Q) (n : ℕ) : (∀ y, (k ^ n) y * y⁻¹ ∈ O) ∧ ∃ d : Y.Q, (conj c * k) ^ n = conj d * k ^ n ∧ (d : Y.Q ⧸ O) = (c : Y.Q ⧸ O) ^ n := by
  induction n with
  | zero => exact ⟨by simp, 1, by simp, by simp⟩
  | succ n i =>
    obtain ⟨i, d, a, b⟩ := i
    refine ⟨fun y => by simpa [pow_succ'] using mul_mem (t ((k ^ n) y)) (i y), c * k d, by rw [pow_succ', a, pow_succ']; ext; simp [mul_assoc], ?_⟩
    have := (QuotientGroup.eq_one_iff _).2 (t d)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at this
    rw [QuotientGroup.mk_mul, this, b, pow_succ']
theorem tendsto_pow_apply_of_eventually_mem {g : MulAut Y.Q} (c : Continuous g) {f : ℕ → MulAut Y.Q} (H : ∀ N : OpenSubgroup Y.Q, ∀ᶠ n in atTop, ∀ y, (g y)⁻¹ * f n y ∈ N) (m : ℕ) (y) : Tendsto (fun i => (f i ^ m) y) atTop (𝓝 ((g ^ m) y)) := tendsto_nhds.2 fun W o w => by
  obtain ⟨N, cr, le⟩ := exists_Cr_subset_of_isOpen Y (o.preimage (continuous_const_mul ((g ^ m) y))) (by simpa using w)
  filter_upwards [H ⟨N, cr.1⟩] with i a
  have : ∀ m : ℕ, ((g ^ m) y)⁻¹ * (f i ^ m) y ∈ N := fun m => by
    induction m with
    | zero => simp
    | succ m b => simpa [pow_succ'] using mul_mem (cr.2 g c _ b) (a ((f i ^ m) y))
  simpa using le (this m)
variable (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s)
include h
theorem branchedGaloisCover_otherWeightAnnihilator : SO.U.IsSubgroupTower (otherWeightAnnihilator s e) := ⟨fun U o => ⟨otherWeightAnnihilator_saturated, fun O le o' y m => ⟨le m.1, fun l ⟨a, β, n, b⟩ => (Set.indicator_of_mem m.1 l).symm.trans (m.2 _ ⟨(Ho_indicator_and_eq_zero_of_restrict a o' le).1, β, n, (hasGeneralizedWeight_indicator_iff h o o' le a).2 b⟩)⟩⟩, by
  rintro _ ⟨q, rfl⟩
  exact ks_otherWeightAnnihilator (hasMultiplier_conj_one q).1 fun U _ o l β _ a b => hasGeneralizedWeight_comp (P := IsZeroExtendedHom _) (fun l a => (formSubmodule _).sub_mem (log_form_isForm h o a) ((formSubmodule _).smul_mem β a)) (fun l a => log_comp_conj h o a q) a b⟩
theorem isFormOfOtherWeight_comp (cr : IsOpenCharacteristicSubgroup O) (w : isFormOfOtherWeight O s e l) : isFormOfOtherWeight O s e (l ∘ s) := ⟨isForm_comp_of_isOpenInvariant w.1 h.1 (Ke_of_Cr cr h.1), w.2.imp fun _ a => ⟨a.1, hasGeneralizedWeight_comp (P := fun _ => True) (fun _ _ => trivial) (fun l _ => log_comp_eq_of_commute (.refl s) l) trivial a.2⟩⟩
variable {q : ℤ_[p]ˣ} (hq : HasMultiplier₂ s q) (nq : ¬ IsOfFinOrder q)
include hq nq
theorem otherWeightAnnihilator_isotropic (o : IsOpen (U : Set Y.Q)) : IsIsotropicSubgroup U (otherWeightAnnihilator s (lm p (zC p q)) U) := fun y m l ⟨_, x, _, l', c, u, d, a⟩ z n => by
  have := n.2 l' ⟨d.1, 0, (log_unit_ne_zero_of_not_isOfFinOrder h hq nq).symm, hasGeneralizedWeight_zero_of_orthogonal_otherWeight h hq o u.2.1 d.1 fun f w => (d.2 f w.1).trans (m.2 f w)⟩
  simpa using zC_injective (((a z).symm.trans this).trans (map_zero _).symm)
variable (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (k1 : HasMultiplier₂ k 1) (mv : OnlyWeightsMoveOnAllLayers {k} s (lm p (zC p q)) {1})
include hk mv
omit hq nq in
theorem lg_eq_zero_of_isFormOfOtherWeight (o : IsOpen (U : Set Y.Q)) (w : isFormOfOtherWeight U s (lm p (zC p q)) l) : lg k l = 0 := by
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  obtain ⟨a, β, n, b⟩ := w
  have : lg k (Set.indicator O l) = 0 := by_contra fun z => by
    obtain ⟨_, rfl, e⟩ := mv O cr k rfl β _ (Ho_indicator_and_eq_zero_of_restrict a cr.1 le).1 ((hasGeneralizedWeight_indicator_iff h o cr.1 le a).2 b) z
    exact n (by simpa using e)
  rw [lg_indicator₂ hk cr.1] at this
  exact (Ho_indicator_and_eq_zero_of_restrict (log_form_isForm hk o a) cr.1 le).2 fun y m => (Set.indicator_of_mem m _).symm.trans (congrFun this y)
include k1
theorem log_log_form_eq_zero (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U l) : lg k (lg k l) = 0 := by
  obtain ⟨_, x, _, sf, -⟩ := exists_surface_generators_dual_basis Y o
  refine lg_eq_zero_of_isFormOfOtherWeight h hk mv o ⟨log_form_isForm hk o a, 0, (log_unit_ne_zero_of_not_isOfFinOrder h hq nq).symm, hasGeneralizedWeight_zero_of_orthogonal_otherWeight h hq o sf (log_form_isForm hk o a) fun m w => ?_⟩
  rw [mu_log_left_eq_mu_smul_sub_log_right hk k1 o sf a w.1, lg_eq_zero_of_isFormOfOtherWeight h hk mv o w, show lm p (zC p (1 : ℤ_[p]ˣ)) = 0 from Tendsto.limUnder_eq (by simp)]
  simp [mu]
theorem exists_pow_comp_eq_add_smul_log_and_conj_pow (cr : IsOpenCharacteristicSubgroup O) (a : ℕ → ℕ) (c : Y.Q) : ∃ n : ℕ, n ≠ 0 ∧ (∀ y, (k ^ n) y * y⁻¹ ∈ O) ∧ (∃ j, ∀ (m : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → l ∘ ⇑(k ^ (p ^ j * m)) = l + ((p ^ j * m : ℕ) : ℂ_[p]) • lg k l) ∧
    (∀ (m : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → l ∘ ⇑((k ^ n) ^ m) = l + (n * m : ℂ_[p]) • lg k l) ∧ ∀ i, ∃ d ∈ O, (conj c * k ^ a i) ^ n = conj d * (k ^ n) ^ a i := by
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨j, hj⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero hk cr 2
  have un : ∀ (m : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → l ∘ ⇑(k ^ (p ^ j * m)) = l + ((p ^ j * m : ℕ) : ℂ_[p]) • lg k l := fun m l a => by
    have b := isForm_comp_of_isOpenInvariant a (continuous_coe_pow hk.1 (p ^ j)) (Ke_of_Cr cr (continuous_coe_pow hk.1 _))
    have z := (hj _ (matrixLog_ho ((formSubmodule O).add_mem b ((formSubmodule O).smul_mem (-1) a)))).2.2 (by
      rw [lg_add_smul_of_form hk cr.1 b a, log_comp_eq_of_commute ((Commute.refl k).pow_right _), (hj _ (matrixLog_ho (log_form_isForm hk cr.1 a))).2.2 (log_log_form_eq_zero h hq nq hk k1 mv cr.1 a)]; simp)
    have e : ∀ (m : ℕ) y, l ((k ^ (p ^ j * m)) y) = l y + m * (l ((k ^ p ^ j) y) - l y) := fun m => by
      induction m with
      | zero => simp
      | succ m i =>
        intro y
        have := congrFun z y
        simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
        rw [mul_add, mul_one, pow_add, MulAut.mul_apply, i]
        push_cast
        linear_combination m * this
    have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    funext y
    rw [Function.comp_apply, e, Pi.add_apply, Pi.smul_apply, tendsto_nhds_unique (((continuous_log_and_tendsto_difference_quotient hk cr.1 a).2 y).comp (tendsto_add_atTop_nat j)) (tendsto_const_nhds (x := ((p : ℂ_[p]) ^ j)⁻¹ * (l ((k ^ p ^ j) y) - l y)) |>.congr fun i => by
      rw [Function.comp_apply, pow_add p, mul_comm (p ^ i), e, pow_add]; push_cast; field_simp; ring), smul_eq_mul]
    push_cast
    field_simp
  obtain ⟨i, hi⟩ := (eventually_pow_prime_pow_apply_mul_inv_mem hk cr).exists
  have t := fun m => (exists_conj_mul_pow_eq_conj_mul_pow hi 1 m).1
  refine ⟨p ^ j * p ^ i * O.index, mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (pow_ne_zero _ hp.out.ne_zero)) O.index_ne_zero_of_finite, fun y => ?_, ⟨j, un⟩, fun m l a => ?_, fun ν => ?_⟩
  · rw [mul_comm (p ^ j), mul_assoc, pow_mul]; exact t _ y
  · rw [← pow_mul, mul_assoc, mul_assoc, un _ l a]; push_cast; simp only [mul_assoc]
  obtain ⟨-, d, d1, -⟩ := exists_conj_mul_pow_eq_conj_mul_pow (O := ⊤) (k := k ^ a ν) (fun _ => trivial) c (p ^ j * p ^ i)
  obtain ⟨-, d', d2, d3⟩ := exists_conj_mul_pow_eq_conj_mul_pow (O := O) (k := (k ^ a ν) ^ (p ^ j * p ^ i)) (by rw [← pow_mul, ← mul_assoc, mul_comm, pow_mul]; exact t _) d O.index
  exact ⟨d', (QuotientGroup.eq_one_iff _).1 (d3.trans pow_card_eq_one'), by rw [pow_mul, d1, d2, ← pow_mul, pow_right_comm]⟩
theorem lg_lg_eq_lg_lg_add_smul (w1 : W1 {k} s (lm p (zC p q))) (cr : IsOpenCharacteristicSubgroup O) (a : IsZeroExtendedHom O l) : lg k (lg s l) = lg s (lg k l) + lm p (zC p q) • lg k l := by
  obtain ⟨c, c1, c2⟩ := w1 O cr k rfl
  have := c2 l a
  rw [Finsupp.sum, Finset.sum_eq_zero fun w m => ?_, add_zero] at this
  · exact eq_add_of_sub_eq' this
  obtain _ | ⟨⟨_, rfl⟩, _ | ⟨⟨_, rfl⟩, r⟩⟩ := w
  exacts [absurd (c1 _ m) (by simp), absurd (c1 _ m) (by simp), smul_eq_zero_of_right _ (log_log_form_eq_zero h hq nq hk k1 mv cr.1 (r.rec a fun x _ i => log_form_isForm (Eq.subst (motive := HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤) (Set.mem_singleton_iff.1 x.2).symm hk) cr.1 i))]
variable {a : ℕ → ℕ} {c : Y.Q} {α : ℂ_[p]} (tn : ∀ (m : ℕ) y, Tendsto (fun i => ((conj c * k ^ a i) ^ m) y) atTop (𝓝 (((s * k * s⁻¹) ^ m) y))) (al : Tendsto (fun i => (a i : ℂ_[p])) (hyperfilter ℕ) (𝓝 α))
include tn al
theorem log_comp_pow_eq_pow_smul (cr : IsOpenCharacteristicSubgroup O) (m : ℕ) : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k (l ∘ ⇑(s ^ m)) = α ^ m • (lg k l ∘ ⇑(s ^ m)) := by
  obtain ⟨n, n0, -, -, n2, n3⟩ := exists_pow_comp_eq_add_smul_log_and_conj_pow h hq nq hk k1 mv cr a c
  choose d d1 d2 using n3
  have r1 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k (l ∘ s) = α • (lg k l ∘ s) := fun l u => funext fun y => by
    have e1 := congrFun (n2 1 _ (isForm_comp_of_isOpenInvariant u h.1 (Ke_of_Cr cr h.1))) y
    have := tendsto_nhds_unique (((u.1.tendsto _).comp (tn n (s y))).mono_left Nat.hyperfilter_le_atTop) ((((al.const_mul (n : ℂ_[p])).mul_const (lg k l (s y))).const_add (l (s y))).congr fun i => by
      rw [Function.comp_apply, d2]; exact ((congrFun (form_comp_conj u (d1 i)) _).trans (congrFun (n2 _ l u) _)).symm)
    simp only [conj_pow, pow_one, MulAut.mul_apply, inv_apply_self, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, mul_one] at this e1 ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) (by linear_combination this - e1)
  induction m with
  | zero => simp
  | succ m i => intro l u; rw [pow_succ', MulAut.coe_mul, ← Function.comp_assoc, i _ (isForm_comp_of_isOpenInvariant u h.1 (Ke_of_Cr cr h.1)), r1 l u, pow_succ, mul_smul]; rfl
theorem tendsto_inv_pow_mul_pow_sub_one_of_lg_ne_zero (w1 : W1 {k} s (lm p (zC p q))) (cr : IsOpenCharacteristicSubgroup O) (u : IsZeroExtendedHom O l) (n : lg k l ≠ 0) : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (α ^ p ^ i - 1)) atTop (𝓝 (lm p (zC p q))) := by
  obtain ⟨y, z⟩ := Function.ne_iff.1 n
  obtain ⟨n, n0, -, -, n2, -⟩ := exists_pow_comp_eq_add_smul_log_and_conj_pow h hq nq hk k1 mv cr a c
  have f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k l y = (n : ℂ_[p])⁻¹ * (l ((k ^ n) y) - l y) := fun l u => by
    have := congrFun (n2 1 l u) y
    simp only [pow_one, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, mul_one] at this
    rw [this, add_sub_cancel_left, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)]
  have v := log_form_isForm hk cr.1 u
  have t := (v.1.tendsto _).comp (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf h y)
  have := (((((continuous_log_and_tendsto_difference_quotient h cr.1 u).2 ((k ^ n) y)).sub ((continuous_log_and_tendsto_difference_quotient h cr.1 u).2 y)).const_mul (n : ℂ_[p])⁻¹).sub ((continuous_log_and_tendsto_difference_quotient h cr.1 v).2 y)).div t z
  rw [← f _ (log_form_isForm h cr.1 u), lg_lg_eq_lg_lg_add_smul h hq nq hk k1 mv w1 cr u, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ z] at this
  refine this.congr' ((t.eventually_ne z).mono fun i o => (div_eq_iff o).2 ?_)
  have e1 := (f _ (isForm_comp_of_isOpenInvariant u (continuous_coe_pow h.1 (p ^ i)) (Ke_of_Cr cr (continuous_coe_pow h.1 _)))).symm.trans (congrFun (log_comp_pow_eq_pow_smul h hq nq hk k1 mv tn al cr (p ^ i) l u) y)
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  linear_combination ((p : ℂ_[p]) ^ i)⁻¹ * e1 + ((p : ℂ_[p]) ^ i)⁻¹ * f l u
end ProPGrothendieck.SO.F
