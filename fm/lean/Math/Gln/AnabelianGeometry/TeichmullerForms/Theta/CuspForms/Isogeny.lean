import Gln.AnabelianGeometry.TeichmullerForms.Theta.CuspForms.Expansion
import Gln.AnabelianGeometry.TeichmullerForms.Theta.CuspForms.GaussianLatticeShortVector

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
open Matrix Filter Topology Siegel Siegel.Theta Approximation Series
open scoped ComplexConjugate

variable {p : ℕ} [hp : Fact p.Prime] {n I : Type} [Fintype n] [Fintype I] {ψ : ℚ_[p] → ℂ}
  {L : Submodule ℤ_[p] (n ⊕ n → ℚ_[p])} {a : I → n ⊕ n → ℚ_[p]} {l m t : n ⊕ n → ℚ_[p]}
  {F : (n ⊕ n → ℚ_[p]) → ℂ}

structure IsIsotropic (L : Submodule ℤ_[p] (n ⊕ n → ℚ_[p])) (a : I → n ⊕ n → ℚ_[p]) : Prop where
  pairing_eq : ∀ x ∈ L, ∀ y ∈ L, pairing x y = 0
  splitForm_eq : ∀ x ∈ L, splitForm x = 0
  mem : ∀ i, a i ∈ L
  exists_le : ∀ x ∈ L, ∃ i, ‖x - a i‖ ≤ 1
  eq_of_le : ∀ i j, ‖a i - a j‖ ≤ 1 → i = j

def weylSum {R : Type*} [CommRing R] (ψ : ℚ_[p] → R) (a : I → n ⊕ n → ℚ_[p]) (F : (n ⊕ n → ℚ_[p]) → R)
    (z : n ⊕ n → ℚ_[p]) : R := ∑ i, weylOperator ψ (a i) F z

def weylKernel (ψ : ℚ_[p] → ℂ) (a : I → n ⊕ n → ℚ_[p]) (m : n ⊕ n → ℚ_[p]) : ℂ :=
  ∑ j, ∑ i, ψ (pairing m (a i + a j) / 2) * characteristic ψ (m + (a j - a i))

variable [DecidableEq n]

def integralDual (L : Submodule ℤ_[p] (n ⊕ n → ℚ_[p])) : Submodule ℤ_[p] (n ⊕ n → ℚ_[p]) where
  carrier := {t | ‖t‖ ≤ 1 ∧ ∀ l ∈ L, ‖pairing t l‖ ≤ 1}
  zero_mem' := by simp [pairing]
  add_mem' h h' := ⟨(integral_add_iff h'.1).2 h.1, fun l hl =>
    integral_of_eq (integral_add (h.2 l hl) (h'.2 l hl)) (pairing_add_left ..)⟩
  smul_mem' c t h := ⟨(norm_smul (c : ℚ_[p]) t).trans_le ((mul_le_of_le_one_left (norm_nonneg _) c.2).trans h.1),
    fun l hl => integral_of_eq (integral_mul c.2 (h.2 l hl)) (pairing_smul_left (c : ℚ_[p]) t l)⟩

theorem exists_dual (M : Submodule ℤ_[p] (n ⊕ n → ℚ_[p])) (_ : M.IsLattice ℚ_[p]) :
    ∃ t : n ⊕ n → n ⊕ n → ℚ_[p], ∀ m, m ∈ M ↔ ∀ i, ‖pairing m (t i)‖ ≤ 1 := by
  have b := (Module.finBasisOfFinrankEq ℤ_[p] M (Submodule.IsLattice.finrank_of_pi ℚ_[p] M)).reindex
    (Fintype.equivFin _).symm
  let B := b.extendOfIsLattice ℚ_[p]
  have hM : Submodule.span ℤ_[p] (Set.range B) = M := by
    rw [show ⇑B = M.subtype ∘ b from funext (b.extendOfIsLattice_apply ℚ_[p]), Set.range_comp,
      ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hB (i) : ∃ t, ∀ m, pairing m t = B.coord i m := by
    refine ⟨J n ℚ_[p] *ᵥ fun k => B.coord i fun j => if k = j then 1 else 0, fun m => ?_⟩
    rw [LinearMap.pi_apply_eq_sum_univ _ m]
    simp [pairing, J_mulVec, Finset.sum_add_distrib]
  choose t ht using hB
  refine ⟨t, fun m => (SetLike.ext_iff.1 hM m).symm.trans ((B.mem_span_iff_repr_mem ℤ_[p] m).trans ?_)⟩
  exact forall_congr' fun i => ht i m ▸ ⟨fun ⟨c, hc⟩ => integral_of_eq c.2 hc.symm, fun h => ⟨⟨_, h⟩, rfl⟩⟩

namespace IsIsotropic
variable (h : IsIsotropic L a) (hψ : IsUnramifiedChar ψ)
include h

omit [DecidableEq n] in
theorem card_pos : 0 < Fintype.card I := Fintype.card_pos_iff.2 (h.exists_le 0 L.zero_mem).nonempty

theorem mem_nhds : ∀ᶠ m in 𝓝 0, m ∈ L ⊔ integralDual L := by
  have (i : I) : Tendsto (fun t => ‖pairing t (a i)‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by unfold pairing; fun_prop) _ _ (by simp [pairing])
  filter_upwards [tendsto_norm_zero.eventually_le_const one_pos,
    eventually_all.2 fun i => (this i).eventually_le_const one_pos] with t ht ha
  refine Submodule.mem_sup_right ⟨ht, fun l hl => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_le l hl
  exact (integral_congr (pairing_sub_right t l _ ▸ integral_pairing ht hi)).2 (ha i)

theorem isLattice : (L ⊔ integralDual L).IsLattice ℚ_[p] where
  fg := by
    let B := Pi.basisFun ℚ_[p] (n ⊕ n)
    have hT (t) (ht : ‖t‖ ≤ 1) : t ∈ Submodule.span ℤ_[p] (Set.range B) :=
      (B.mem_span_iff_repr_mem ℤ_[p] t).2 fun i => ⟨⟨_, (norm_le_pi_norm t i).trans ht⟩, rfl⟩
    refine ((Submodule.fg_span (Set.finite_range a)).sup (Submodule.fg_span (Set.finite_range B))).of_le
      (sup_le (fun l hl => ?_) fun t ht => Submodule.mem_sup_right (hT t ht.1))
    obtain ⟨i, hi⟩ := h.exists_le l hl
    exact Submodule.mem_sup.2 ⟨a i, Submodule.subset_span ⟨i, rfl⟩, _, hT _ hi, add_sub_cancel ..⟩
  span_eq_top := Submodule.eq_top_of_nonempty_interior' _
    ⟨0, mem_interior_iff_mem_nhds.2 (mem_of_superset h.mem_nhds Submodule.subset_span)⟩

include hψ

theorem expands {P : Frequencies p n} (hP : P.Expands ψ F (characteristic ψ)) :
    P.Expands ψ (weylSum ψ a F) (weylKernel ψ a) := fun y z => by
  simp only [weylKernel, Finset.sum_mul, Finset.mul_sum]
  rw [weylSum, weylSum, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine hasSum_sum fun j _ => hasSum_sum fun i _ => ?_
  rw [weylOperator, weylOperator, map_mul, mul_mul_mul_comm, conj_char hψ]
  refine ((hP _ _).mul_left _).congr_fun fun w => ?_
  rw [← mul_assoc (ψ _ * ψ _), mul_left_comm (ψ _ * ψ _), mul_left_comm (ψ _ * ψ _), mul_assoc (ψ _),
    mul_left_comm (ψ _)]
  simp only [← hψ.map_add, pairing_add_left, pairing_add_right, pairing_sub_left,
    h.pairing_eq _ (h.mem i) _ (h.mem j), pairing_swap y (a _), pairing_swap z (a _)]
  congr 4 <;> ring

theorem weylKernel_add (hl : l ∈ L) (ht : ‖t‖ ≤ 1) :
    weylKernel ψ a (t + l) = ψ ((pairing t l + splitForm t) / 2) * ∑ j, ψ (pairing t (a j)) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  obtain ⟨i, hi⟩ := h.exists_le _ (add_mem hl (h.mem j))
  simp only [add_assoc, ← add_sub_assoc l]
  rw [Fintype.sum_eq_single i fun k hk => mul_eq_zero_of_right _ <| ite_eq_right fun H =>
    hk (h.eq_of_le _ _ (Half.norm_sub_le_of_both ((integral_add_iff ht).1 (by rwa [add_comm])) hi)),
    characteristic_add hψ _ hi, characteristic, ite_eq_left ht,
    h.splitForm_eq _ (sub_mem (add_mem hl (h.mem j)) (h.mem i))]
  simp only [← hψ.map_add, pairing_add_left, pairing_add_right, pairing_sub_right,
    h.pairing_eq _ hl _ (h.mem _)]
  ring_nf

theorem weylKernel_of_mem (hl : l ∈ L) (ht : t ∈ integralDual L) :
    weylKernel ψ a (l + t) = ψ ((pairing t l + splitForm t) / 2) * Fintype.card I := by
  simp [add_comm l, h.weylKernel_add hψ hl ht.1, hψ.eq_one_iff.2 (ht.2 _ (h.mem _))]

theorem mem_of_weylKernel (hm : weylKernel ψ a m ≠ 0) : m ∈ L ⊔ integralDual L := by
  obtain ⟨t, ht, l, hl, rfl⟩ : ∃ t, ‖t‖ ≤ 1 ∧ ∃ l ∈ L, m = t + l := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact ⟨_, (ite_ne_right_iff.1 (right_ne_zero_of_mul hi)).1, _, sub_mem (h.mem i) (h.mem j), by abel⟩
  refine add_mem (Submodule.mem_sup_right ⟨ht, fun x hx => ?_⟩) (Submodule.mem_sup_left hl)
  rw [h.weylKernel_add hψ hl ht] at hm
  choose σ hσ using fun j => h.exists_le _ (add_mem hx (h.mem j))
  rw [← hψ.eq_one_iff, ← mul_eq_right₀ (right_ne_zero_of_mul hm), Finset.mul_sum]
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 fun i j hij => h.eq_of_le _ _ <|
    (integral_add_iff (hσ j)).1 (by convert hσ i using 2; rw [hij]; abel)) _ _ fun j => ?_
  rw [← hψ.map_add, ← pairing_add_right]
  exact hψ.eq_of_sub (pairing_sub_right t _ _ ▸ integral_pairing ht (hσ j))

theorem norm_weylKernel (hm : m ∈ L ⊔ integralDual L) : ‖weylKernel ψ a m‖ = Fintype.card I := by
  obtain ⟨l, hl, t, ht, rfl⟩ := Submodule.mem_sup.1 hm
  simp [h.weylKernel_of_mem hψ hl ht, norm_char hψ]

theorem weylKernel_periodic {v} (hm : m ∈ L ⊔ integralDual L) (hv : v ∈ L ⊔ integralDual L) :
    weylKernel ψ a (m + (v + v)) = weylKernel ψ a m := by
  obtain ⟨l, hl, t, ht, rfl⟩ := Submodule.mem_sup.1 hm
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.1 hv
  have H := add_mem ht (add_mem hs hs)
  rw [add_add_add_comm k, add_add_add_comm l, h.weylKernel_of_mem hψ hl ht,
    h.weylKernel_of_mem hψ (add_mem hl (add_mem hk hk)) H]
  refine congrArg (· * _) (hψ.eq_of_sub (integral_of_eq (integral_add (integral_add (H.2 k hk) (hs.2 l hl))
    (integral_sum fun i => integral_add (integral_apply_mul H.1 hs.1 (.inl i) (.inr i))
      (integral_apply_mul hs.1 ht.1 (.inl i) (.inr i)))) ?_))
  simp only [pairing, splitForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div,
    Pi.add_apply]
  exact Fintype.sum_congr _ _ fun i => by ring

omit hψ in
theorem exists_weylSum_mul_ne_zero (hF : IsThetaNull ψ F) (h0 : F ≠ 0) (t) :
    ∃ z, weylSum ψ a F (z + t) * weylSum ψ a F z ≠ 0 := by
  by_contra! H
  have hψ := hF.isUnramifiedChar
  obtain ⟨P, hP⟩ := exists_expands hF h0
  obtain ⟨w, hw⟩ := P.denseRange_padic.mem_nhds
    (((continuous_sub_right t).tendsto' t 0 (sub_self t)).eventually h.mem_nhds)
  refine ((h.expands hψ hP).coeff_le hψ (fun z => norm_le_zero_iff.2 (H z)) w).not_gt ?_
  rw [h.norm_weylKernel hψ hw]
  positivity [P.scale_pos, h.card_pos]

end IsIsotropic

omit [DecidableEq n] in
theorem Frequencies.exists_shortest [Nonempty n] (P : Frequencies p n) {M : Set (n ⊕ n → ℚ_[p])}
    (hM : M ∈ 𝓝 0) (hs : Summable fun w : P.padic ⁻¹' M => Real.exp (-‖P.real w‖ ^ 2)) :
    ∃ v, P.padic v ∉ M ∧ P.padic (p • v) ∈ M ∧ 0 < ‖P.real (p • v)‖ ∧
      ∀ w ≠ 0, P.padic w ∈ M → ‖P.real (p • v)‖ ≤ ‖P.real w‖ := by
  have := Module.punctured_nhds_neBot ℚ_[p] (n ⊕ n → ℚ_[p]) 0
  obtain ⟨_, ⟨⟨w, rfl⟩, h0 : P.padic w ≠ 0⟩, hw⟩ :=
    (Dense.sdiff_singleton P.denseRange_padic 0).inter_nhds_nonempty hM
  obtain ⟨⟨v, hv⟩, h0 : v ≠ 0, H⟩ := (Real.tendsto_exp_comp_nhds_zero.1
    hs.tendsto_cofinite_zero).exists_within_forall_ge (s := {w | w.1 ≠ 0}) ⟨⟨w, hw⟩, ne_zero_of_map h0⟩
  have H (w) (h0 : w ≠ 0) (hw : P.padic w ∈ M) : ‖P.real v‖ ≤ ‖P.real w‖ := by
    simpa [sq_le_sq] using H ⟨w, hw⟩ h0
  have pos {w} (h : w ≠ 0) : 0 < ‖P.real w‖ := norm_pos_iff.2 ((map_ne_zero_iff _ P.injective_real).2 h)
  obtain ⟨v, rfl⟩ : ∃ w, p • w = v :=
    ⟨fun i => ⟨_, inv_mem_awayInt (pow_one p).symm⟩ * v i, by ext; simp [hp.out.ne_zero]⟩
  refine ⟨v, fun h => (H v (right_ne_zero_of_smul h0) h).not_gt ?_, hv, pos h0, H⟩
  rw [map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
  exact lt_mul_of_one_lt_left (pos (right_ne_zero_of_smul h0)) (mod_cast hp.out.one_lt)

variable (p) in
theorem exists_le_norm_sub_one : ∃ η > (0 : ℝ), ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 → η ≤ ‖ζ - 1‖ := by
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 <| ContinuousAt.eventually_ne
    (g := fun ζ : ℂ => ∑ i ∈ .range p, ζ ^ i) (x := 1) (y := 0) (by fun_prop) (by simp [hp.out.ne_zero])
  exact ⟨η, hη, fun ζ h h1 => not_lt.1 fun hlt => H (y := ζ) (by rwa [dist_eq_norm]) (by simp [geom_sum_eq h1, h])⟩

variable (p n) in
theorem exists_prod_weylSum_le [Nonempty n] (J : Type) [Fintype J] : ∃ C ≥ 0,
    ∀ (I : Type) [Fintype I] L (a : I → n ⊕ n → ℚ_[p]), IsIsotropic L a → ∃ t : n ⊕ n → n ⊕ n → ℚ_[p],
      ∀ ψ F (B : ℝ), IsThetaNull ψ F → (∀ y, ‖F y‖ ≤ B) → ∀ x : J → n ⊕ n → ℚ_[p],
        (∀ i, ∃ j j', x j' = x j + t i) →
          ‖∏ j, weylSum ψ a F (x j)‖ ^ 2 ≤ C * (B ^ 2 * Fintype.card I) ^ Fintype.card J := by
  obtain ⟨η, hη, hroot⟩ := exists_le_norm_sub_one p
  obtain ⟨C, hC, H⟩ := exists_prod_gaussianSum_le (EuclideanSpace ℝ (n ⊕ n)) J (half_pos hη)
  refine ⟨C, hC, fun I _ L a h => ?_⟩
  obtain ⟨t, ht⟩ := exists_dual _ h.isLattice
  refine ⟨fun i => (2 * p : ℚ_[p])⁻¹ • t i, fun ψ F B hF hB x hx => ?_⟩
  obtain rfl | h0 := eq_or_ne F 0
  · have := (hx (Classical.arbitrary _)).nonempty
    exact le_of_eq_of_le (b := 0) (by simp [weylSum, weylOperator]) (by positivity)
  have hψ := hF.isUnramifiedChar
  obtain ⟨P, hP⟩ := exists_expands hF h0
  have hc : P.scale ≤ B ^ 2 := by
    simpa [characteristic, norm_char hψ, sq] using
      hP.coeff_le (t := 0) hψ (fun z => norm_mul_le_of_le (hB _) (hB z)) 0
  let Λ := (L ⊔ integralDual L).toAddSubgroup.comap P.padic
  let g (z) (w : Λ) := P.coeff w * (weylKernel ψ a (P.padic w) * ψ (pairing (P.padic w) z))
  have hg (z w) : ‖g z w‖ = P.scale * Fintype.card I := by
    simp [g, P.norm_coeff, norm_char hψ, h.norm_weylKernel (m := P.padic w) hψ w.2]
  have hs (z) : HasSum (fun w => g z w * Real.exp (-‖P.real w‖ ^ 2))
      (weylSum ψ a F z * conj (weylSum ψ a F z)) := by
    have := h.expands hψ hP z z
    simp only [sub_self, pairing_self, sub_zero, pairing_add_right, add_self_div_two] at this
    exact (hasSum_subtype_iff_of_support_subset (s := (Λ : Set _)) fun w hw => h.mem_of_weylKernel hψ
      (left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hw)))).2 this
  have hsum := (hs 0).summable.norm
  simp only [norm_mul, hg, Complex.norm_of_nonneg (Real.exp_nonneg _)] at hsum
  rw [summable_mul_left_iff (by positivity [P.scale_pos, h.card_pos])] at hsum
  obtain ⟨v, hv, hpv, hpos, hmin⟩ := P.exists_shortest h.mem_nhds hsum
  obtain ⟨j, hj⟩ : ∃ j, η / 2 ≤ ‖ψ (2 * pairing (P.padic (p • v)) (x j)) - 1‖ := by
    obtain ⟨i, hi⟩ := not_forall.1 ((ht _).not.1 hv)
    obtain ⟨j, j', hj⟩ := hx i
    have e (z) : pairing (P.padic (p • v)) z = p * pairing (P.padic v) z := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], pairing_smul_left]
    by_contra! hlt
    refine (hroot _ (by rw [← hψ.map_natCast_mul, ← e, hψ.eq_one_iff]; exact (ht _).1 hpv i)
      (hψ.eq_one_iff.not.2 hi)).not_gt ?_
    convert (norm_sub_le _ _).trans_lt ((add_lt_add (hlt j') (hlt j)).trans_eq (add_halves η)) using 1
    rw [sub_sub_sub_cancel_right, hj, pairing_add_right, mul_add, hψ.map_add, ← mul_sub_one, norm_mul,
      norm_char hψ, one_mul, e, pairing_smul_right, ← mul_assoc, mul_inv_cancel_left₀ (NeZero.ne _)]
  have h2 : ‖P.real (p • v + p • v)‖ = 2 * ‖P.real (p • v)‖ := by
    rw [map_add, ← two_smul ℝ, norm_smul, Real.norm_two]
  refine le_of_eq_of_le ?_ (H Λ (P.real.comp Λ.subtype) ⟨p • v + p • v, Λ.add_mem hpv hpv⟩
    ((mul_pos two_pos hpos).trans_eq h2.symm)
    (fun w hw => h2.trans_le (mul_le_mul_of_nonneg_left (hmin w (by simpa) w.2) zero_le_two))
    _ (fun j => g (x j)) j _ (fun j w => by grw [hg, hc]) hj fun w => ?_)
  · rw [norm_prod, ← Finset.prod_pow]
    exact Fintype.prod_congr _ _ fun j => .trans (by simp [sq]) (congrArg norm (hs (x j)).tsum_eq).symm
  · simp only [g, AddSubgroup.coe_add, P.coeff_add, map_add, h.weylKernel_periodic (m := P.padic w) hψ w.2 hpv,
      pairing_add_left, two_mul, hψ.map_add]
    ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
