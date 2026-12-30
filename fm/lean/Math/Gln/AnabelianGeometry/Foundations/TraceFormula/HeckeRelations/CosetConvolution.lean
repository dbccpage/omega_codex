import Mathlib
noncomputable section
open Classical PowerSeries Finset
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
section
variable {Om M : Type} [Field Om] [AddCommGroup M] [Module Om M]

theorem eq_zero_of_antidiagonal_sum_eq_zero (a : ℕ → Module.End Om M) (h0 : Function.Injective (a 0)) (u : ℕ → M)
    (h : ∀ n, ∑ p ∈ antidiagonal n, a p.1 (u p.2) = 0) (n : ℕ) : u n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := h n
    rw [sum_eq_single_of_mem (0, n) (by simp)] at this
    · exact h0 (this.trans (map_zero _).symm)
    · rintro ⟨i, j⟩ h1 h2
      rw [HasAntidiagonal.mem_antidiagonal] at h1
      rw [ih j, map_zero]
      by_contra e
      exact h2 (Prod.ext (by simp at *; omega) (by simp at *; omega))

def PowerSeriesEulerOperator {R : Type} [Ring R] (f : R⟦X⟧) : R⟦X⟧ := mk fun n => n • coeff n f

theorem powerSeriesEulerOperator_mul {R : Type} [Ring R] (f g : R⟦X⟧) : PowerSeriesEulerOperator (f * g) = PowerSeriesEulerOperator f * g + f * PowerSeriesEulerOperator g := by
  ext n
  simp only [PowerSeriesEulerOperator, coeff_mk, map_add, coeff_mul, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, add_smul, smul_mul_assoc, mul_smul_comm]

theorem coeff_mul_apply_end (f g : (Module.End Om M)⟦X⟧) (n : ℕ) (v : M) :
    coeff n (f * g) v = ∑ p ∈ antidiagonal n, coeff p.1 f (coeff p.2 g v) := by
  simp [coeff_mul]

theorem sum_antidiagonal_eq_nsmul_of_inverse_series (e z f : ℕ → Module.End Om M) (h0 : Function.Injective (e 0)) (Q : M → Prop) (v : M) (hv : Q v) (hf : ∀ n, Q (f n v))
    (h1 : ∀ n w, Q w → ∑ p ∈ antidiagonal n, e p.1 (z p.2 w) = if n = 0 then w else 0)
    (h2 : ∀ n, f n v = -∑ p ∈ antidiagonal n, p.1 • e p.1 (z p.2 v)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, z p.1 (f p.2 v) = n • z n v := by
  have key : mk e * (mk z * mk f - PowerSeriesEulerOperator (mk z)) = (mk e * mk z - 1) * mk f + (mk f + PowerSeriesEulerOperator (mk e) * mk z) - PowerSeriesEulerOperator (mk e * mk z) := by
    rw [powerSeriesEulerOperator_mul]; noncomm_ring
  have h3 : ∀ n w, Q w → coeff n (mk e * mk z) w = if n = 0 then w else 0 := fun n w hw => by
    simpa only [coeff_mul_apply_end, coeff_mk] using h1 n w hw
  have := eq_zero_of_antidiagonal_sum_eq_zero e h0 (fun n => coeff n (mk z * mk f - PowerSeriesEulerOperator (mk z)) v) (fun n => ?_) n
  · simpa [coeff_mul_apply_end, PowerSeriesEulerOperator, sub_eq_zero] using this
  · have h := coeff_mul_apply_end (mk e) (mk z * mk f - PowerSeriesEulerOperator (mk z)) n v
    simp only [coeff_mk] at h
    rw [← h, key, map_sub, map_add, map_add]
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [coeff_mul_apply_end, coeff_mul_apply_end, sum_eq_zero]
    · simp only [PowerSeriesEulerOperator, coeff_mk, LinearMap.smul_apply, h3 n v hv, h2 n]
      split_ifs with e <;> simp [e]
    · intro p _
      rw [map_sub, LinearMap.sub_apply, coeff_mk, h3 _ _ (hf _), coeff_one]
      split_ifs <;> simp

theorem powerSeries_mk_mul_comm {R : Type} [Ring R] (a b : ℕ → R) (h : ∀ i j, Commute (a i) (b j)) : mk a * mk b = mk b * mk a := by
  ext n
  simp only [coeff_mul, coeff_mk]
  rw [← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ => h _ _

theorem logDeriv_coeff_mul_eq_add (z f z' f' : ℕ → Module.End Om M) (h0 : Function.Injective (z 0)) (h0' : Function.Injective (z' 0))
    (c1 : ∀ i j, Commute (z i) (z' j)) (v : M) (u : ℕ → M)
    (h1 : ∀ n, ∑ p ∈ antidiagonal n, z p.1 (f p.2 v) = n • z n v) (h2 : ∀ n, ∑ p ∈ antidiagonal n, z' p.1 (f' p.2 v) = n • z' n v)
    (h3 : ∀ n, ∑ p ∈ antidiagonal n, coeff p.1 (mk z * mk z') (u p.2) = n • coeff n (mk z * mk z') v) (n : ℕ) :
    u n = f n v + f' n v := by
  have key : mk z * mk z' * (mk f + mk f') - PowerSeriesEulerOperator (mk z * mk z') =
      mk z' * (mk z * mk f - PowerSeriesEulerOperator (mk z)) + mk z * (mk z' * mk f' - PowerSeriesEulerOperator (mk z')) := by
    have e1 := powerSeries_mk_mul_comm z z' c1
    have e2 : PowerSeriesEulerOperator (mk z) * mk z' = mk z' * PowerSeriesEulerOperator (mk z) := powerSeries_mk_mul_comm _ z' fun i j => by
      rw [coeff_mk]; exact (c1 i j).smul_left i
    rw [powerSeriesEulerOperator_mul, e2, mul_add]
    nth_rewrite 1 [e1]
    noncomm_ring
  refine sub_eq_zero.1 (eq_zero_of_antidiagonal_sum_eq_zero (fun n => coeff n (mk z * mk z')) ?_ (fun n => u n - (f n v + f' n v)) (fun n => ?_) n)
  · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_mk]
    exact h0.comp h0'
  · have := congrArg (fun s : (Module.End Om M)⟦X⟧ => coeff n s v) key
    simp only [map_add, LinearMap.add_apply, coeff_mul_apply_end (mk z') (_ - _), coeff_mul_apply_end (mk z) (_ - _)] at this
    rw [sum_eq_zero, sum_eq_zero, map_sub, LinearMap.sub_apply, coeff_mul_apply_end, add_zero, sub_eq_zero] at this
    · simp only [map_sub, sum_sub_distrib, h3]
      rw [sub_eq_zero]
      simpa only [PowerSeriesEulerOperator, coeff_mk, map_add, LinearMap.add_apply, LinearMap.smul_apply] using this.symm
    all_goals
      intro p _
      simp [coeff_mul_apply_end, PowerSeriesEulerOperator, h1, h2]
end
variable {G H Om : Type} [Group G] [Group H] [Field Om] {J : Subgroup H}

theorem finsum_coset_out_equiv (F : H → Om) (hF : ∀ g, ∀ h ∈ J, F (g * h) = F g) (e : H ≃ H) (he : ∀ a b, a⁻¹ * b ∈ J ↔ (e a)⁻¹ * e b ∈ J) :
    ∑ᶠ c : H ⧸ J, F (e c.out) = ∑ᶠ c : H ⧸ J, F c.out := by
  let E : H ⧸ J ≃ H ⧸ J := Quotient.congr e fun a b => by simpa only [QuotientGroup.leftRel_apply] using he a b
  rw [← finsum_comp_equiv E (f := fun c => F c.out)]
  refine finsum_congr fun c => ?_
  have : E c = (e c.out : H) := by conv_lhs => rw [← c.out_eq]
                                   rfl
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J (e c.out)
  rw [this, e, hF _ _ h.2]

theorem finsum_coset_out_mul_left (F : H → Om) (hF : ∀ g, ∀ h ∈ J, F (g * h) = F g) (x : H) : ∑ᶠ c : H ⧸ J, F (x * c.out) = ∑ᶠ c : H ⧸ J, F c.out :=
  finsum_coset_out_equiv F hF (Equiv.mulLeft x) fun a b => by simp [mul_assoc]

def WeightedTranslationOperator (i : H →* G) (J : Subgroup H) (w : H → Om) : Module.End Om (G → Om) :=
  ∑ᶠ c : H ⧸ J, w c.out • LinearMap.funLeft Om Om fun g => g * i c.out

theorem weightedTranslationOperator_eq_sum (i : H →* G) {w : H → Om} (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) :
    WeightedTranslationOperator i J w = ∑ c ∈ h.toFinset, w c.out • LinearMap.funLeft Om Om fun g => g * i c.out :=
  finsum_eq_sum_of_support_subset _ fun c hc => by
    simp only [Set.Finite.coe_toFinset]
    intro e; apply hc; simp [e]

theorem weightedTranslationOperator_apply (i : H →* G) {w : H → Om} (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (f : G → Om) (g : G) :
    WeightedTranslationOperator i J w f g = ∑ᶠ c : H ⧸ J, w c.out * f (g * i c.out) := by
  rw [weightedTranslationOperator_eq_sum i h, finsum_eq_sum_of_support_subset (s := h.toFinset)]
  · simp
  · intro c hc
    simp only [Set.Finite.coe_toFinset]
    intro e; apply hc; simp [e]

theorem weightedTranslationOperator_commute {H' : Type} [Group H'] {J' : Subgroup H'} (i : H →* G) (i' : H' →* G) (hi : ∀ a b, Commute (i a) (i' b)) {w : H → Om} {w' : H' → Om}
    (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (h' : {c : H' ⧸ J' | w' c.out ≠ 0}.Finite) : Commute (WeightedTranslationOperator i J w) (WeightedTranslationOperator i' J' w') := by
  rw [weightedTranslationOperator_eq_sum i h, weightedTranslationOperator_eq_sum i' h']
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => Commute.smul_left (Commute.smul_right ?_ _) _
  refine LinearMap.ext fun f => funext fun g => ?_
  show f (g * _ * _) = f (g * _ * _)
  rw [mul_assoc, mul_assoc, hi]

theorem weightedTranslationOperator_injective (i : H →* G) {w : H → Om} (h : ∀ c, w c = if c ∈ J then 1 else 0) : Function.Injective (WeightedTranslationOperator i J w) := by
  have e : ∀ c : H ⧸ J, c.out ∈ J ↔ c = (1 : H) := fun c => by
    conv_rhs => rw [← c.out_eq]
    exact ((QuotientGroup.eq (a := c.out)).trans (by simp)).symm
  rw [WeightedTranslationOperator, finsum_eq_single _ ((1 : H) : H ⧸ J), h, if_pos ((e _).2 rfl), one_smul]
  · exact LinearMap.funLeft_injective_of_surjective _ _ _ (mul_right_surjective _)
  · intro c hc
    rw [h, if_neg (mt (e c).1 hc), zero_smul]

theorem finsum_weight_mul_left_of_mem {w W : H → Om} (hw : ∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y) (hW : ∀ g, ∀ h ∈ J, W (g * h) = W g) (h : H) (hh : h ∈ J) :
    ∑ᶠ c : H ⧸ J, w c.out * W (h * c.out) = ∑ᶠ c : H ⧸ J, w c.out * W c.out := by
  rw [← finsum_coset_out_mul_left (fun c => w c * W c) (fun g a b => by rw [(hw g a b).2, hW g a b]) h]
  simp only [(hw _ h hh).1]

theorem weightedTranslationOperator_comp_eq_convolution {w w' W : H → Om} (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (h' : {c : H ⧸ J | w' c.out ≠ 0}.Finite)
    (hw : ∀ y, ∀ h ∈ J, w' (y * h) = w' y) (hW : ∀ g, ∀ h ∈ J, W (g * h) = W g) (g : H)
    (h2 : {m : H ⧸ J | ∃ c, w c * w' (c⁻¹ * m.out) ≠ 0}.Finite) :
    WeightedTranslationOperator (MonoidHom.id H) J w (WeightedTranslationOperator (MonoidHom.id H) J w' W) g = ∑ᶠ m : H ⧸ J, (∑ᶠ c : H ⧸ J, w c.out * w' (c.out⁻¹ * m.out)) * W (g * m.out) := by
  have e : ∀ F : H ⧸ J → Om, ∑ᶠ c : H ⧸ J, w c.out * F c = ∑ c ∈ h.toFinset, w c.out * F c := fun F =>
    finsum_eq_sum_of_support_subset _ fun c hc => by
      simp only [Set.Finite.coe_toFinset]
      intro e; apply hc; simp [e]
  simp only [weightedTranslationOperator_apply _ h, weightedTranslationOperator_apply _ h', e, sum_mul]
  rw [finsum_sum_comm _ _ fun c _ => h2.subset fun m hm => ⟨_, left_ne_zero_of_mul hm⟩]
  refine sum_congr rfl fun c _ => ?_
  rw [← finsum_coset_out_mul_left (fun m => w c.out * w' (c.out⁻¹ * m) * W (g * m)) (fun a b d => by simp only [← mul_assoc, hw _ b d, hW _ b d]) c.out, mul_finsum]
  simp [mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
