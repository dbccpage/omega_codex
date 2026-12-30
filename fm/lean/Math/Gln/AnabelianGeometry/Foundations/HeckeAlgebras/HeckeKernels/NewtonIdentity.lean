import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.CosetConvolution
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.LocalPowerSeries
noncomputable section
open Classical PowerSeries Finset
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {H Om : Type} [Group H] [Field Om] {J : Subgroup H} {w w' W : H → Om}

theorem finite_coset_support_convolution (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (h' : {c : H ⧸ J | w' c.out ≠ 0}.Finite)
    (hw : ∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y) (hw' : ∀ y, ∀ h ∈ J, w' (h * y) = w' y ∧ w' (y * h) = w' y) :
    {m : H ⧸ J | ∃ c, w c * w' (c⁻¹ * m.out) ≠ 0}.Finite := by
  refine (h.image2 (fun a b : H ⧸ J => ((a.out * b.out : H) : H ⧸ J)) h').subset fun m ⟨c, e⟩ => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul J c
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul J ((c * a)⁻¹ * m.out)
  refine ⟨c, ?_, ((c * a)⁻¹ * m.out : H), ?_, ?_⟩
  · show w _ ≠ 0
    rw [ha, (hw _ _ a.2).2]; exact left_ne_zero_of_mul e
  · show w' _ ≠ 0
    rw [hb, (hw' _ _ b.2).2, mul_inv_rev, mul_assoc, (hw' _ _ (inv_mem a.2)).1]; exact right_ne_zero_of_mul e
  · simp only [ha, hb]
    rw [← mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ b.2, QuotientGroup.out_eq']

variable (s : H →* H) (ss : ∀ a, s (s a) = a) (sJ : ∀ a, s a ∈ J ↔ a ∈ J)
include ss sJ

theorem finsum_coset_out_reindex (F : H → Om) (hF : ∀ g, ∀ h ∈ J, F (g * h) = F g) : ∑ᶠ c : H ⧸ J, F (s c.out) = ∑ᶠ c : H ⧸ J, F c.out :=
  finsum_coset_out_equiv F hF ⟨s, s, ss, ss⟩ fun a b => by simp only [Equiv.coe_fn_mk, ← map_inv, ← map_mul, sJ]

theorem finite_coset_support_reindex (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (hw : ∀ g, ∀ h ∈ J, w (g * h) = w g) : {c : H ⧸ J | w (s c.out) ≠ 0}.Finite := by
  refine (h.image fun a : H ⧸ J => ((s a.out : H) : H ⧸ J)).subset fun m e => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul J (s m.out)
  refine ⟨(s m.out : H), ?_, ?_⟩
  · show w _ ≠ 0
    rw [ha, hw _ _ a.2]; exact e
  · simp only [ha, map_mul, ss]
    rw [QuotientGroup.mk_mul_of_mem _ ((sJ _).2 a.2), QuotientGroup.out_eq']

theorem finsum_coset_convolution_comm (sd : ∀ w : H → Om, (∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y) → ∀ a, w (s a) = w a⁻¹)
    (h : {c : H ⧸ J | w c.out ≠ 0}.Finite) (h' : {c : H ⧸ J | w' c.out ≠ 0}.Finite)
    (hw : ∀ y, ∀ h ∈ J, w (h * y) = w y ∧ w (y * h) = w y) (hw' : ∀ y, ∀ h ∈ J, w' (h * y) = w' y ∧ w' (y * h) = w' y)
    (hW : ∀ g, ∀ h ∈ J, W (g * h) = W g) :
    ∑ᶠ c : H ⧸ J, w c.out * ∑ᶠ d : H ⧸ J, w' d.out * W (c.out * d.out) = ∑ᶠ c : H ⧸ J, w' c.out * ∑ᶠ d : H ⧸ J, w d.out * W (c.out * d.out) := by
  have a := weightedTranslationOperator_comp_eq_convolution h h' (fun y x e => (hw' y x e).2) hW 1 (finite_coset_support_convolution h h' hw hw')
  have b := weightedTranslationOperator_comp_eq_convolution h' h (fun y x e => (hw y x e).2) hW 1 (finite_coset_support_convolution h' h hw' hw)
  simp only [weightedTranslationOperator_apply _ h, weightedTranslationOperator_apply _ h', one_mul, MonoidHom.id_apply] at a b
  rw [a, b]
  refine finsum_congr fun m => congrArg (· * _) ?_
  generalize m.out = m
  have e := sd (fun m => ∑ᶠ c : H ⧸ J, w' c.out * w (c.out⁻¹ * m)) (fun y x hx => ⟨?_, ?_⟩) m⁻¹
  · simp only [inv_inv] at e
    rw [← e, ← finsum_coset_out_mul_left (fun c => w c * w' (c⁻¹ * m)) _ m, ← finsum_coset_out_reindex s ss sJ (fun c => w (m * c) * w' ((m * c)⁻¹ * m))]
    · refine finsum_congr fun c => ?_
      rw [mul_comm, mul_inv_rev, inv_mul_cancel_right, ← sd w' hw', ss, ← map_inv s m |>.symm, ← mul_inv_rev, ← sd w hw, map_mul, ss]
    · intro g x hx
      rw [← mul_assoc, (hw _ _ hx).2, mul_inv_rev, mul_assoc x⁻¹, (hw' _ _ (inv_mem hx)).1]
    · intro g x hx
      rw [(hw _ _ hx).2, mul_inv_rev, mul_assoc x⁻¹, (hw' _ _ (inv_mem hx)).1]
  · have := finsum_weight_mul_left_of_mem (W := fun c => w (c⁻¹ * y)) hw' (fun g x hx => by rw [mul_inv_rev, mul_assoc, (hw _ _ (inv_mem hx)).1]) _ (inv_mem hx)
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
  · simp only [← mul_assoc, (hw _ _ hx).2]

omit ss sJ in
theorem newton_identity_powerSeriesEulerOperator (A : Multiset Om) : mk (FunctionFieldLFunctionRoots.hC A) * mk (fun n => if n = 0 then 0 else (A.map (· ^ n)).sum) = PowerSeriesEulerOperator (mk (FunctionFieldLFunctionRoots.hC A)) := by
  rw [B2.completeHomogeneous_generating_eq_prod]
  induction A using Multiset.induction_on with
  | empty => ext n; simp +contextual [PowerSeriesEulerOperator, coeff_one]
  | cons a A ih =>
    have e : (mk fun n => a ^ n) * mk (fun n => if n = 0 then 0 else a ^ n) = PowerSeriesEulerOperator (mk fun n => a ^ n) := by
      ext n
      simp only [PowerSeriesEulerOperator, coeff_mk, coeff_mul]
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.antidiagonal_succ', sum_cons, sum_map, sum_congr rfl (g := fun _ => a ^ (n + 1))]
        · simp
        · intro p hp
          rw [← mem_antidiagonal.1 hp]; simp [pow_add, mul_assoc]
    rw [Multiset.map_cons, Multiset.prod_cons, powerSeriesEulerOperator_mul, ← ih, ← e,
      show mk (fun n => if n = 0 then 0 else ((a ::ₘ A).map (· ^ n)).sum) = mk (fun n => if n = 0 then 0 else a ^ n) + mk (fun n => if n = 0 then 0 else (A.map (· ^ n)).sum) by
        ext n; simp only [map_add, coeff_mk]; split_ifs <;> simp]
    ring
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
