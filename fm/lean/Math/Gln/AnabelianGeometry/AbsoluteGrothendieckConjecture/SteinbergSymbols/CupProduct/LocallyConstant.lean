import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.Cup
open AbsoluteGrothendieck.LocalSteinbergForms Filter Topology
noncomputable section

section zp
variable {Ω : Type} [Field Ω] {ζ : Ω} {m : ℕ}

theorem pow_mod_eq_of_pow_eq_one₃ {M : Type} [Monoid M] {z : M} (h : z ^ m = 1) (n : ℕ) : z ^ (n % m) = z ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, h, one_pow, mul_one]

theorem primitiveRoot_pow_val_add₂ [NeZero m] (h : IsPrimitiveRoot ζ m) (a b : ZMod m) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one₃ h.pow_eq_one, pow_add]

theorem pow_val_zero_zmod : ζ ^ (0 : ZMod m).val = 1 := by simp

theorem primitiveRoot_pow_val_inj [NeZero m] (h : IsPrimitiveRoot ζ m) {a b : ZMod m} (H : ζ ^ a.val = ζ ^ b.val) : a = b :=
  ZMod.val_injective m (h.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) H)

theorem exists_primitiveRoot_pow_val_eq [NeZero m] (h : IsPrimitiveRoot ζ m) {ω : Ω} (hω : ω ^ m = 1) :
    ∃ a : ZMod m, ζ ^ a.val = ω := by
  obtain ⟨i, hi, rfl⟩ := h.eq_pow_of_pow_eq_one hω
  exact ⟨(i : ZMod m), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

theorem primitiveRoot_pow_val_sum [NeZero m] (h : IsPrimitiveRoot ζ m) {ι : Type} (s : Finset ι) (f : ι → ZMod m) :
    ζ ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, ζ ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, primitiveRoot_pow_val_add₂ h, ih]

theorem exists_eq_primitiveRoot_pow_mul_of_pow_eq₂ [NeZero m] (h : IsPrimitiveRoot ζ m) {x y : Ω} (hy : y ≠ 0) (hxy : x ^ m = y ^ m) :
    ∃ a : ZMod m, x = ζ ^ a.val * y := by
  obtain ⟨a, ha⟩ := exists_primitiveRoot_pow_val_eq h (ω := x / y) (by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)])
  exact ⟨a, by rw [ha, div_mul_cancel₀ _ hy]⟩

theorem zmod_eq_of_primitiveRoot_pow_mul_eq [NeZero m] (h : IsPrimitiveRoot ζ m) {y : Ω} (hy : y ≠ 0) {a b : ZMod m}
    (H : ζ ^ a.val * y = ζ ^ b.val * y) : a = b :=
  primitiveRoot_pow_val_inj h (mul_right_cancel₀ hy H)
end zp

variable {p : ℕ} [Fact p.Prime]

theorem fixingSubgroup_apply_coe_padicAlgCl (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (σ : E.fixingSubgroup) (z : E) :
    σ.1 (z : PadicAlgCl p) = z :=
  (IntermediateField.mem_fixingSubgroup_iff E σ.1).1 σ.2 z z.2

theorem setOf_fixingSubgroup_apply_eq_mem_nhds (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (γ : PadicAlgCl p) (σ : E.fixingSubgroup) :
    {τ : E.fixingSubgroup | τ.1 γ = σ.1 γ} ∈ 𝓝 σ := by
  have hi : IsIntegral ℚ_[p] γ := Algebra.IsIntegral.isIntegral γ
  haveI := IntermediateField.adjoin.finiteDimensional hi
  have ho := (IntermediateField.adjoin ℚ_[p] {γ}).fixingSubgroup_isOpen
  have hc : Continuous fun τ : E.fixingSubgroup => σ.1⁻¹ * τ.1 :=
    continuous_const.mul continuous_subtype_val
  refine Filter.mem_of_superset ((ho.preimage hc).mem_nhds (by simp)) ?_
  intro τ hτ
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ γ
    (IntermediateField.mem_adjoin_simple_self _ γ)
  have h2 := congrArg σ.1 h1
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h2
  exact h2

theorem isLocallyConstant_of_depends_on_finite_points (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {X : Type} (f : E.fixingSubgroup → X)
    (S : Finset (PadicAlgCl p)) (h : ∀ σ τ : E.fixingSubgroup, (∀ γ ∈ S, σ.1 γ = τ.1 γ) → f σ = f τ) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hS : (⋂ γ ∈ S, {τ : E.fixingSubgroup | τ.1 γ = σ.1 γ}) ∈ 𝓝 σ :=
    (Filter.biInter_finset_mem S).2 fun γ _ => setOf_fixingSubgroup_apply_eq_mem_nhds E γ σ
  filter_upwards [hS] with τ hτ
  refine h τ σ fun γ hγ => ?_
  have := Set.mem_iInter₂.1 hτ γ hγ
  exact this
end
end AbsoluteGrothendieck.LocalSteinbergForms.Cup
