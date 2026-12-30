import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProduct.KummerCharacter
namespace AbsoluteGrothendieck.LocalSteinbergForms.Cup
open AbsoluteGrothendieck.LocalSteinbergForms Filter Topology Polynomial
noncomputable section

theorem prod_zmod_val_eq_prod_range {m : ℕ} [NeZero m] {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∏ i : ZMod m, f i.val = ∏ j ∈ Finset.range m, f j := by
  refine Finset.prod_nbij' (fun i => i.val) (fun j => (j : ZMod m)) (fun i _ => ?_) (fun j _ => ?_)
    (fun i _ => ?_) (fun j hj => ?_) (fun i _ => rfl)
  · exact Finset.mem_range.2 (ZMod.val_lt i)
  · exact Finset.mem_univ _
  · exact ZMod.natCast_zmod_val i
  · exact ZMod.val_cast_of_lt (Finset.mem_range.1 hj)

theorem prod_one_sub_primitiveRoot_pow_mul {Ω : Type} [Field Ω] {m : ℕ} [NeZero m] {ζ : Ω} (hζ : IsPrimitiveRoot ζ m)
    (α : Ω) : ∏ i : ZMod m, (1 - ζ ^ i.val * α) = 1 - α ^ m := by
  have h := X_pow_sub_C_eq_prod hζ (Nat.pos_of_ne_zero (NeZero.ne m)) (rfl : α ^ m = α ^ m)
  have h2 := congrArg (Polynomial.eval 1) h
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at h2
  rw [h2, prod_zmod_val_eq_prod_range (fun j => 1 - ζ ^ j * α)]

theorem cst_gen {Ω G : Type} [Field Ω] [IsAlgClosed Ω] [Group G] (act : G → Ω →+* Ω)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) {m : ℕ} [NeZero m] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ m) (hfix : ∀ g, act g ζ = ζ) {u v α β : Ω} (huv : u + v = 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (hα : α ^ m = u) (hβ : β ^ m = v) (a c : G → ZMod m)
    (ha : ∀ g, act g α = ζ ^ (a g).val * α) (hc : ∀ g, act g β = ζ ^ (c g).val * β) :
    ∃ (S : Finset Ω) (T : G → ZMod m), (∀ g h, (∀ γ ∈ S, act g γ = act h γ) → T g = T h) ∧
      ∀ g h, T (g * h) = T g + T h + a g * c h := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hfixp : ∀ g (n : ℕ), act g (ζ ^ n) = ζ ^ n := fun g n => by rw [map_pow, hfix]
  have hα0 : α ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne m)] at hα; exact hu hα.symm
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne m)] at hβ; exact hv hβ.symm
  choose δ hδ using fun i : ZMod m => IsAlgClosed.exists_pow_nat_eq (1 - ζ ^ i.val * α) hm
  have hδ0 : ∀ i, δ i ≠ 0 := by
    intro i h0
    have h1 : 1 - ζ ^ i.val * α = 0 := by rw [← hδ i, h0, zero_pow (NeZero.ne m)]
    have e1 : ζ ^ i.val * α = 1 := (sub_eq_zero.1 h1).symm
    have h2 : (ζ ^ i.val * α) ^ m = 1 := by rw [e1, one_pow]
    rw [mul_pow, ← pow_mul, mul_comm i.val m, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hα] at h2
    exact hv (by rw [h2] at huv; linear_combination huv)
  have blockMatrix_mul : ∀ g h, a (g * h) = a g + a h := by
    intro g h
    refine zmod_eq_of_primitiveRoot_pow_mul_eq hζ hα0 ?_
    rw [← ha, hmul, ha, map_mul, hfixp, ha, primitiveRoot_pow_val_add₂ hζ]; ring
  have hpow : ∀ i g, (act g (δ i)) ^ m = (δ (i + a g)) ^ m := by
    intro i g
    rw [← map_pow]; simp only [hδ]
    rw [map_sub, map_one, map_mul, hfixp, ha, primitiveRoot_pow_val_add₂ hζ]; ring
  choose t ht using fun i g => exists_eq_primitiveRoot_pow_mul_of_pow_eq₂ hζ (hδ0 (i + a g)) (hpow i g)
  have ht_mul : ∀ i g h, t i (g * h) = t i h + t (i + a h) g := by
    intro i g h
    have e : i + a (g * h) = i + a h + a g := by rw [blockMatrix_mul]; ring
    refine zmod_eq_of_primitiveRoot_pow_mul_eq hζ (hδ0 (i + a (g * h))) ?_
    rw [← ht, hmul, ht, map_mul, hfixp, ht, e, primitiveRoot_pow_val_add₂ hζ]; ring
  have hP : (∏ i, δ i) ^ m = β ^ m := by
    rw [← Finset.prod_pow]; simp only [hδ]; rw [prod_one_sub_primitiveRoot_pow_mul hζ, hα, hβ]; linear_combination -huv
  have hP0 : (∏ i, δ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hδ0 i
  obtain ⟨k, hk⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₂ hζ hP0 hP.symm
  have hc_eq : ∀ g, c g = ∑ i, t i g := by
    intro g
    refine zmod_eq_of_primitiveRoot_pow_mul_eq hζ hβ0 ?_
    rw [← hc, hk, map_mul, hfixp, map_prod]
    simp only [ht]
    rw [Finset.prod_mul_distrib, ← primitiveRoot_pow_val_sum hζ,
      Fintype.prod_equiv (Equiv.addRight (a g)) (fun i => δ (i + a g)) δ (fun i => rfl)]; ring
  have hc_mul : ∀ g h, c (g * h) = c g + c h := by
    intro g h
    simp only [hc_eq, ht_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (a h)) (fun i => t (i + a h) g) (fun i => t i g) (fun i => rfl)]
    ring
  have hS : ∀ g h, ∑ i, i * t i (g * h) = ∑ i, i * t i h + ∑ i, i * t i g - a h * c g := by
    intro g h
    simp only [ht_mul, mul_add, Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (a h)) (fun i => i * t (i + a h) g)
      (fun i => (i - a h) * t i g) (fun i => by simp), hc_eq]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  refine ⟨insert α (Finset.univ.image δ), fun g => ∑ i, i * t i g + a g * c g, ?_, ?_⟩
  · intro g h H
    have e1 : a g = a h := zmod_eq_of_primitiveRoot_pow_mul_eq hζ hα0 (by
      rw [← ha, ← ha]; exact H α (Finset.mem_insert_self _ _))
    have e2 : ∀ i, t i g = t i h := fun i => zmod_eq_of_primitiveRoot_pow_mul_eq hζ (hδ0 (i + a g)) (by
      rw [← ht, e1, ← ht]
      exact H (δ i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ i))))
    simp only [hc_eq, e1, e2]
  · intro g h
    simp only
    rw [hS, blockMatrix_mul, hc_mul]; ring

variable {p : ℕ} [Fact p.Prime]

theorem cupProductSteinberg_holds : CupProductSteinberg p := by
  intro _ E _ ζ hζ u v huv
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨α, hα⟩ := exists_pow_eq_unit_padicAlgCl E (m := p) u
  obtain ⟨β, hβ⟩ := exists_pow_eq_unit_padicAlgCl E (m := p) v
  have huv' : ((u : E) : PadicAlgCl p) + ((v : E) : PadicAlgCl p) = 1 := by
    rw [← IntermediateField.coe_add, huv]; rfl
  obtain ⟨S, T, hS, hT⟩ := cst_gen (G := E.fixingSubgroup)
    (fun σ => σ.1.toRingEquiv.toRingHom) (fun σ τ x => rfl) (isPrimitiveRoot_coe_padicAlgCl E hζ) (fun σ => fixingSubgroup_apply_coe_padicAlgCl E σ ζ)
    huv' (by exact_mod_cast u.ne_zero) (by exact_mod_cast v.ne_zero) hα hβ
    (kummerCharacter₂ E hζ u) (kummerCharacter₂ E hζ v) (fun σ => kummerCharacter_spec₂ E hζ u σ hα) (fun σ => kummerCharacter_spec₂ E hζ v σ hβ)
  exact ⟨u, v, α, β, kummerCharacter₂ E hζ u, kummerCharacter₂ E hζ v, T, rfl, rfl, hα, hβ,
    fun σ => kummerCharacter_spec₂ E hζ u σ hα, fun σ => kummerCharacter_spec₂ E hζ v σ hβ,
    isLocallyConstant_of_depends_on_finite_points E T S fun σ τ h => hS σ τ h, hT⟩
end
end AbsoluteGrothendieck.LocalSteinbergForms.Cup
