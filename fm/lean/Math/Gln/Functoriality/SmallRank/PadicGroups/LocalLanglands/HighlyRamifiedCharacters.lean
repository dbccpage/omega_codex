import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
import Mathlib.Algebra.Category.Grp.Injective
set_option autoImplicit false
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D WithZero
noncomputable section
namespace LocalLanglandsCorrespondence.cst
variable {x : Pt} {ψ : AddChar x.K Circle}
abbrev divC : DivisibleBy (Additive Circle) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (Additive.toMul z)
  refine ⟨Additive.ofMul (Circle.exp (t / n)), Additive.toMul.injective ?_⟩
  simp only [toMul_zsmul, toMul_ofMul]
  rw [← ht, ← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1; field_simp
attribute [local instance] divC
lemma addChar_mul_sub_one_div (g : GoodPsi x ψ) {γ : x.Kˣ} {r : ℤ} (hr : od γ - nPsi x ψ ≤ 2 * r) {u v : x.Kˣ}
    (hu : u ∈ PrincipalUnits₅ x.v (-r)) (hv : v ∈ PrincipalUnits₅ x.v (-r)) :
    ψ ((((u * v : x.Kˣ) : x.K) - 1) / γ) = ψ (((u : x.K) - 1) / γ) * ψ (((v : x.K) - 1) / γ) := by
  have e : (((u * v : x.Kˣ) : x.K) - 1) / γ = ((u : x.K) - 1) / γ + ((v : x.K) - 1) / γ +
      ((u : x.K) - 1) * ((v : x.K) - 1) / γ := by push_cast; ring
  have t : ψ (((u : x.K) - 1) * ((v : x.K) - 1) / γ) = 1 := (trivial_iff_le_conductor x g (nPsi x ψ)).2 le_rfl _ (v_div.2 (by
    rw [map_mul]
    calc _ ≤ exp (-r) * exp (-r) := mul_le_mul' hu.2 hv.2
      _ = exp (-r + -r) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.2 (by omega)))
  rw [e, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, t, mul_one]
def principalUnitAddChar (g : GoodPsi x ψ) (γ : x.Kˣ) (r : ℤ) (hr : od γ - nPsi x ψ ≤ 2 * r) :
    Additive (PrincipalUnits₅ x.v (-r)) →+ Additive Circle :=
  AddMonoidHom.mk' (fun u => Additive.ofMul (ψ ((((Additive.toMul u).1 : x.K) - 1) / γ)))
    fun u v => by
      simp only [toMul_add, Subgroup.coe_mul]
      rw [addChar_mul_sub_one_div g hr (Additive.toMul u).2 (Additive.toMul v).2]; rfl
lemma ex_ext (g : GoodPsi x ψ) (γ : x.Kˣ) (r : ℤ) (hr : od γ - nPsi x ψ ≤ 2 * r) :
    ∃ α : x.Kˣ →* ℂˣ, ∀ u ∈ PrincipalUnits₅ x.v (-r), (α u : ℂ) = ψ (((u : x.K) - 1) / γ) := by
  obtain ⟨h, e⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (PrincipalUnits₅ x.v (-r)).subtype) (fun a b e => by simpa using e) (principalUnitAddChar g γ r hr)
  refine ⟨Circle.toUnits.comp (MonoidHom.toAdditive.symm h), fun u hu => ?_⟩
  have := DFunLike.congr_fun e (Additive.ofMul ⟨u, hu⟩)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  have k : MonoidHom.toAdditive.symm h u = Additive.toMul (h (Additive.ofMul u)) := rfl
  rw [k]
  erw [this]
  simp only [principalUnitAddChar, AddMonoidHom.mk'_apply]
  rfl
theorem ex_gm (g : GoodPsi x ψ) {γ : x.Kˣ} {m : ℕ} (hm : 2 ≤ m) (h : od γ = m + nPsi x ψ) :
    ∃ α : x.Kˣ →* ℂˣ, Continuous α ∧ cond x α = m ∧ LocalCoefficients.Stab.IsAdditiveLinearisation ψ α γ := by
  obtain ⟨α, hα⟩ := ex_ext g γ (((m : ℤ) + 1) / 2) (by omega)
  have np := trivial_iff_le_conductor x g
  have t : ∀ u ∈ PrincipalUnits₅ x.v (-(m : ℤ)), α u = 1 := fun u hu => Units.ext (by
    rw [hα u (principalUnits_mono (by omega) hu), (np _).2 le_rfl _ (v_div.2 (hu.2.trans (exp_le_exp.2 (by omega))))]; simp)
  have c : Continuous α := by
    refine continuous_of_continuousAt_one α ?_
    refine (continuousAt_const (y := α 1)).congr ?_
    filter_upwards [(isOpen_principalUnits₃ x.v (-(m : ℤ))).mem_nhds (PrincipalUnits₅ x.v (-(m : ℤ))).one_mem] with u hu
    rw [map_one, t u hu]
  have cm : cond x α = m := by
    refine le_antisymm (cond_le t) (not_lt.1 fun lt => ?_)
    obtain ⟨y, hy, ne⟩ : ∃ y : x.K, Valued.v y ≤ exp (nPsi x ψ + 1) ∧ ψ y ≠ 1 := by
      by_contra! H; exact absurd ((np _).1 H) (by omega)
    obtain ⟨u, hu, e⟩ := exists_principalUnit_sub_one_eq (n := 1 - m) (by omega) (z := y * (γ : x.K)) (by
      rw [map_mul, completion_valued_eq_exp_neg_ord₂]
      calc _ ≤ exp (nPsi x ψ + 1) * exp (-od γ) := mul_le_mul' hy le_rfl
        _ = _ := by rw [← exp_add]; congr 1; omega)
    have := hα u (principalUnits_mono (by omega) hu)
    rw [cond_spec c u (principalUnits_mono (by omega) hu), e, mul_div_cancel_right₀ _ γ.ne_zero] at this
    exact ne (Circle.ext (by simpa using this.symm))
  refine ⟨α, c, cm, fun u hu => ?_⟩
  rw [cm, ClassFieldsTheory.H.sq_le] at hu
  have v1 : Valued.v (u : x.K) = 1 := by
    have := Valuation.map_one_add_of_lt Valued.v
      (hu.trans_lt ((exp_lt_exp.2 (show -(((m : ℤ) + 1) / 2) < 0 by omega)).trans_eq exp_zero))
    rwa [add_sub_cancel] at this
  exact hα u ⟨v1, hu⟩
end LocalLanglandsCorrespondence.cst
