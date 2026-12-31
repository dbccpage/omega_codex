import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem esymm_cons (z : ℂ) (b : Multiset ℂ) (q : ℕ) : (z ::ₘ b).esymm (q + 1) = b.esymm (q + 1) + z * b.esymm q := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]

theorem esymm_big (b : Multiset ℂ) {q : ℕ} (h : b.card < q) : b.esymm q = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty q h]

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_map_inv_mul_prod₂ (β : Multiset ℂ) : (0 : ℂ) ∉ β → ∀ j ≤ β.card, (β.map (·⁻¹)).esymm j * β.prod = β.esymm (β.card - j) := by
  induction β using Multiset.induction_on with
  | empty => intro _ j hj; have : j = 0 := by simpa using hj
             subst this; simp [esymm_zero']
  | cons x s ih =>
    intro h0 j hj
    have hx : x ≠ 0 := fun e => h0 (by simp [e])
    have hs : (0 : ℂ) ∉ s := fun e => h0 (Multiset.mem_cons_of_mem e)
    rw [Multiset.card_cons] at hj ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases j with _ | j
    · rw [esymm_zero', one_mul, Nat.sub_zero, ← Multiset.card_cons x s, esymm_card, Multiset.prod_cons]
    · rw [esymm_cons, Nat.add_sub_add_right]
      have i1 := ih hs j (by omega)
      by_cases hjs : j + 1 ≤ s.card
      · have i2 := ih hs (j + 1) hjs
        have e : s.card - j = (s.card - (j + 1)) + 1 := by omega
        rw [e, esymm_cons, ← e, ← i1, ← i2]
        have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
        linear_combination ((Multiset.map (fun x => x⁻¹) s).esymm j * s.prod) * hxx
      · have e : s.card - j = 0 := by omega
        rw [e] at i1 ⊢
        rw [esymm_zero'] at i1 ⊢
        rw [esymm_big _ (by rw [Multiset.card_map]; omega)]
        have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
        linear_combination ((Multiset.map (fun x => x⁻¹) s).esymm j * s.prod) * hxx + i1

theorem esymm_inv (β : Multiset ℂ) (m : ℕ) (hβ : β.card = m) (h0 : (0 : ℂ) ∉ β) (j : ℕ) (hj : j ≤ m) :
    (β.map (·⁻¹)).esymm j = β.esymm (m - j) * (β.esymm m)⁻¹ := by
  subst hβ
  rw [esymm_card, ← esymm_map_inv_mul_prod₂ β h0 j hj, mul_assoc, mul_inv_cancel₀ (Multiset.prod_ne_zero h0), mul_one]

theorem ev_low (m : ℕ) (F : MvPolynomial ℕ ℂ) (hv : ∀ j ∈ F.vars, j ≤ m) (β : Multiset ℂ) :
    MvPolynomial.eval (ev1 m β) F = MvPolynomial.eval (fun j => β.esymm j) F := by
  refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
  have := hv i hi
  rw [ev1, if_neg (by omega)]

theorem eval_dual_eq_eval_esymm_inv (m : ℕ) (F : MvPolynomial ℕ ℂ) (hv : ∀ j ∈ F.vars, j ≤ m) (β : Multiset ℂ) (hβ : β.card = m) (h0 : (0 : ℂ) ∉ β) :
    MvPolynomial.eval (ev1 m β) (dl m F) = MvPolynomial.eval (fun j => (β.map (·⁻¹)).esymm j) F := by
  refine (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) (ev1 m β) _ F).trans ?_
  refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
  have := hv i hi
  rw [if_neg (by omega), map_mul, esymm_inv β m hβ h0 i this]
  show MvPolynomial.eval (ev1 m β) (MvPolynomial.X (m - i)) * MvPolynomial.eval (ev1 m β) (MvPolynomial.X (m + 1)) = _
  rw [MvPolynomial.eval_X, MvPolynomial.eval_X, ev1, ev1, if_neg (by omega), if_pos rfl]

theorem vars_dual_le (m : ℕ) (F : MvPolynomial ℕ ℂ) : ∀ j ∈ (dl m F).vars, j ≤ m + 1 := by
  intro j hj
  have := MvPolynomial.vars_bind₁ _ F hj
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 this
  by_cases e : i = m + 1
  · rw [if_pos e, MvPolynomial.vars_X] at hi
    have := Finset.mem_singleton.1 hi; omega
  · rw [if_neg e] at hi
    have := MvPolynomial.vars_mul _ _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_X] at this
    simp at this
    omega

theorem prod_inv (β : Multiset ℂ) (p : ℕ) (P : ℂ[X]) (c₀ : ℂ) :
    (((β.map (·⁻¹)).powersetCard p).map fun I => P.eval (c₀ * I.prod)).prod = ((β.powersetCard p).map fun I => P.eval (c₀ * I.prod ^ (-1 : ℤ))).prod := by
  rw [Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun I _ => ?_
  have : (I.map fun x => x⁻¹).prod = I.prod⁻¹ := Multiset.prod_map_inv' I
  simp [this]

end GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
