import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ThickFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix MvPowerSeries
open scoped Classical
theorem general_position_smul {C n : Type} [Field C] [Fintype n] [DecidableEq n] {S : Set ℕ} {Y : Fin 1 ⊕ Fin 1 → Matrix n n C} {c : C} (c0 : c ≠ 0) (h : IsScalarCommutantPair S Y) : IsScalarCommutantPair S (c • Y) := by
  obtain ⟨b, ⟨k, d⟩, e⟩ := h
  refine ⟨fun Z u => b Z fun k => smul_right_injective _ c0 (by simpa using u k), ⟨k, by simp [c0, d]⟩, fun l ξ u => ?_⟩
  have r : ∀ x : Fin 1 ⊕ Fin 1 → C, ∑ k, (c⁻¹ • x) k • du (c • Y) ξ k = ∑ k, x k • du Y (c⁻¹ • ξ) k := fun x => Finset.sum_congr rfl fun k _ => by
    ext i j
    · show c⁻¹ * x k * (c * Y k i j) = x k * Y k i j; field_simp
    · show c⁻¹ * x k * ξ k i j = x k * (c⁻¹ * ξ k i j); ring
  obtain ⟨Z, s, v⟩ := e l (c⁻¹ • ξ) fun x y => by
    rw [← r, ← r]
    exact u _ _
  refine ⟨Z, c • s, fun k => ?_⟩
  rw [← smul_inv_smul₀ c0 (ξ k), show c⁻¹ • ξ k = _ from v k]
  simp [smul_sub, smul_add, ← diagonal_smul]
theorem movedGeneratorFamilyGood_of_identityPrinciple : C4 → C5 → MarkedLeadingTerms → MarkedFamilyIdentityPrinciple → GoodMarkedFamilyExists := by
  intro c4 c5 ld id p _ X σ n _ _ _ _ ρ f
  have rp := unipotentFunctions_RP_of_AN an_holds₄
  refine ⟨exists_thickFamily rp f, fun M ρ' i n3 tk => ?_⟩
  obtain ⟨m, m1, m2, c⟩ := c5 p X M
  obtain ⟨Y, y⟩ := c4 p n m m1 m2 n3
  obtain ⟨B, b⟩ := (Set.finite_range fun x : _ × n × n => ‖Y x.1 x.2.1 x.2.2‖).bddAbove
  obtain ⟨s, s1⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have s0 : 0 < ‖s‖ := (le_max_right _ _).trans_lt s1
  let Z := (s⁻¹ • Y) ∘ M.e.symm
  have z : IsScalarCommutantPair m (Z ∘ M.e) := by simpa [Z, Function.comp_assoc] using general_position_smul (inv_ne_zero (norm_pos_iff.1 s0)) y
  let β j : Matrix n n (PS p Unit) := 1 + .of fun k l => monomial (.single () 1) (Z j k l)
  have e : ∀ j k l I, β j k l I = (if I = 0 then if k = l then 1 else 0 else 0) + if I = .single () 1 then Z j k l else 0 := fun j k l I => by
    show coeff I (_ + monomial _ _ : PS p _) = _
    rw [map_add, coeff_monomial, one_apply]
    congr 1
    split_ifs <;> simp [coeff_one, *]
  have u : Finsupp.single () 1 ≠ 0 := by simp
  obtain ⟨α, ⟨a, d⟩, -⟩ := rp.1 p X _ n β fun j k l I => ⟨by
    rw [e]
    by_cases h : I = 0
    · rw [h, if_pos rfl, if_neg u.symm]; split_ifs <;> simp
    rw [if_neg h, zero_add]
    split_ifs
    · show ‖s⁻¹ * _‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ s0]
      exact (b ⟨(_, k, l), rfl⟩).trans ((le_max_left _ _).trans s1.le)
    simp, by
    show ‖β j k l 0 - _‖ < 1
    rw [e, one_matrix_constantCoeff_apply, if_pos rfl, if_neg u.symm]; simp⟩
  have d' : ∀ j, α (X.z j) = β j := congrFun d
  have h1 : ∀ q k l, (α q - 1) k l 0 = 0 := fun q k l => by
    have := coeff_eq_embDomain_of_killCompl_generators (X := X) (n := n) (.ofIsEmpty : Empty ↪ Unit) (ψ := 1) a (fun _ _ _ => continuous_const) (fun j k l => funext fun I => by
      rw [Subsingleton.elim I 0, d']
      show β j k l (Finsupp.embDomain _ 0) = (1 : Matrix n n (PS p Empty)) k l 0
      rw [Finsupp.embDomain_zero, e, one_matrix_constantCoeff_apply, if_pos rfl, if_neg u.symm, add_zero]) q k l 0
    show α q k l 0 - _ = 0
    rw [Finsupp.embDomain_zero] at this
    rw [← this, one_matrix_constantCoeff_apply]; exact sub_eq_zero.2 (one_matrix_constantCoeff_apply k l)
  have h2 : M.IsScalarCommutantConePoint i fun k => of fun l m => α (X.z k) l m (.single () 1) := by
    convert c n i Z z using 2 with j
    ext k l
    rw [of_apply, d', e, if_neg u, if_pos rfl, zero_add]
  obtain ⟨t, ρ1, a1, g1⟩ := (id p X _ n α a M i 0).2 (ld p X M n α i a h1 h2)
  obtain ⟨ρ2, a2, f2⟩ := (rp.2 p X _ n α a).2.2.2.2.2 t a1.1
  obtain rfl : ρ1 = ρ2 := MonoidHom.ext fun q => matrix_emptySeries_ext_constantCoeff fun k l => (a1.2 q k l).unique (a2.2 q k l)
  obtain ⟨t', a'⟩ := exists_point_mem_thickFamily rp f tk f2
  exact (id p X _ n ρ' tk.1 M i t').1 _ a' g1
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
