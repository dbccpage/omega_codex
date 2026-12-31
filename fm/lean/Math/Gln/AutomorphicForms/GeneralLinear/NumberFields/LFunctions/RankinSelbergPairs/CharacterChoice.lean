import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalEquationAnalysis

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Equation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SelbergMembership_one (st st_diff st_ne invGammaProd_differentiable invGammaProd_ne_zero_of_re_pos)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (D component_localIdele cp_D_eq_one_of_ne)
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 (localCharacter_pow no_small val_one norm_one_of pow_near near_singleton_local_scalar_GL1)
open GeneralLinearForms.Proofs₂.IdeleNormTwist (tw tw_char localComponent_normTwist)
open GeneralLinearForms.Proofs₂.AsaiTwistBound (isChar_mul ChAt_mul_mul)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {θ χ : (Ad K)ˣ →* ℂ} {u : Pl K}

theorem isChar_one : IsChar (1 : (Ad K)ˣ →* ℂ) := ⟨continuous_const, fun _ => norm_one, fun _ => rfl⟩
theorem cu_mul_character (χ θ : (Ad K)ˣ →* ℂ) (u) (x) : cu (χ * θ) u x = cu χ u x * cu θ u x := rfl
theorem unit {e} (h : IsUnramifiedWithValueAt θ u e) {x : (kv u)ˣ} (hx : ‖x.val‖ = 1) : cu θ u x = 1 := by
  simpa [cu] using h x 0 (by simpa using (val_one (adelic_analysis_basis_statement K) _).2 hx)

theorem level (h : IsChar θ) (u : Pl K) : ∃ ε > (0 : ℝ), ∀ x : (kv u)ˣ, ‖x.val - 1‖ ≤ ε → cu θ u x = 1 := by
  have B := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K 1
  have hU : {y : G K 1 | ‖θ (GeneralLinearGroup.det y) - 1‖ < 1 / 2} ∈ 𝓝 (1 : G K 1) := by
    refine (isOpen_lt (((h.cont.comp Matrix.GeneralLinearGroup.continuous_det).sub continuous_const).norm) continuous_const).mem_nhds ?_
    simp
  obtain ⟨ε, M, hε, -, hN⟩ := C.nhd _ hU {u}
  refine ⟨min (1 / 2) ‖pv u M.val‖, lt_min (by norm_num) (norm_pos_iff.2 (M.isUnit.map (pv u)).ne_zero), fun x hx => no_small fun m => ?_⟩
  have r1 : min (1 / 2) ‖pv u M.val‖ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have := pow_near B r1 hx m
  rw [← localCharacter_pow]
  exact (hN _ (near_singleton_local_scalar_GL1 B C u hε M (y := x ^ m) (norm_one_of B (this.trans_lt r1)) (this.trans (min_le_right _ _)))).le

theorem signs (h : IsChar θ) (t : IsTrivialAtInfinityAndOn₂ ∅ θ) (S : Finset (Pl K)) (hS : ∀ u ∉ S, ∃ z, IsUnramifiedWithValueAt θ u z) : ∏ u ∈ S, cu θ u (-1) = 1 := by
  choose! z hz using hS
  have := s_LocalZetaFunction_St_chP K θ ∅ z h t (Units.map (algebraMap K (Ad K)).toMonoidHom (-1) * ∏ u ∈ S, D u (-1)) fun u _ => by
    have e : pv u (∏ w ∈ S, D w (-1) : (Ad K)ˣ).val = if u ∈ S then -1 else 1 := by
      rw [Units.coe_prod, map_prod, ← Finset.prod_ite_eq S u fun _ => -1]
      refine Finset.prod_congr rfl fun w _ => ?_
      split_ifs with e
      · subst e; exact component_localIdele _ _
      · exact cp_D_eq_one_of_ne _ _ _ e
    rw [Units.val_mul, map_mul, e]
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu, hz u hu]
  rwa [map_mul, h.triv, one_mul, map_prod] at this

theorem chAt_tw_exp (τ : ℝ) (u : Pl K) : IsUnramifiedWithValueAt (tw (adelic_analysis_logarithm_statement K) τ) u (exp (-(τ * Real.log (q u) : ℝ) * I)) := fun t j ht => by
  refine (localComponent_normTwist _ τ u t).trans ?_
  rw [(((adelic_analysis_basis_statement K).nrm u t.val).2.1 j).1 ht, Real.log_zpow, ← exp_int_mul]
  congr 1; push_cast; ring

theorem Deep.mul {L : Place u} {c e} (h : L.Deep (cu χ u) c e) (h' : ∀ x : (kv u)ˣ, ‖x.val - 1‖ ≤ ‖e.val‖ → cu θ u x = 1) : L.Deep (cu (χ * θ) u) c e :=
  ⟨h.1, fun x hx => by rw [cu_mul_character, h.2 x hx, h' x hx, mul_one]⟩
theorem Deep.mul' {L : Place u} {c e z} (h : L.Deep (cu χ u) c e) (h' : IsUnramifiedWithValueAt θ u z) : L.Deep (cu (χ * θ) u) c e :=
  Deep.mul h fun _ hx => unit h' (norm_one_of (adelic_analysis_basis_statement K) (hx.trans_lt h.1.1))

theorem many (hc : St_characters K) (L : ∀ u : Pl K, Place u) (ε : Pl K → ℝ) (hε : ∀ u, 0 < ε u) (T : Finset (Pl K)) :
    ∃ χ, IsChar χ ∧ (∀ u ∉ T, ∃ z, IsUnramifiedWithValueAt χ u z) ∧ ∀ u ∈ T, ∃ c e, ‖e.val‖ ≤ ε u ∧ (L u).Deep (cu χ u) c e := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, isChar_one, fun u _ => ⟨1, fun _ _ _ => by simp⟩, by simp⟩
  | insert w T hw ih =>
    obtain ⟨χ, h1, h2, h3⟩ := ih
    obtain ⟨c, e, he, ⟨θ, k1, k2, k3⟩, -⟩ := hc w (L w) _ (hε w)
    refine ⟨χ * θ, isChar_mul h1 k1, fun u hu => ?_, fun u hu => ?_⟩
    · rw [Finset.mem_insert, not_or] at hu
      exact ⟨_, ChAt_mul_mul (h2 u hu.2).choose_spec (k3 u hu.1).choose_spec⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨c, e, he, mul_comm χ θ ▸ Deep.mul' k2 (h2 u hw).choose_spec⟩
      · obtain ⟨c, e, he, h⟩ := h3 u hu
        exact ⟨c, e, he, Deep.mul' h (k3 u fun e => hw (e ▸ hu)).choose_spec⟩

theorem choice (hc : St_characters K) (L : ∀ u : Pl K, Place u) (ε : Pl K → ℝ) (hε : ∀ u, 0 < ε u) (v : Pl K) (S₀ : Finset (Pl K)) :
    ∃ S χ θ, S₀ ⊆ S ∧ v ∈ S ∧ IsChar χ ∧ IsChar θ ∧ IsTrivialAtInfinityAndOn₂ ∅ θ ∧ cu χ v = 1 ∧ (∀ u ∉ S, (∃ z, IsUnramifiedWithValueAt χ u z) ∧ ∃ z, IsUnramifiedWithValueAt (χ * θ) u z) ∧ ∏ u ∈ S, cu θ u (-1) = 1 ∧
      (∀ u ∈ S.erase v, ∃ c e, ‖e.val‖ ≤ ε u ∧ (L u).Deep (cu χ u) c e) ∧ ∀ u ∈ S, ∃ c e, ‖e.val‖ ≤ ε u ∧ (L u).Deep (cu (χ * θ) u) c e := by
  obtain ⟨c, e, he, -, θ, k1, k2, k3, k4⟩ := hc v (L v) _ (hε v)
  choose δ δ0 hδ using level k1
  set S := insert v (S₀ ∪ (eventually_cofinite.1 k4).toFinset) with hS
  have un : ∀ u ∉ S, ∃ z, IsUnramifiedWithValueAt θ u z := fun u hu => by_contra fun n => hu (by simp only [hS, Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset]; exact .inr (.inr n))
  obtain ⟨χ, h1, h2, h3⟩ := many hc L (fun u => min (ε u) (δ u)) (fun u => lt_min (hε u) (δ0 u)) (S.erase v)
  obtain ⟨z, hz⟩ := h2 v (by simp)
  have z1 : ‖z‖ = 1 := by simpa [D, hz _ 1 (L v).unif] using h1.abs (D v (L v).ϖ)
  set ν := tw (adelic_analysis_logarithm_statement K) (arg z / Real.log (q v)) with hν
  have n1 : cu (χ * ν) v = 1 := funext fun x => by
    have := ChAt_mul_mul hz (chAt_tw_exp (arg z / Real.log (q v)) v)
    rw [div_mul_cancel₀ _ (Real.log_pos one_lt_q).ne', neg_mul, Complex.exp_neg, show exp (arg z * I) = z by simpa [z1] using norm_mul_exp_arg_mul_I z,
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (z1.trans_ne one_ne_zero))] at this
    obtain ⟨j, hj⟩ := norm_zpow x
    simpa [cu] using this x (-j) ((((adelic_analysis_basis_statement K).nrm v x.val).2.1 (-j)).2 (by simpa using hj))
  refine ⟨S, χ * ν, θ, fun u hu => by simp [hS, hu], by simp [hS], isChar_mul h1 (tw_char _ _), k1, k3, n1, fun u hu => ?_, signs k1 k3 S un, fun u hu => ?_, fun u hu => ?_⟩
  · have := ChAt_mul_mul (h2 u fun h => hu (Finset.mem_of_mem_erase h)).choose_spec (chAt_tw_exp (arg z / Real.log (q v)) u)
    exact ⟨⟨_, this⟩, _, ChAt_mul_mul this (un u hu).choose_spec⟩
  · obtain ⟨c, e, he, h⟩ := h3 u hu
    exact ⟨c, e, he.trans (min_le_left _ _), Deep.mul' h (chAt_tw_exp _ u)⟩
  · by_cases uv : u = v
    · subst uv
      exact ⟨c, e, he, mul_comm θ _ ▸ Deep.mul k2 fun x _ => congrFun n1 x⟩
    · obtain ⟨c, e, he, h⟩ := h3 u (Finset.mem_erase.2 ⟨uv, hu⟩)
      exact ⟨c, e, he.trans (min_le_left _ _), Deep.mul (Deep.mul' h (chAt_tw_exp _ u)) fun x hx => hδ u x (hx.trans (he.trans (min_le_right _ _)))⟩

end GeneralLinearForms.Pairs.Equation
