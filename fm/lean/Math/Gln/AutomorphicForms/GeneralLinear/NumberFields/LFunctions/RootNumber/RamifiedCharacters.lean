import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.RationalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.DeepTwists
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ GeneralLinearForms.Proofs₂.IdeleNormTwist GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅ GeneralLinearForms.Proofs₂.UnitLogarithmExtension
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k]

theorem x0L (v : Pl k) : ∃ T : Finset (Pl k), v ∉ T ∧ ∀ (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ), 0 < N → ξ ^ N = 1 → ∃ L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ,
    ∀ (x : k) (y : (v.adicCompletion k)ˣ), y.val = algebraMap k (v.adicCompletion k) x → SU ∅ x → (∀ u ∈ T, u.valuation k (x - 1) < 1) → ((ξ y : ℂˣ) : ℂ) * exp (I * L (logAbsInfinitePlaces x)) = 1 := by
  obtain ⟨T, hvT, hT⟩ := s_KernelsHeckeCharacters_St_muT k v
  obtain ⟨s, e, he, hli, hgen⟩ := s_KernelsHeckeCharacters_St_etF k T hT
  refine ⟨T, hvT, fun ξ N hN hξ => ?_⟩
  have he0 : ∀ j, e j ≠ 0 := fun j => (he j).1.1
  let E : Fin s → (v.adicCompletion k)ˣ := fun j => Units.mk0 (algebraMap k (v.adicCompletion k) (e j)) ((map_ne_zero _).2 (he0 j))
  choose θ hθ using fun j => circ (ξ (E j)) N hN (by simpa using DFunLike.congr_fun hξ (E j))
  obtain ⟨L, hL⟩ := ext_lin _ hli θ
  refine ⟨L, fun x y hy hx hxT => ?_⟩
  obtain ⟨n, rfl⟩ := hgen x hx hxT
  have hyE : y = ∏ j, E j ^ n j := by
    apply Units.ext
    rw [hy, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, Units.val_zpow_eq_zpow_val]; rfl
  rw [logAbsInfinitePlaces_prod e he0, map_sum, hyE, map_prod, Units.coe_prod, ofReal_sum, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_smul, hL, show I * (((n j : ℝ) • θ j : ℝ) : ℂ) = n j * (I * θ j) by simp; ring, exp_int_mul, map_zpow, Units.val_zpow_eq_zpow_val, ← mul_zpow, hθ, _root_.one_zpow]

theorem pow_one_mod (l : Pl k) : ∃ d : ℕ, 0 < d ∧ ∀ x : (l.adicCompletion k)ˣ, Valued.v x.val = 1 → Valued.v ((x ^ d).val - 1) < 1 := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k 1
  obtain ⟨t, ht⟩ := unif_ex l
  refine ⟨(KlS Bs C l t).relIndex (KO l 1), Nat.pos_of_ne_zero (congruenceSubgroup_relIndex_ne_zero Bs C l t.ne_zero (s_converseTheoremPreliminaries_St_f1 k l 1).2.1), fun x hx => ?_⟩
  haveI : ((KlS Bs C l t).subgroupOf (KO l 1)).Normal := ⟨fun n hn g => by
    rwa [show g * n = n * g from Subtype.ext (comm1 _ _), mul_inv_cancel_right]⟩
  have hp : (blockScalarDiagonal 1 x : GL (Fin 1) (l.adicCompletion k)) ^ (KlS Bs C l t).relIndex (KO l 1) ∈ PrincipalCongruenceSubgroup₉ l 1 t :=
    Subgroup.mem_subgroupOf.1 (Subgroup.pow_index_mem ((KlS Bs C l t).subgroupOf (KO l 1)) ⟨_, blockScalar_mem_integralGL Bs C hx⟩)
  rw [partialScalar_one_pow] at hp
  exact (((Bs.nrm l _).2.2 _).1.1 (hp.2 0 0)).trans_lt (by rw [ht, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp)

theorem glob (v : Pl k) : ∃ m : ℕ, 0 < m ∧ ∀ (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ) (t : v.adicCompletion k), 0 < N → ξ ^ N = 1 → t ≠ 0 →
    (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) → ∃ θ : (Ad k)ˣ →* ℂ, IsChar θ ∧
    (∀ x : (v.adicCompletion k)ˣ, Valued.v x.val = 1 → cu θ v x = ((ξ x : ℂˣ) : ℂ) ^ m) ∧ ∀ u ≠ v, ∃ e, IsUnramifiedWithValueAt θ u e ∧ ‖e‖ = 1 := by
  have hb := adelic_analysis_basis_statement k
  obtain ⟨T, hvT, hT⟩ := x0L v
  choose d d0 hd using pow_one_mod (k := k)
  refine ⟨∏ u ∈ T, d u, Finset.prod_pos fun u _ => d0 u, fun ξ N t hN hξ t0 ht => ?_⟩
  obtain ⟨L, hT⟩ := hT ξ N hN hξ
  have hcp : ∀ w : Pl k, Continuous fun a : (Ad k)ˣ => cp w (a : Ad k) := fun w => (hb.cont.2.2 w).1.comp Units.continuous_val
  obtain ⟨g, hg, hgV⟩ := converseParameterLists_xt_holds (Ad k)ˣ (Proofs₂.CharacterExtension₂.U ∅ T) (Units.map (algebraMap k (Ad k)).toMonoidHom).range
    ((((xc ξ N hN hξ).comp (cpu v)) * ArchimedeanCharacter₃ L).comp (Proofs₂.CharacterExtension₂.U ∅ T).subtype) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    obtain ⟨h1, h2⟩ := isSUnit_and_valuation_sub_one_lt_of_mem ∅ T y ha
    apply Circle.ext
    show ((xc ξ N hN hξ (cpu v (Units.map (algebraMap k (Ad k)).toMonoidHom y)) * ArchimedeanCharacter₃ L (Units.map (algebraMap k (Ad k)).toMonoidHom y) : Circle) : ℂ) = 1
    rw [Circle.coe_mul, coe_xc_apply, coe_Ei_eq_exp, lv_algebraMap_eq_logAbsInfinitePlaces hb]
    exact hT (y : k) _ rfl h1 h2)
  have hgU : ∀ a (_ : a ∈ Proofs₂.CharacterExtension₂.U ∅ T), g a = xc ξ N hN hξ (cpu v a) * ArchimedeanCharacter₃ L a := fun a ha => by rw [hg ⟨a, ha⟩]; rfl
  let W : Set (Ad k)ˣ := ({a | ∀ w, ord w a = 0} ∩ {a | ∀ w ∈ T, Valued.v (cp w (a : Ad k) - 1) < 1}) ∩ {a | ‖cp v (a : Ad k) - 1‖ < ‖t‖}
  have hWo : IsOpen W := by
    refine (GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord_open.inter ?_).inter (isOpen_lt (continuous_norm.comp ((hcp v).sub continuous_const)) continuous_const)
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun w _ => (isOpen_near w).preimage (hcp w)
  have hgc : Continuous g := by
    refine continuous_of_continuousAt_one g ((continuous_Ei hb L).continuousAt.congr ?_)
    filter_upwards [hWo.mem_nhds ⟨⟨fun w => ord_one w, fun w _ => by simp⟩, show ‖cp v ((1 : (Ad k)ˣ) : Ad k) - 1‖ < ‖t‖ by simpa using t0⟩] with a ha
    rw [hgU a ⟨fun w _ => ha.1.1 w, ha.1.2⟩, show xc ξ N hN hξ (cpu v a) = 1 from Circle.ext (by rw [coe_xc_apply, ht (cpu v a) (le_of_lt ha.2)]; rfl), one_mul]
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have un : ∀ u (x : (u.adicCompletion k)ˣ), Valued.v x.val = 1 → (u ∈ T → Valued.v (x.val - 1) < 1) → cu χ u x = ((ξ (cpu v (D u x)) : ℂˣ) : ℂ) := fun u x hx h1 => by
    have hD : D u x ∈ Proofs₂.CharacterExtension₂.U ∅ T := ⟨fun w _ => by
        by_cases hw : w = u
        · subst hw; exact ord_D w x 0 (by simpa using hx)
        · exact ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne u w x hw), fun w hw => by
        by_cases e : w = u
        · subst e; rw [component_localIdele]; exact h1 hw
        · rw [cp_D_eq_one_of_ne u w x e]; simp⟩
    show ((g (D u x) : Circle) : ℂ) = _
    rw [hgU _ hD, Circle.coe_mul, coe_xc_apply, coe_Ei_eq_exp, logEmbedding_idele_eq_zero_of_infinite_eq_one _ (pinf_D_eq_one u x)]; simp
  have hθ : IsChar (χ ^ ∏ u ∈ T, d u) := ⟨(continuous_subtype_val.comp hgc).pow _, fun z => by rw [MonoidHom.pow_apply, norm_pow]; exact (congrArg (· ^ _) (Circle.norm_coe _)).trans (one_pow _),
    fun y => by show ((g _ : Circle) : ℂ) ^ _ = 1; rw [hgV _ ⟨y, rfl⟩]; simp⟩
  refine ⟨_, hθ, fun x hx => ?_, fun u hu => ?_⟩
  · show cu χ v x ^ _ = _
    rw [un v x hx fun h => (hvT h).elim, show cpu v (D v x) = x from Units.ext (component_localIdele v x)]
  have u1 : ∀ x : (u.adicCompletion k)ˣ, Valued.v x.val = 1 → (u ∈ T → Valued.v (x.val - 1) < 1) → cu χ u x = 1 := fun x hx h => by
    rw [un u x hx h, show cpu v (D u x) = 1 from Units.ext (cp_D_eq_one_of_ne u v x hu.symm), map_one, Units.val_one]
  have un : ∀ x : (u.adicCompletion k)ˣ, Valued.v x.val = 1 → cu (χ ^ ∏ u ∈ T, d u) u x = 1 := fun x hx => by
    show cu χ u x ^ _ = _
    by_cases h : u ∈ T
    · rw [← Finset.mul_prod_erase T d h, pow_mul, ← localCharacter_pow, u1 _ (by simp [hx]) fun _ => hd u x hx, one_pow]
    · rw [u1 x hx fun m => (h m).elim, one_pow]
  generalize χ ^ _ = θ at *
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  refine ⟨cu θ u ϖ, fun t j ht => ?_, hθ.abs _⟩
  have hw : Valued.v ((ϖ ^ j)⁻¹ * t).val = 1 := by
    rw [Units.val_mul, map_mul, ht, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    simp
  show cu θ u t = cu θ u ϖ ^ j
  rw [show t = ϖ ^ j * ((ϖ ^ j)⁻¹ * t) by rw [mul_inv_cancel_left], localCharacter_mul₅, un _ hw, mul_one, cu_zpow_eq_zpow]

def IsLocallyAdditiveCharacter (θ : (Ad k)ˣ →* ℂ) (v : Pl k) (t b : v.adicCompletion k) : Prop := ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu θ v x = psi (ev v (b * (x.val - 1)))

theorem chars (hl : St_lift) (v : Pl k) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ ε > (0 : ℝ), ∃ θ t b, IsChar θ ∧ (∀ u ≠ v, ∃ e, IsUnramifiedWithValueAt θ u e ∧ ‖e‖ = 1) ∧ IsLocallyAdditiveCharacter θ v t b ∧ ‖t‖ < ε ∧ ‖b‖ * ‖t‖ ^ 2 = c := by
  have hb := adelic_analysis_basis_statement k
  obtain ⟨m, m0, hm⟩ := glob v
  obtain ⟨M, S, hS, hv⟩ := s_ArchimedeanModels_St_exT k {v}
  have hv : v ∈ S := by simpa using hv
  have M1 : ‖(M : v.adicCompletion k)‖ < 1 := by
    simpa using (NumberField.FinitePlace.norm_lt_one_iff_mem k v (M : 𝓞 k)).2 ((hS.2 v).1 hv)
  haveI : CharZero (v.adicCompletion k) := algebraRat.charZero _
  refine ⟨‖(m : v.adicCompletion k)‖, norm_pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'), IsUltrametricDist.norm_natCast_le_one _ _, fun ε ε0 => ?_⟩
  obtain ⟨j, j2, hj⟩ := ((eventually_ge_atTop 2).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) M1).eventually_lt_const (lt_min ε0 one_pos))).exists
  obtain ⟨χ, hχ⟩ := hl.1 M j hS.1 j2
  obtain ⟨N, a, χ', hD, -, hN, r, r0, hr⟩ := hl.2 k M j S χ hS (by omega) hχ
  rw [← norm_pow, ← (hN v hv).1, lt_min_iff] at hj
  have na := Proofs₂.DeepTwistGaussSums.norm_pv_mul_norm_pv_sq_eq_one hD v
  have cv := fun x => Proofs₂.DeepTwistGaussSums.determinantExpansion_val_aux hb (adelicAnalysis_aux_three_holds k 1) hD v x hj.2
  obtain ⟨θ, hθ, h1, h2⟩ := hm (cuH χ' v).toHomUnits r (pv v N.val ^ 2) r0 (MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun hr (D v x))) (pow_ne_zero _ (Proofs₂.DeepTwistGaussSums.idele_component_ne_zero_twist v N))
    fun x hx => Units.ext (by
      rw [norm_pow] at hx
      refine (cv x (hx.trans (pow_le_of_le_one (norm_nonneg _) hj.2.le two_ne_zero))).trans (Proofs₂.DeepTwistGaussSums.psi_ev adelic_analysis_basis_statement adelic_analysis_additive_character v _ ?_)
      rw [norm_mul, ← na]; gcongr)
  refine ⟨θ, pv v N.val, m * pv v a.val, hθ, h2, fun x hx => ?_, hj.1, by rw [norm_mul, mul_assoc, na, mul_one]⟩
  rw [h1 x ((val_one hb _).2 (norm_one_of hb (hx.trans_lt hj.2))), show (((cuH χ' v).toHomUnits x : ℂˣ) : ℂ) = _ from cv x hx, mul_assoc]
  obtain ⟨ρ, h⟩ := s_LocalZetaFunction_St_chr k v
  generalize pv v a.val * _ = y
  clear * - h
  induction m with
  | zero => simpa using (h.one 0 (by simpa using h.pos.le)).symm
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]; exact (h.add _ _).symm

end GeneralLinearForms.EpsilonFactors₂.DeepTwists
