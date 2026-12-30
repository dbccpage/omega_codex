import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x y : Pt} {ψ : AddChar x.K Circle}
def IsAdditiveLinearisation (ψ : AddChar x.K Circle) (α : x.Kˣ →* ℂˣ) (γ : x.Kˣ) : Prop :=
  ∀ u : x.Kˣ, Valued.v ((u : x.K) - 1) ^ 2 ≤ exp (-(cond x α : ℤ)) → (α u : ℂ) = ψ (((u : x.K) - 1) / γ)
lemma st2 (g : GoodPsi x ψ) {dx : Measure x.K} (d : dx.IsAddHaarMeasure) {χ β : x.Kˣ →* ℂˣ} (hχ : Continuous χ)
    (hβ : Continuous β) {γ : x.Kˣ} {R : ℤ} (R0 : 0 < R) (h : ∀ u ∈ PrincipalUnits₅ x.v (-R), (β u : ℂ) = ψ ((u - 1) / γ))
    (h1 : R + cond x χ + 1 ≤ od γ - nPsi x ψ) (h2 : 2 * cond x χ + 2 ≤ od γ - nPsi x ψ) :
    tate x (χ * β) ψ dx = χ γ * tate x β ψ dx := by
  have np := trivial_iff_le_conductor x g
  have c1 : (cond x β : ℤ) = od γ - nPsi x ψ := by
    refine le_antisymm ?_ (not_lt.1 fun lt => ?_)
    · obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (a := od γ - nPsi x ψ) (by omega)
      rw [hB, Nat.cast_le]
      refine cond_le fun u hu => Units.ext ((h u (principalUnits_mono (by omega) hu)).trans ?_)
      rw [np _ |>.2 le_rfl _ (v_div.2 (hu.2.trans (exp_le_exp.2 (by omega))))]; rfl
    · refine absurd ((np (nPsi x ψ + 1)).1 fun z hz => ?_) (by omega)
      obtain ⟨u, hu, e⟩ := exists_principalUnit_sub_one_eq (n := nPsi x ψ + 1 - od γ) (by omega) (z := z * (γ : x.K))
        (v_div.1 (by simpa using hz))
      have := h u (principalUnits_mono (by omega) hu)
      rw [cond_spec hβ u (principalUnits_mono (by omega) hu), e] at this
      exact Circle.ext (by simpa using this.symm)
  obtain ⟨⟨δ, hδ⟩, H⟩ := ClassFieldsTheory.stab x _ _ β g d hβ (by omega)
  obtain ⟨d1, d2⟩ := H δ hδ
  obtain ⟨d2, d3⟩ := d2 χ hχ (by omega)
  have e : χ δ = χ γ := by
    rw [← div_eq_one, ← map_div]
    have o : od (δ / γ) = 0 := by rw [div_eq_mul_inv, completion_ord_mul, ← zpow_neg_one, completion_ord_zpow]; omega
    refine cond_spec hχ _ ⟨mem_completionUnits_iff_valued.1 o, ?_⟩
    by_cases e : δ / γ = 1
    · simp [e]
    let w : x.Kˣ := Units.mk0 (((δ / γ : x.Kˣ) : x.K) - 1) fun h => e (Units.ext (sub_eq_zero.1 h))
    obtain ⟨R', r1, r2, r3⟩ : ∃ R' : ℤ, R ≤ R' ∧ cond x β ≤ 2 * R' ∧ R' + cond x χ ≤ cond x β :=
      ⟨max R ((cond x β + 1) / 2), by omega, by omega, by omega⟩
    have := (np (od δ - od w - R')).1 fun z hz => by
      obtain ⟨u, hu, e⟩ := exists_principalUnit_sub_one_eq (n := -R') (by omega) (z := z * (δ : x.K) / (w : x.K)) (v_div.2 (by
        rw [map_mul, completion_valued_eq_exp_neg_ord₂ δ]
        refine (mul_le_mul_left hz _).trans ?_
        rw [← WithZero.exp_add]; exact exp_le_exp.2 (by omega)))
      have a := (h u (principalUnits_mono (by omega) hu)).symm.trans (hδ u (by
        refine (pow_le_pow_left' hu.2 2).trans ?_
        rw [← WithZero.exp_nsmul]; exact exp_le_exp.2 (by simp; omega)))
      have b : z = (u - 1) / γ - (u - 1) / δ := by
        have := w.ne_zero
        rw [e, ← mul_one z]; simp only [w, Units.val_mk0, Units.val_div_eq_div_val] at this ⊢
        have g := γ.ne_zero
        have d := δ.ne_zero
        have : (δ : x.K) - γ ≠ 0 := fun h => this (by rw [sub_eq_zero.1 h, div_self g, sub_self])
        field_simp
      rw [b, AddChar.map_sub_eq_div, Circle.ext a, div_self']
    exact (completion_valued_eq_exp_neg_ord₂ w).trans_le (exp_le_exp.2 (by omega))
  rw [d3, e]
lemma IsAdditiveLinearisation.od (g : GoodPsi x ψ) {α : x.Kˣ →* ℂˣ} {γ} (h : IsAdditiveLinearisation ψ α γ) (c : Continuous α) (l : 2 ≤ cond x α) :
    od γ = cond x α + nPsi x ψ := ((ClassFieldsTheory.stab x _ _ α g (psi'.sd x _ g).1 c l).2 γ h).1
lemma stS (l : x.IsLocalExtension y) (g : GoodPsi x ψ) {ψ' : AddChar y.K Circle} (e' : ∀ b, ψ' b = ψ (x.tr y b)) {dy : Measure y.K}
    (d : dy.IsAddHaarMeasure) {χ : y.Kˣ →* ℂˣ} (hχ : Continuous χ) : ∀ᶠ N : ℕ in atTop, ∀ (α : x.Kˣ →* ℂˣ) (β : y.Kˣ →* ℂˣ),
    Continuous α → Continuous β → N ≤ cond x α → (∀ (a : x.Kˣ) (b : y.Kˣ), (a : x.K) = x.nm y b → β b = α a) →
    ∀ γ γ', IsAdditiveLinearisation ψ α γ → Up x y γ γ' → tate y (χ * β) ψ' dy = χ γ' * tate y β ψ' dy := by
  filter_upwards [eventually_ge_atTop (2 * (cond y χ + 1 + (nPsi y ψ').natAbs + (nPsi x ψ).natAbs))]
    with N hN α β hα hβ h1 n γ γ' h u
  have h0 := h.od g hα (by omega)
  have o := order_eq_ramificationIndex_mul l u
  have est := valued_nm_one_add_sub_tr_le l ((cond x α + 1) / 2)
  have e0 : (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) ≠ 0 := by
    obtain ⟨-, f, -, -, -, a, b⟩ := weil.sub x y l
    rw [← l.2] at b
    exact left_ne_zero_of_mul (b.symm.trans_ne a.1)
  generalize (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) = e at o est e0
  generalize hr : (cond x α + 1) / 2 = r at est
  have e1 : (1 : ℤ) ≤ e := by omega
  refine st2 (X.good_tr l g e') d hχ hβ (R := e * r) (mul_pos (by omega) (by omega)) (fun b hb => ?_) ?_ ?_
  · obtain ⟨N, hN⟩ := exists_localNorm_hom l
    obtain ⟨a1, a2⟩ := est _ hb.2
    rw [add_sub_cancel, ← hN] at a1
    have a3 : Valued.v ((N b : x.K) - 1) ≤ exp (-(r : ℤ)) := by
      rw [← sub_add_cancel (_ - 1) (x.tr y (b - 1))]
      exact Valuation.map_add_le _ (a1.trans (exp_le_exp.2 (by omega))) a2
    rw [n _ _ (hN b), h _ ((pow_le_pow_left' a3 2).trans (by
      rw [← WithZero.exp_nsmul]; exact exp_le_exp.2 (by simp; omega))), e', tr_div l u,
      ← sub_add_cancel ((N b : x.K) - 1) (x.tr y (b - 1)), add_div, AddChar.map_add_eq_mul,
      (trivial_iff_le_conductor x g _).2 le_rfl _ (v_div.2 (a1.trans (exp_le_exp.2 (by omega)))), one_mul]
  · rw [o, h0]; nlinarith [mul_le_mul_of_nonneg_right e1 (show (0 : ℤ) ≤ cond x α - r + nPsi x ψ by omega),
      show (cond y χ + 1 + nPsi y ψ' : ℤ) ≤ cond x α - r + nPsi x ψ by omega]
  · rw [o, h0]; nlinarith [mul_le_mul_of_nonneg_right e1 (show (0 : ℤ) ≤ cond x α + nPsi x ψ by omega),
      show (2 * cond y χ + 2 + nPsi y ψ' : ℤ) ≤ cond x α + nPsi x ψ by omega]
lemma exists_continuous_norm_unitsHom (h : x.IsLocalExtension y) : ∃ n : y.Kˣ →* x.Kˣ, Continuous n ∧ ∀ b, (n b : x.K) = x.nm y b := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  let _ := f.toAlgebra
  exact ⟨Units.map (Algebra.norm x.K), Continuous.units_map _ hf.continuous_completion_norm₂, fun b => (localNorm_eq₂ h.1 hf b).symm⟩
lemma proj (l : x.IsLocalExtension y) (η : y.Kˣ →* ℂˣ) (α : x.Kˣ →* ℂˣ) {n : y.Kˣ →* x.Kˣ} (hn : ∀ b, (n b : x.K) = x.nm y b) :
    induceCharacter x.W y.W (chQ y (η * α.comp n)) = induceCharacter x.W y.W (chQ y η) * chQ x α := by
  funext g
  by_cases hg : g ∈ x.W
  swap; · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  simp only [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, Pi.mul_apply]
  have := weilGroup_subgroupOf_finiteIndex l
  have : Fintype (x.W ⧸ y.W.subgroupOf x.W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have e : weilReciprocityMap x (t.out⁻¹ * ⟨g, hg⟩ * t.out) = weilReciprocityMap x ⟨g, hg⟩ := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  generalize (t.out⁻¹ * ⟨g, hg⟩ * t.out : x.W) = w at e
  by_cases h2 : (w : G) ∈ y.W
  · have := rec_norm classFieldTheory_of_reciprocity x y l w ⟨w, h2⟩ rfl
    rw [← hn, Units.val_inj, e] at this
    simp only [chQ, subgroupExtendByZero_of_mem₂ _ h2, subgroupExtendByZero_of_mem₂ _ hg, MonoidHom.mul_apply, MonoidHom.comp_apply, ← this, Units.val_mul]
  · simp only [chQ, subgroupExtendByZero_of_not_mem _ h2, zero_mul]
end LocalCoefficients.Stab
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ : x.Kˣ →* ℂˣ} {m : ℕ} {γ : x.Kˣ}
def U (m : ℤ) (u : x.K) : Prop := Valued.v (u - 1) ≤ exp (-m)
lemma U.val {m : ℤ} {u : x.K} (h : U m u) (m0 : 0 < m) : Valued.v u = 1 := by
  simpa using (add_eq_iff (a := (1 : x.K)) (exp_lt h (n := 0) (by omega))).2 (map_one _)
lemma U.ne {m : ℤ} {u : x.K} (h : U m u) (m0 : 0 < m) : u ≠ 0 := fun e => by simpa [e] using h.val m0
lemma U.mul {m : ℤ} {u w : x.K} (h : U m u) (m0 : 0 < m) : U m (u * w) ↔ U m w := by
  rw [U, show u * w - 1 = u * (w - 1) + (u - 1) by ring, add_le_iff h, map_mul, h.val m0, one_mul, U]
lemma U.one {m : ℤ} : U m (1 : x.K) := by simp [U]
lemma U.inv {m : ℤ} {u : x.K} (h : U m u) (m0 : 0 < m) : U m u⁻¹ :=
  (h.mul m0).1 (by rw [mul_inv_cancel₀ (h.ne m0)]; exact U.one)
lemma U.mono {m k : ℤ} {u : x.K} (h : U m u) (l : k ≤ m) : U k u := le_trans h (exp_le_exp.2 (by omega))
lemma U.od {m : ℤ} {u : x.Kˣ} (h : U m (u : x.K)) (m0 : 0 < m) : od u = 0 := completion_ord_eq_iff.2 (h.val m0)
def fU (χ : x.Kˣ →* ℂˣ) (m : ℤ) (u : x.K) : ℂ := if U m u then cz χ u else 0
lemma characterFunction_unit_mul {m : ℤ} {u : x.Kˣ} (h : U m (u : x.K)) (m0 : 0 < m) (y) : fU χ m (u * y) = (χ u : ℂ)⁻¹ * fU χ m y := by
  simp only [fU, h.mul m0, invCharacterExtendZero_mul, mul_ite, mul_zero]
lemma fU_eq_ind_mul_sh {m : ℤ} (m0 : 0 < m) (y) : fU χ m y = ind (-m) (y - 1) * sh χ 0 y := by
  by_cases a : U m y
  · rw [fU, if_pos a, ind, if_pos (show _ ≤ _ from a), sh, if_pos (show Valued.v y = exp 0 from a.val m0), one_mul]
  · rw [fU, if_neg a, ind, if_neg (show ¬ _ ≤ _ from a), zero_mul]
lemma Lv_fU (c : Continuous χ) {m : ℤ} (m0 : 0 < m) : HasSupportAndPeriodLevel (m + cond x χ + 1) (fU χ m) := ⟨fun y h hh => by
  simp only [fU_eq_ind_mul_sh m0, ind, add_sub_right_comm, add_le_iff (hh.trans (exp_le_exp.2 (show _ ≤ -m by omega)))]
  rw [((hasSupportAndPeriodLevel_characterFunction_int c 0).mono (n := m + cond x χ + 1) (by simp; omega)).1 y h hh], fun y h => by
  unfold fU at h; split_ifs at h with a
  · rw [a.val m0, ← exp_zero]; exact exp_le_exp.2 (by omega)
  · exact absurd rfl h⟩
structure Dat (ψ : AddChar x.K Circle) (χ : x.Kˣ →* ℂˣ) (m : ℕ) (γ : x.Kˣ) : Prop where
  g : GoodPsi x ψ
  c : Continuous χ
  m0 : 0 < m
  l : 2 * m ≤ cond x χ
  h : IsAdditiveLinearisation ψ χ γ
lemma Dat.od (D : Dat ψ χ m γ) : od γ = cond x χ + nPsi x ψ := D.h.od D.g D.c (by have := D.m0; have := D.l; omega)
lemma good_inv (g : GoodPsi x ψ) : GoodPsi x ψ⁻¹ := ⟨g.1.comp continuous_neg, fun e => g.2 (inv_eq_one.1 e)⟩
lemma Dat.inv (D : Dat ψ χ m γ) : Dat ψ⁻¹ χ⁻¹ m γ := ⟨good_inv D.g, D.c.inv, D.m0, cond_inv.symm ▸ D.l, fun u hu => by
  rw [cond_inv] at hu
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, D.h u hu, AddChar.inv_apply', Circle.coe_inv]⟩
variable [dx.IsAddHaarMeasure]
lemma loc (D : Dat ψ χ m γ) {f : x.K → ℂ} (hf : Integrable f dx)
    (e : ∀ u : x.Kˣ, U m (u : x.K) → ∀ y, f (u * y) = (χ u : ℂ)⁻¹ * f y) : ∫ y, f y * ψ y ∂dx =
    ∫ y, f y * ψ y * ind (nPsi x ψ + (cond x χ + 1 : ℤ) / 2) (y - (γ : x.K)⁻¹) ∂dx := by
  have := D.m0
  have := D.l
  set b : ℤ := (cond x χ + 1 : ℤ) / 2 with hb
  have := fourierInversion_fubini D.g (int_psi D.g hf continuous_id') (-b) (γ : x.K)⁻¹
  have e1 : ∀ z, ind (-b) z * ∫ y, f y * ψ y * ψ (z * (y - (γ : x.K)⁻¹)) ∂dx =
      ind (-b) z * ∫ y, f y * ψ y ∂dx := fun z => by
    unfold ind; split_ifs with hz
    swap; · simp
    obtain ⟨u, e1, hu⟩ := ex_unit (exp_lt hz (n := 0) (by omega))
    have e' : (u : x.K) - 1 = z := by rw [e1]; ring
    have k := int_mul (dx := dx) u fun y => f y * ψ y
    have hU : U b (u : x.K) := by rw [U, e']; exact hz
    rw [hU.od (by omega), zpow_zero, one_mul] at k
    rw [← k]; congr 2; funext y
    rw [e u (hU.mono (by omega)), D.h u (sq_le.2 hU), e', e1, add_mul, one_mul, mul_sub, AddChar.map_add_eq_mul,
      AddChar.map_sub_eq_div, div_eq_mul_inv z]
    push_cast; ring
  simp only [e1, integral_mul_const, int_ind, sub_neg_eq_add, id] at this
  exact mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero _ (q_ne x)) vol_ne) this
omit [dx.IsAddHaarMeasure] in
lemma Dat.near (D : Dat ψ χ m γ) {y : x.K} (h : Valued.v (y - (γ : x.K)⁻¹) ≤ exp (nPsi x ψ + (cond x χ + 1 : ℤ) / 2)) :
    U m ((γ : x.K) * y) := by
  have := D.od
  have := D.l
  rw [U, show (γ : x.K) * y - 1 = γ * (y - (γ : x.K)⁻¹) by simp [mul_sub]]
  exact mul_le_exp (completion_valued_eq_exp_neg_ord₂ γ).le h (by omega)
def kap (dx : Measure x.K) (ψ : AddChar x.K Circle) (χ : x.Kˣ →* ℂˣ) (m : ℕ) (γ : x.Kˣ) : ℂ :=
  ∫ u, fU χ m u * ψ (u / γ) ∂dx
lemma gauss (D : Dat ψ χ m γ) (b : x.K) : ∫ u, fU χ m u * ψ (u * b) ∂dx = fU χ⁻¹ m ((γ : x.K) * b) * kap dx ψ χ m γ := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  by_cases h : U m ((γ : x.K) * b)
  · obtain ⟨t, ht⟩ : ∃ t : x.Kˣ, (t : x.K) = γ * b := ⟨Units.mk0 _ (h.ne m0), rfl⟩
    rw [← ht] at h
    have k := int_mul (dx := dx) t fun u => fU χ m u * ψ (u / γ)
    rw [h.od m0, zpow_zero, one_mul] at k
    rw [kap, ← k, ← ht, fU, if_pos h, invCharacterExtendZero_coe, ← integral_const_mul]
    congr 1; funext u
    rw [characterFunction_unit_mul h m0, show (t : x.K) * u / γ = u * b by rw [ht]; field_simp, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]; field_simp
  rw [fU, if_neg h, zero_mul]
  by_cases b0 : b = 0
  · have := D.l
    obtain ⟨u, h1, h2, h3⟩ : ∃ u : x.Kˣ, Valued.v (u : x.K) = 1 ∧ U (cond x χ - 1) (u : x.K) ∧ χ u ≠ 1 := by
      by_contra! e; exact not_tr (χ := χ) (by omega) e
    refine integral_eq_zero_of_unit_equivariant h1 (c := (χ u : ℂ)⁻¹) (fun y => ?_) (by simpa using h3)
    rw [characterFunction_unit_mul (h2.mono (by omega)) m0, b0]; simp
  lift b to x.Kˣ using Ne.isUnit b0
  have k := int_mul (dx := dx) b fun y => fU χ m ((b⁻¹ : x.Kˣ) * y) * ψ y
  simp only [Units.inv_mul_cancel_left] at k
  simp only [mul_comm _ (b : x.K)]
  rw [k, loc D ((Lv_fU D.c m0).scale b⁻¹).int fun u hu y => by rw [mul_left_comm, characterFunction_unit_mul hu m0]]
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun y => ?_))
  simp only [fU, ind]; split_ifs with a a'
  · refine absurd ((U.mul a m0).1 ?_) h
    rw [show ((b⁻¹ : x.Kˣ) : x.K) * y * ((γ : x.K) * b) = (γ : x.K) * y by simp; field_simp]; exact D.near a'
  all_goals simp
lemma tate_kap (D : Dat ψ χ m γ) : tate x χ ψ dx = (x.q : ℂ) ^ od γ * χ γ * kap dx ψ χ m γ := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  have := D.l
  have k := int_mul (dx := dx) γ fun u => fU χ m u * ψ (u / γ)
  simp only [mul_div_cancel_left₀ _ γ.ne_zero] at k
  rw [mul_right_comm, kap, ← k, tate_ram (by omega), ← D.od,
    loc D (hasSupportAndPeriodLevel_characterFunction_int D.c _).int fun u hu y => by rw [sh_mul, hu.od m0, add_zero],
    loc D ((Lv_fU D.c m0).scale γ).int fun u hu y => by rw [mul_left_comm, characterFunction_unit_mul hu m0], ← integral_mul_const]
  congr 1; funext y
  unfold ind; split_ifs with a
  swap; · simp
  have u := D.near a
  rw [fU, if_pos u, invCharacterExtendZero_mul, sh, if_pos (by simpa using (mul_eq_iff (completion_valued_eq_exp_neg_ord₂ γ) (n := 0)).1 (u.val m0))]
  field_simp
lemma kap_inv (D : Dat ψ χ m γ) : (x.q : ℂ) ^ od γ * kap dx ψ χ m γ * kap dx ψ⁻¹ χ⁻¹ m γ =
    (x.q : ℂ) ^ nPsi x ψ * (dx.real x.O : ℝ) ^ 2 := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  have l := D.l
  have o := D.od
  have := fourierInversion_fubini (dx := dx) D.g (Lv_fU D.c m0).int (od γ) 1
  have k := int_mul (dx := dx) γ fun u => fU χ⁻¹ m u * ψ⁻¹ (u / γ)
  simp only [mul_div_cancel_left₀ _ γ.ne_zero] at k
  have e1 : ∀ z, ind (od γ) z * ∫ y, fU χ m y * ψ (z * (y - 1)) ∂dx =
      fU χ⁻¹ m ((γ : x.K) * z) * ψ⁻¹ z * kap dx ψ χ m γ := fun z => by
    have : ∀ y, fU χ m y * ψ (z * (y - 1)) = fU χ m y * ψ (y * z) / ψ z := fun y => by
      rw [mul_sub, mul_one, AddChar.map_sub_eq_div, Circle.coe_div, mul_comm z, mul_div_assoc]
    simp only [this]
    rw [integral_div, gauss D, AddChar.inv_apply', Circle.coe_inv]
    generalize kap dx ψ χ m γ = κ
    unfold fU; split_ifs with a
    · rw [ind, if_pos (by simpa using ((mul_eq_iff (completion_valued_eq_exp_neg_ord₂ γ) (n := 0)).1 (a.val m0)).le)]; ring
    · simp
  have e2 : ∀ y, fU χ m y * ind (nPsi x ψ - od γ) (y - 1) = ind (nPsi x ψ - od γ) (y - 1) := fun y => by
    unfold ind; split_ifs with a
    swap; · simp
    have u : U (cond x χ) y := a.trans (exp_le_exp.2 (by omega))
    lift y to x.Kˣ using (u.ne (by omega)).isUnit
    rw [fU, if_pos (u.mono (by omega)), invCharacterExtendZero_coe, tr_cond D.c y (u.val (by omega)) u]; simp
  simp only [e1, e2, integral_mul_const, k, integral_sub_right_eq_self (ind (x := x) _), int_ind] at this
  rw [mul_right_comm, kap, this, zpow_sub₀ (q_ne x)]
  have := zpow_ne_zero (od γ) (q_ne x)
  field_simp
lemma int_inv {h : x.K → ℂ} {m : ℤ} (m0 : 0 < m) (c : Continuous h) (s : ∀ y, h y ≠ 0 → U m y) :
    ∫ u, h u⁻¹ ∂dx = ∫ u, h u ∂dx := by
  have cp : IsCompact {y : x.K | Valued.v y ≤ exp 0} := cpt_le x 0
  obtain ⟨C, hC⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  have i : Integrable (fun u : x.K => ind (-m) (u - 1)) dx := (hasLevel_indicator₂ (-m)).int.comp_sub_right 1
  have iU : ∀ u : x.K, ind (-m) (u - 1) = if U m u then 1 else 0 := fun u => if_congr Iff.rfl rfl rfl
  have I : Integrable (Function.uncurry fun u w : x.K => ind (-m) (u - 1) * h (w * u⁻¹)) (dx.prod dx) := by
    refine ((i.mul_prod i).norm.const_mul C).mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
    · have h1 : Measurable fun p : x.K × x.K => ind (-m) (p.1 - 1) :=
        (hasLevel_indicator₂ (-m)).cont.measurable.comp (measurable_fst.sub_const 1)
      have h2 : Measurable fun p : x.K × x.K => h (p.2 * p.1⁻¹) := c.measurable.comp (measurable_snd.mul measurable_fst.inv)
      exact h1.mul h2
    · simp only [Function.uncurry, iU]
      by_cases z : h (p.2 * p.1⁻¹) = 0
      · have := (norm_nonneg _).trans (hC 1 (by simp)); rw [z, mul_zero, norm_zero]; positivity
      by_cases a : U m p.1
      · rw [if_pos a, if_pos (((a.inv m0).mul m0).1 (mul_comm p.2 _ ▸ s _ z))]
        simpa using hC _ ((s _ z).val m0).le
      · simp [a]
  have := integral_integral_swap I
  have e1 : ∀ u, ∫ w, ind (-m) (u - 1) * h (w * u⁻¹) ∂dx = ind (-m) (u - 1) * ∫ w, h w ∂dx := fun u => by
    rw [integral_const_mul, iU]; split_ifs with a
    swap; · simp
    lift u to x.Kˣ using (a.ne m0).isUnit
    have k := int_mul (dx := dx) u⁻¹ h
    rw [U.od (m := m) (by simpa using a.inv m0) m0] at k
    simpa [mul_comm] using k
  have e2 : ∀ w, ∫ u, ind (-m) (u - 1) * h (w * u⁻¹) ∂dx = ind (-m) (w - 1) * ∫ u, h u⁻¹ ∂dx := fun w => by
    have : ∀ u, ind (-m) (u - 1) * h (w * u⁻¹) = ind (-m) (w - 1) * h (w * u⁻¹) := fun u => by
      by_cases z : h (w * u⁻¹) = 0
      · simp [z]
      have a := s _ z
      have u0 : u ≠ 0 := fun e => a.ne m0 (by simp [e])
      rw [iU, iU, ← a.mul m0 (w := u), inv_mul_cancel_right₀ u0]
    simp only [this]
    rw [integral_const_mul, iU]; split_ifs with a
    swap; · simp
    lift w to x.Kˣ using (a.ne m0).isUnit
    have k := int_mul (dx := dx) w⁻¹ fun u => h u⁻¹
    rw [U.od (m := m) (by simpa using a.inv m0) m0] at k
    simpa [mul_comm] using k
  simp only [e1, e2, integral_mul_const, integral_sub_right_eq_self (ind (x := x) _), int_ind] at this
  exact (mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero _ (q_ne x)) vol_ne) this).symm
lemma gauss' (D : Dat ψ χ m γ) (b : x.K) : ∫ u, fU χ⁻¹ m u * ψ (b / u) ∂dx = fU χ⁻¹ m ((γ : x.K) * b) * kap dx ψ χ m γ := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  rw [← gauss D, ← int_inv (h := fun u => fU χ m u * ψ (u * b)) m0 ((Lv_fU D.c m0).cont.fun_mul
    ((continuous_additiveCharacter₃ D.g).comp' (continuous_mul_const b)))
    fun y hy => by_contra fun e => hy (by simp [fU, e])]
  congr 1; funext u
  rw [div_eq_inv_mul]; congr 1
  by_cases a : U m u
  · lift u to x.Kˣ using (a.ne m0).isUnit
    rw [fU, fU, if_pos a, if_pos (a.inv m0), ← Units.val_inv_eq_inv_val, invCharacterExtendZero_coe, invCharacterExtendZero_coe]; simp
  · rw [fU, fU, if_neg a, if_neg fun e => a (by simpa using e.inv m0)]
end LocalCoefficients.Stab
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ}
def VirtualCharacterHasDet (g : x.W) (θ : G → ℂ) (d : ℂ) : Prop := ∃ A B p p', Eig A p ∧ Eig B p' ∧ p' ≠ 0 ∧
  (∀ k : ℕ, θ (g ^ k) = A k - B k) ∧ p = d * p'
lemma eigenvalues_character_pow_det (σ : x.W →* Mat n ℂ) (g : x.W) : Eig (fun k => ch σ (g ^ k)) (σ g).det :=
  let ⟨M, a, b⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.dt_character_det σ g; ⟨M, fun k => (a k).symm, b⟩
lemma val_tw (g : GoodPsi x ψ) {θ z} (v : Val x ψ θ z) : ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
    ∀ w : x.W, IsAdditiveLinearisation ψ α (weilReciprocityMap x w) → ∃ d, Val x ψ (θ * chQ x α) d ∧ VirtualCharacterHasDet w θ d := by
  refine v.induct (fun θ _ => ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
    ∀ w : x.W, IsAdditiveLinearisation ψ α (weilReciprocityMap x w) → ∃ d, Val x ψ (θ * chQ x α) d ∧ VirtualCharacterHasDet w θ d) ?_ ?_ ?_ ?_
  · rintro y χ χ' ψ' dy ⟨l, c, c', e, d⟩
    filter_upwards [stS l g e d c, stS l g e d c'] with N h h' α hα hN w hw
    obtain ⟨m, mc, hm⟩ := exists_continuous_norm_unitsHom l
    obtain ⟨f, hf, uf⟩ := F.ext x y l
    have u : Up x y (weilReciprocityMap x w) (Units.map f.toMonoidHom (weilReciprocityMap x w)) := fun f' h => by rw [uf f' h]; rfl
    generalize Units.map f.toMonoidHom (weilReciprocityMap x w) = b at u
    have cβ : Continuous (α.comp m) := hα.comp mc
    have nn : ∀ (a : x.Kˣ) (b : y.Kˣ), (a : x.K) = x.nm y b → α.comp m b = α a := fun a b e => by
      rw [← hm, Units.val_inj] at e; rw [e]; rfl
    obtain ⟨c0, c00, H⟩ := exists_det_induced_local_eq_mul classFieldTheory_of_reciprocity (globVer classFieldTheory_of_reciprocity wa openSub) l w
    have := Val.gen g (χ := χ * α.comp m) (χ' := χ' * α.comp m) ⟨l, c.mul cβ, c'.mul cβ, e, d⟩
    rw [proj l _ _ hm, proj l _ _ hm, ← sub_mul, h α _ hα cβ hN nn _ _ hw u, h' α _ hα cβ hN nn _ _ hw u,
      mul_div_mul_right _ _ (tateNe _ _ _ _ (good_tr l g e) d cβ)] at this
    exact ⟨_, this, _, _, _, _, H χ c b u, H χ' c' b u, by simp [c00], fun k => rfl, by field_simp⟩
  · exact .of_forall fun _ _ _ _ _ _ => ⟨1, by simpa using Val.zero, 0, 0, 1, 1, eig_zero, eig_zero, one_ne_zero,
      by simp, by simp⟩
  · intro a _ c _ h h'
    filter_upwards [h, h'] with N h h' α hα hN w hw
    obtain ⟨d, v, A, B, p, p', a1, a2, a3, a4, a5⟩ := h α hα hN w hw
    obtain ⟨d', v', A', B', q, q', b1, b2, b3, b4, b5⟩ := h' α hα hN w hw
    exact ⟨d * d', add_mul a c _ ▸ v.add v', _, _, _, _, a1.add b1, a2.add b2, mul_ne_zero a3 b3,
      fun k => by simp only [Pi.add_apply, a4, b4]; ring, by rw [a5, b5]; ring⟩
  · intro a _ h
    filter_upwards [h] with N h α hα hN w hw
    obtain ⟨d, v, A, B, p, p', a1, a2, a3, a4, a5⟩ := h α hα hN w hw
    have := v.ne
    exact ⟨d⁻¹, neg_mul a _ ▸ v.neg, _, _, _, _, a2, a1, a5 ▸ mul_ne_zero this a3,
      fun k => by simp only [Pi.neg_apply, a4]; ring, by rw [a5]; field_simp⟩
lemma triv_mul (α : x.Kˣ →* ℂˣ) : WeilDeligneTheory.triv x.W * chQ x α = chQ x α := funext fun g => by
  by_cases h : g ∈ x.W
  · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ h]
  · simp [chQ, subgroupExtendByZero_of_not_mem _ h]
lemma val_nsmul {θ z} (v : Val x ψ θ z) (k : ℕ) : Val x ψ (k • θ) (z ^ k) := by
  induction k with
  | zero => simpa using Val.zero
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.add v
lemma isCharacter_twist {σ : x.W →* Mat n ℂ} (h : Smooth σ) {α : x.Kˣ →* ℂˣ} (c : Continuous α) :
    IsCh x.k x.P n (ch σ * chQ x α) := by
  simpa using ((isWeilCharacter_iff.1 ⟨σ, h, rfl⟩).mul (isWeilCharacter_iff.1 (isCh_one_chQ_of_continuous classFieldTheory_of_reciprocity c))).isWeilCharacter₂
theorem deligne_epsilon_twist_eq_det_mul_tate_pow (g : GoodPsi x ψ) {σ : x.W →* Mat n ℂ} (h : Smooth σ) : ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ,
    Continuous α → N ≤ cond x α → ∀ w : x.W, IsAdditiveLinearisation ψ α (weilReciprocityMap x w) → ∀ dx : Measure x.K, dx.IsAddHaarMeasure →
    deligneEpsilon x ψ dx (ch σ * chQ x α) = (σ w).det * tate x α ψ dx ^ n := by
  obtain ⟨z, v⟩ := ex_val classFieldTheory_of_reciprocity brauer0 g (⟨σ, h, rfl⟩ : IsCh x.k x.P n (ch σ))
  filter_upwards [val_tw g v] with N H α c hN w hw dx d
  obtain ⟨e, v, A, B, p, p', a1, a2, a3, a4, a5⟩ := H α c hN w hw
  have t : Eig (fun k : ℕ => n • WeilDeligneTheory.triv x.W (w ^ k)) (1 ^ n) := Eig.nsmul ⟨{1}, fun k => by
    simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ (pow_mem w.2 k)], by simp⟩ n
  have := ((eigenvalues_character_pow_det σ w).add a2).uniq ((a1.add t).congr fun k => by
    have := a4 k
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at this ⊢
    linear_combination this)
  rw [a5, one_pow, mul_one] at this
  obtain rfl := mul_right_cancel₀ a3 this
  have v1 := Val.gen g (χ := α) (χ' := 1) (ψ' := ψ) (dy := dx) ⟨⟨le_rfl, rfl⟩, c, c1 x, fun b => by rw [tr_self], d⟩
  rw [ind_self (isCh_one_chQ_of_continuous classFieldTheory_of_reciprocity c), ind_self (isCh_one_chQ_of_continuous classFieldTheory_of_reciprocity (c1 x)), ← triv_eq] at v1
  have v2 := v.add (val_nsmul v1 n)
  rw [sub_mul, smul_mul_assoc, triv_mul, smul_sub, sub_add_sub_cancel] at v2
  have := tateNe _ _ _ _ g d (c1 x)
  rw [eps_eq classFieldTheory_of_reciprocity (E.isEps deligne41) g d (isCharacter_twist h c) v2, div_pow]; field_simp
lemma epsilon_parameter_eq_epsilon_mul_norm (g : GoodPsi x ψ) {θ} (h : IsCh x.k x.P n θ) (s : ℂ) :
    epsPsi x ψ (parameterOfCharacter x θ) s = deligneEpsilon x ψ (sd x ψ) (θ * nrm x.k x.P s) := by
  conv_rhs => rw [← (isWeilCharacter_iff.1 h).dec weil, ← Multiset.sum_map_mul_right]
  refine .trans ?_ (E.eps0_multiset_sum deligne41 g (psi'.sd x ψ g).1 (dec x.k x.P θ)
    (θ := fun a => a.1.1 * nrm x.k x.P a.2 * nrm x.k x.P s) fun a => ((E.ch_of_irreducible a.1).tw _).tw _).2.symm
  rw [epsPsi, parameterOfCharacter, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, indecomposableEpsilon, seg, Finset.range_zero, Finset.prod_empty, ite_self, mul_one, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, zero_div, add_zero, sub_zero]
  rw [add_comm s, nrm_add weil, mul_assoc]
theorem eps_stab (g : GoodPsi x ψ) {σ : x.W →* Mat n ℂ} (h : Smooth σ) {ω : x.Kˣ →* ℂˣ}
    (hω : ∀ w, (σ w).det = ω (weilReciprocityMap x w)) : ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
    ∀ γ, IsAdditiveLinearisation ψ α γ → ∀ s, epsPsi x ψ (parameterOfCharacter x (ch σ * chQ x α)) s = ω γ * tate x (α * E.om x s) ψ (sd x ψ) ^ n := by
  filter_upwards [deligne_epsilon_twist_eq_det_mul_tate_pow g h, eventually_ge_atTop 1] with N H N1 α c hN γ hγ s
  obtain ⟨w, rfl⟩ := rec_surj classFieldTheory_of_reciprocity x γ
  rw [epsilon_parameter_eq_epsilon_mul_norm g (isCharacter_twist h c), mul_assoc, ← E.character_mul_normQuasicharacter (rec' classFieldTheory_of_reciprocity weil), H _ (c.mul (E.continuous_normQuasicharacter s)) (by rwa [E.conductor_mul_normQuasicharacter]) w
    (fun u hu => ?_) _ (psi'.sd x ψ g).1, hω]
  rw [E.conductor_mul_normQuasicharacter] at hu
  have : od u = 0 := by
    have := (ClassFieldsTheory.H.add_eq_iff (a := (1 : x.K)) (ClassFieldsTheory.H.exp_lt (ClassFieldsTheory.H.sq_le.1 hu) (n := 0) (by omega))).2 (map_one _)
    rw [add_sub_cancel] at this
    exact completion_ord_eq_iff.2 this
  rw [MonoidHom.mul_apply, Units.val_mul, hγ u hu, coe_normCharacter_eq_cpow, this]; simp
theorem L_stab {σ : x.W →* Mat n ℂ} (h : Smooth σ) : ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
    ∀ s, ParameterLFactorInv (parameterOfCharacter x (ch σ * chQ x α)) s = 1 := by
  obtain ⟨M, fd, hM⟩ := id h
  let S : Subgroup x.Kˣ := ((LocalInertiaGroup x.k x.P ⊓ Gal M).subgroupOf x.W).map (weilReciprocityMap x)
  have hl : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal M → (QuotientGroup.mk' S).comp (weilReciprocityMap x) g = 1 := fun g a b =>
    (QuotientGroup.eq_one_iff (weilReciprocityMap x g)).2 ⟨g, Subgroup.mem_subgroupOf.2 ⟨a, b⟩, rfl⟩
  obtain ⟨η, ⟨t, ht, a⟩, b⟩ := fac_rec classFieldTheory_of_reciprocity (A := x.Kˣ ⧸ S) _ M hl
  obtain ⟨m, hm⟩ := exists_principalUnits_subset ht
  filter_upwards [eventually_gt_atTop m.natAbs] with N hN α c l s
  obtain ⟨w, hw, e⟩ : ∃ w : x.W, (w : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal M ∧ α (weilReciprocityMap x w) ≠ 1 := by
    by_contra! e
    refine absurd (cond_le (χ := α) (n := m.natAbs) fun u hu => ?_) (by omega)
    obtain ⟨w, rfl⟩ := rec_surj classFieldTheory_of_reciprocity x u
    obtain ⟨w', h1, h2⟩ := (QuotientGroup.eq_one_iff _).1 ((b w).symm.trans (a _ (hm (principalUnits_mono (by omega) hu))))
    exact h2 ▸ e w' h1
  rw [ParameterLFactorInv, parameterOfCharacter, Multiset.map_map]
  refine Multiset.prod_eq_one fun _ hz => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
  refine if_neg fun u : IsUnramifiedIrreducible a.1 => e ?_
  have D := (isWeilCharacter_iff.1 (isCharacter_twist h c)).dec weil
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons] at D
  obtain ⟨⟨_, τ, -, hτ⟩, -⟩ := E.eps0_multiset_sum deligne41 (psi_good x) (psi'.sd x _ (psi_good x)).1
    ((dec x.k x.P (ch σ * chQ x α)).erase a) (θ := fun a => a.1.1 * nrm x.k x.P a.2) fun a => (E.ch_of_irreducible a.1).tw _
  obtain ⟨T, hT, -⟩ := eigenvalues_character_pow_det τ w
  have : 1 ::ₘ T = Multiset.replicate n (α (weilReciprocityMap x w) : ℂ) := ps_inj fun k => by
    have := congrFun D (w ^ k)
    have i := pow_mem hw k
    have j := hM (w ^ k) i.1 i.2
    rw [hτ, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, u _ i.1, nrm_I weil x _ i.1, show ch τ (w ^ k) = _ from hT k, ch, chQ,
      ← Subgroup.coe_pow, subgroupExtendByZero_coe, subgroupExtendByZero_coe, j] at this
    simpa using this
  exact Units.ext (Multiset.eq_of_mem_replicate (this ▸ Multiset.mem_cons_self _ _)).symm
end LocalCoefficients.Stab
end
end
