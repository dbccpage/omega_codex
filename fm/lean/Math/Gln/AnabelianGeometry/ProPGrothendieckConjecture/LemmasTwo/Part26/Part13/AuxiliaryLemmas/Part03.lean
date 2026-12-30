import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p}
theorem u1_T (sm : H.InertiaFieldSmooth) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {τ m} (lt : HasLogarithmicForm X ζ τ m) : ∃ I : Subgroup X.P, I = X.TowerInertiaSet X.v ∧ X.TowerInertiaSet X.v ⊆ X.DecompositionSet₂ X.v ∧
    (∀ n, SetSubgroupPairCondition (X.DecompositionSet₂ X.v) (LevelSubgroupAt τ n) ⊤) ∧ ∃ T ∈ I, ¬ (p : ℤ_[p]) ∣ (τ T).toAdd := by
  obtain ⟨y₀, gs⟩ := mk_g1 (X := X)
  obtain ⟨I, hI, -, -, de, -, s, sL, ss⟩ := sm p X X.v y₀ gs
  obtain ⟨-, m1, -, y, km, rfl⟩ := lt
  obtain ⟨T, a, b⟩ : ∃ T ∈ I, ¬ (p : ℤ_[p]) ∣ (τ T).toAdd := by
    by_contra! h
    have yI : y ∈ fx (Qb p) X.T.af I := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
      rw [km.2 ⟨d, trivial⟩, (g2_c1 (z 1).1 _).2 (by simpa using h d o), one_smul]
    have := (ss.2.2.2.2 y yI).2.trans (mul_le_of_le_one_right (X.v.nonneg _) ((u1_D (V := ⊤) X.gd.2.2.2.1 sL).2.trans ss.1.2.1))
    rw [mul_div_assoc, map_mul, map_div₀] at m1
    exact (mul_lt_one_of_nonneg_of_lt_one_left (X.v.nonneg _) (H.val_prime_pos_and_lt_one tower_value_normalized).2 (div_le_one_of_le₀ this (X.v.nonneg _))).ne m1
  refine ⟨I, hI, de, fun n => ⟨le_top, fun u _ => ?_⟩, T, a, b⟩
  obtain ⟨c, e⟩ : (τ T).toAdd ∣ (τ u).toAdd := (PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun o => b ((PadicInt.norm_lt_one_iff_dvd _).1 o)))).dvd
  refine ⟨T ^ c.appr n, de (hI ▸ pow_mem a _), (H.mem_level_iff_pow_dvd₂ _ _ _).2 ?_⟩
  convert (g2_as c n).mul_left (τ T).toAdd using 1
  simp [e]
  ring
theorem u1_of (_ : B.ST) (sm : H.InertiaFieldSmooth) (dd : GoodReductionTowerFrames.DD) (xa : GoodReductionTowerFrames.FrameAuxiliaryStatement) (gm : GoodReductionTowerFrames.SectionAuxiliaryStatement) : U1 := by
  rintro p hp X ζ z k _ ρ rc Y δ r K re - τ m O γ a₀ g φ l h t j e w wL lt γ1 rg g0 ⟨hL, h1, β, b, H, hb, rH, hH⟩ ty w1 rw
  obtain ⟨I, hI, de, on, T, TI, Tp⟩ := u1_T sm z lt
  obtain ⟨ct, m1, ⟨mL, -⟩, y, km, hm⟩ := lt
  have na := X.gd.1
  have t1 := (z 1).1
  have t0 := u1_t0 t1
  have l0 : 0 < ‖l‖ := (X.v.nonneg _).trans_lt (hH a₀ le_rfl).2.2
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨N, N0, -, TO⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite T
  obtain ⟨B, B1, B2⟩ := eventually_norm_vandermonde_det_primitiveRoot_pow t1 N0.ne' j
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le B1
  have gi := hasBoundedLeadingTerm_pow_of_approx_roots na hp.out.ne_zero g0 fun i o => (rg i i.zero_le).2.trans_lt (by rwa [max_eq_left o, mul_one])
  have gL : g 0 ∈ fx (Qb p) X.T.af ⊤ := (tower_mem_fixedField_iff X.T _ _).2 fun d _ => (tower_mem_fixedField_iff X.T _ _).1 (rg 0 le_rfl).1 d ((T1.H.mem_level_iff_pow_dvd₂ _ _ _).2 (by simp))
  refine ⟨B * e, (eventually_ge_atTop ((j + 1).choose 2 * e)).mono fun A o => ?_⟩
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le o
  obtain ⟨i, hi⟩ : ∃ i, (j + β) * (j + 1) * e + A ≤ p ^ i := ⟨_, (Nat.lt_pow_self hp.out.one_lt).le⟩
  obtain ⟨c, c0, c1, G⟩ := u1_gm xa gm p i (c₀ := max γ 2⁻¹) (by positivity) (max_lt γ1 (by norm_num))
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (B2.and ((u1_ev (p := p) (by positivity) p1 (pow_pos t0 (p * ((j + 1).choose 2 + B)))).and ((eventually_ge_atTop a₀).and
    (u1_ev (p := p) (pow_nonneg c0 (p ^ i)) (pow_lt_one₀ c0 c1 (pow_pos hp.out.pos i).ne') (K := ‖l‖ ^ e * ‖ζ 1 - 1‖ ^ (p * ((j + 1).choose 2 * e + A + B * e)) / max 1 ‖l‖ ^ p ^ i) (by positivity)))))
  refine (eventually_ge_atTop (i + n₀ + 1)).mono fun a o κ hκ => ?_
  obtain ⟨n, rfl⟩ : ∃ n, a = i + (n + 1) := ⟨a - i - 1, by omega⟩
  obtain ⟨e1, e2, e3, e4⟩ := hn (n + 1) (by omega)
  obtain ⟨f1, f2, f3⟩ := hH _ e3
  obtain ⟨b', rfl⟩ := IsAlgClosed.exists_pow_nat_eq l (pow_pos hp.out.pos (n + 1))
  let τ' : (⊤ : OpenSubgroup X.P).toSubgroup →* Multiplicative ℤ_[p] := τ.comp (Subgroup.subtype _)
  have pr := isPrimitiveRoot_pow_appr_of_not_dvd (z (n + 1)).1 (x := (τ' ⟨T, trivial⟩).toAdd) Tp
  have ch := rootOfUnity_pow_appr_character_pow (τ := τ') z (n + 1) N ⟨T, trivial⟩
  generalize hθ : ζ (n + 1) ^ (τ' ⟨T, trivial⟩).toAdd.appr (n + 1) = θ at pr ch
  replace e1 := e1 _ pr
  have fG := (rg (n + 1) (Nat.zero_le _)).1
  have fH := (rH _ e3).1
  have D := fun d θ e => leadingTerm_det_conjugate_powers_on_level (τ := τ') z X.gd.2.2.2.1 km hm m1 (ct.comp continuous_subtype_val) dd rc re n d (θ := θ) e gL (fun d o => (tower_mem_fixedField_iff X.T _ _).1 fG d.1 o) (gi _).2
  have A1 := (D _ _ hθ).1 (pr.ne_one (Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt))
  have A2 := (D _ _ ch).2 j _ b' t _ h w rfl (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (e2.trans_eq e1.symm)) ty (fun d o => (tower_mem_fixedField_iff X.T _ _).1 fH d.1 o) hL wL h1.le w1 f3 rw
  have A3 := u1_mul na (hasBoundedLeadingTerm_refl (y := m ^ p ^ (i + (n + 1))) (by simp [m1]) one_pos) (u1_mul na (u1_pow na A2 e) (u1_pow na A1 A))
  have e5 := u1_z t1 pr
  clear D A1 A2
  simp only [SubmonoidClass.coe_pow] at A3
  generalize (Matrix.vandermonde fun i : Fin (j + 1) => (θ ^ N) ^ i.1).det = κ' at A3 e1
  have q0 : p ^ (n + 1) ≠ 0 := (pow_pos hp.out.pos _).ne'
  have e6 : 1 * ((‖b' ^ p ^ (n + 1)‖ * ‖κ'‖ ^ p ^ (n + 1)) ^ e * (‖θ - 1‖ ^ p ^ (n + 1)) ^ A) = ‖κ‖ ^ p ^ (i + (n + 1)) := by rw [hκ, e1, e5]; ring
  have k0 : 0 < ‖κ ^ p ^ (i + (n + 1))‖ := by rw [norm_pow, hκ]; positivity
  refine ⟨((b' * κ') ^ p ^ (n + 1)) ^ e * ((θ - 1) ^ p ^ (n + 1)) ^ A / κ ^ p ^ (i + (n + 1)), ?_, fun J _ s N' U fv xm xg => ?_⟩
  · rw [norm_div, div_eq_one_iff_eq k0.ne', norm_pow κ, ← e6]
    simp [mul_pow]
  obtain ⟨r, r1, r2, r3⟩ : ∃ r ≥ (1 : ℝ), r ^ p ^ (n + 1) ≤ max 1 ‖b' ^ p ^ (n + 1)‖ ∧ (Fin β → X.v (φ (n + 1)) ≤ r) := by
    by_cases o : X.v (φ (n + 1)) ≤ 1 ∨ β = 0
    · exact ⟨1, le_rfl, by simp, fun i => o.resolve_right (Nat.ne_zero_of_lt i.2)⟩
    push Not at o
    refine ⟨_, o.1.le, le_max_of_le_right (le_trans ?_ (u1_le na ⟨f3, by rw [Algebra.smul_def, map_mul, h1, X.gd.2.1, mul_one]⟩)), fun _ => le_rfl⟩
    rw [map_pow, f1, map_prod]
    simpa [f2] using pow_le_pow_left₀ (X.v.nonneg _) (le_self_pow₀ o.1.le o.2) _
  obtain ⟨M, hM, G⟩ := G p X J (cv X ∘ s) ζ (fun _ => r) N' U z fv.1 fv.2.1 fv.2.2.1 fv.2.2.2.1 (fun j => ⟨(exists_element_for_conjugate_value _).choose_spec.1, by positivity, (fv.2.2.2.2 j).2, (fv.2.2.2.2 j).1⟩) rfl m
  have xM : ∀ ξ, X.v ξ ≤ r → TowerElementBound X ζ s N' U.toSubgroup γ (m * ξ) → ξ ∈ M := fun ξ a o => (hM ξ).2 (mem_frame_set_mono o fun j u => by
    have : max 1 (X.v (m * ξ)) ≤ r := max_le r1 (by rwa [map_mul, m1, one_mul])
    exact ⟨u.trans this, mul_le_mul (le_max_left _ _) this (by positivity) (by positivity)⟩)
  have M1 : 1 ∈ M := xM 1 (by simpa using r1) (by rwa [mul_one])
  have Mg : ∀ d ∈ I, X.T.af d (g (n + 1)) ∈ M := fun d o => xM _ (((de (hI ▸ o) _).trans_le (gi _).1).trans r1) (xg _ (by omega) d (hI ▸ o)).1
  have nm : (LevelSubgroupAt τ (n + 1)).Normal := Subgroup.normal_comap _
  have up := tower_fixedField_top_le X.T (LevelSubgroupAt τ (n + 1))
  have m0 : m ≠ 0 := fun o => by simp [o] at m1
  refine G ((Matrix.of fun a l : Fin (j + 1) => X.T.af ((T ^ N) ^ a.1) (if l = Fin.last j then H (n + 1) else g (n + 1) ^ l.1)).det ^ e * (X.T.af T (g (n + 1)) - g (n + 1)) ^ A) (u1_up M1 hi ?_) ‖κ‖ (n + 1) _ fun a => ⟨?_, hasBoundedLeadingTerm_conjValuation (on (n + 1)) ?_ ?_ ?_ _⟩
  · rw [pow_add, pow_mul]
    refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (u1_det fun a l => ?_) e) (M.pow_mem_pow (sub_mem (Mg T TI) (by simpa using Mg 1 I.one_mem)) A)
    have dI := pow_mem (pow_mem TI N) a.1
    rw [Matrix.of_apply]
    split_ifs
    · rw [f1, map_prod]
      refine u1_up M1 (by simp) (finset_prod_mem_submodule_pow_mul_card (E := 1) _ fun u => ?_)
      rw [pow_one, ← towerAction_mul_apply]
      exact xM _ ((f2 _).trans_le (r3 u)) ((xg _ (by omega) _ (hI ▸ mul_mem dI (hI.ge (hb u).1))).2 e3 (mul_mem (pow_mem TO _) (hb u).2))
    · rw [map_pow (X.T.af _)]
      exact u1_up M1 (by omega) (M.pow_mem_pow (Mg _ dI) _)
  · refine lt_of_pow_lt_pow_left₀ (p ^ (i + (n + 1))) (norm_nonneg _) ?_
    rw [lt_div_iff₀ (by positivity), ← hκ] at e4
    refine lt_of_le_of_lt ?_ e4
    rw [mul_pow, pow_add p, pow_mul, pow_mul']
    gcongr
  · refine pow_mem (mul_mem (pow_mem (up mL) _) (mul_mem (pow_mem ?_ _) (pow_mem (sub_mem (u1_nf nm fG _) fG) _))) _
    rw [Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun l _ => u1_nf nm ?_ _)
    split_ifs
    exacts [fH, pow_mem fG _]
  · exact up (IntermediateField.smul_mem _ (IntermediateField.smul_mem _ (mul_mem (mul_mem (pow_mem mL _) (pow_mem (div_mem (u1_D (V := ⊤) X.gd.2.2.2.1 gL).1 mL) _)) (pow_mem wL _))))
  · rw [e6] at A3
    convert A3 using 1
    · rw [pow_add p]; ring
    · rw [smul_smul, mul_div_cancel₀ _ (norm_pos_iff.1 k0)]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
