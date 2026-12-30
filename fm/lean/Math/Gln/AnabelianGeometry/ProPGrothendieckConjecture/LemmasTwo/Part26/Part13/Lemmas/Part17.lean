import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition RotatesByRootOfOrder)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H
open AbsoluteGrothendieck.L0 (Qb)
section
variable {G : Type} [Group G] {U S I : Subgroup G}
theorem exists_coset_representatives_permuted {J : Set G} (l : J ⊆ U) (h : ∀ u ∈ U, ∃ d ∈ J, d⁻¹ * u ∈ S) (f : S.relIndex U ≠ 0) :
    ∃ b : Fin (S.relIndex U) → G, (∀ i, b i ∈ J) ∧ ∀ u ∈ U, ∃ π : Equiv.Perm _, ∀ i, (b (π i))⁻¹ * u * b i ∈ S := by
  have (q : U ⧸ S.subgroupOf U) : ∃ d, ∃ m : d ∈ J, (⟨d, l m⟩ : U) = q := q.inductionOn fun u => let ⟨d, m, o⟩ := h u u.2; ⟨d, m, QuotientGroup.eq.2 o⟩
  choose b b1 b2 using this
  let e := (Nat.equivFinOfCardPos f).symm
  refine ⟨b ∘ e, fun _ => b1 _, fun u m => ⟨(e.trans (MulAction.toPerm (⟨u, m⟩ : U))).trans e.symm, fun i => ?_⟩⟩
  have := b2 ((⟨u, m⟩ : U) • e i)
  conv_rhs at this => rw [← b2 (e i)]
  show (b (e (e.symm ((⟨u, m⟩ : U) • e i))))⁻¹ * u * b (e i) ∈ S
  rw [e.apply_symm_apply, mul_assoc]
  exact (QuotientGroup.eq.1 this :)
theorem index_subgroupOf_eq_of_cosets_meet (h : ∀ u, ∃ d ∈ I, d⁻¹ * u ∈ S) : (S.subgroupOf I).index = S.index := by
  have : MulAction.IsPretransitive I (G ⧸ S) := (MulAction.isPretransitive_iff_base ((1 : G) : G ⧸ S)).2 fun q => q.inductionOn fun u =>
    let ⟨d, m, o⟩ := h u; ⟨⟨d, m⟩, QuotientGroup.eq.2 (by simpa)⟩
  rw [Subgroup.index, Subgroup.index, ← MulAction.index_stabilizer_of_transitive I ((1 : G) : G ⧸ S)]
  congr
  ext d
  exact (SetLike.ext_iff.1 (MulAction.stabilizer_quotient S) d.1).symm
theorem index_Lv_eq_prime_pow {p : ℕ} [Fact p.Prime] {τ : G →* Multiplicative ℤ_[p]} {t} (h : τ t = ofAdd 1) (a : ℕ) : (LevelSubgroupAt τ a).index = p ^ a := by
  let f := (PadicInt.toZModPow (p := p) a).toAddMonoidHom.toMultiplicative.comp τ
  rw [show LevelSubgroupAt τ a = f.ker from Subgroup.ext fun d => (SetLike.ext_iff.1 (PadicInt.ker_toZModPow a) (τ d).toAdd).symm, Subgroup.index_ker, MonoidHom.range_eq_top.2 fun x => ⟨t ^ x.toAdd.val, toAdd.injective (by simp [f, h])⟩]
  simp
theorem exists_pow_inv_mul_mem_Lv {p : ℕ} [Fact p.Prime] {τ : G →* Multiplicative ℤ_[p]} {t} (h : τ t = ofAdd 1) (a : ℕ) (u : G) : ∃ i : ℕ, (t ^ i)⁻¹ * u ∈ LevelSubgroupAt τ a :=
  ⟨(τ u).toAdd.appr a, (mem_level_iff_pow_dvd₂ ..).2 (by simpa [h, neg_add_eq_sub] using g2_as (τ u).toAdd a)⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem leafData_pow_prime_pow {Y : T.L.Su p} {T : T.L.LocalGaloisTower (Qb p) Y.Q} {v D ζ} {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ r} (h : Lw T v D ζ) (o : IsOpen (O : Set Y.Q)) (j : ℕ) (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r) :
    CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (e ^ p ^ j) (p ^ j * ξ) (v (p ^ j) * r) := by
  have p0 : 0 < v (p ^ j) := by rw [map_pow]; exact pow_pos (val_prime_pos_and_lt_one h.1).1 j
  obtain ⟨s, b⟩ := exists_smooth_fixedField_of_isOpen h o
  obtain ⟨m, l1, l2⟩ := (a.2.and (eventually_val_prime_pow_mul_lt h.1 (D s) (val_sub_lt_max_of_leafData h o a a).1)).exists
  obtain ⟨y, q⟩ := exists_kummer_root_of_isOpen h o a.1 m
  have c : Continuous (e ^ p ^ j) := a.1.pow _
  refine ⟨c, (leafData_logDeriv_kummer_root h o c b (CurveTowers.T.L.section12_lemma14 h.2.2.2.2 q j) (r := v (p ^ j) * r) (by rwa [add_comm, pow_add, mul_assoc, map_mul, mul_lt_mul_iff_right₀ p0])).2.mono fun n u x k => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ (m + j) * D y / y)]
  refine (h.1.1 _ _).trans_lt (max_lt (u x k) ?_)
  rw [show _ - _ = p ^ j * (p ^ m * D y / y - ξ) by ring, map_mul]
  exact mul_lt_mul_of_pos_left (l1 y q) p0
variable {X : Fr p} {ζ : ℕ → Qb p} {θ : RingAut X.T.KK} {m φ h : X.T.KK}
theorem prod_conjugates_mem_fixedField {J : Type} [Fintype J] {b : J → X.P} {W U : Subgroup X.P} (h : ∀ u ∈ U, ∃ π : Equiv.Perm J, ∀ i, (b (π i))⁻¹ * u * b i ∈ W) (m : φ ∈ fx (Qb p) X.T.af W) : ∏ i, X.T.af (b i) φ ∈ fx (Qb p) X.T.af U :=
  (tower_mem_fixedField_iff X.T _ _).2 fun u o => by
    obtain ⟨π, k⟩ := h u o
    rw [map_prod, ← Equiv.prod_comp π fun i => X.T.af (b i) φ]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_rhs => rw [← (tower_mem_fixedField_iff X.T _ _).1 m _ (k i), ← towerAction_mul_apply, mul_assoc, mul_inv_cancel_left, towerAction_mul_apply]
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include z
section
variable (sm : H.InertiaFieldSmooth)
include sm
theorem exists_deriv_bound_and_value_scalar (O : OpenSubgroup X.P) : ∃ s, ∀ a ∈ fx (Qb p) X.T.af O, X.v (X.D a) ≤ X.v a * X.v (X.D s) ∧ (a ≠ 0 → ∃ c : Qb p, X.v a = X.v (algebraMap _ _ c)) := by
  obtain ⟨y, g⟩ := mk_g1 (X := X)
  obtain ⟨Y, ι, c, i, -, -, ⟨s, b⟩, -⟩ := exists_local_inertia_pullbackTower O sm z g
  refine ⟨s, fun a m => ?_⟩
  have m' := (T.L.section12_lemma24 (pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i) a).2 fun d => (tower_mem_fixedField_iff X.T _ _).1 m _ (ι d).2
  obtain ⟨N, ϖ, -, k, -, l⟩ := b.2.1 {⟨a, m'⟩}
  exact ⟨(b.2.2.2.2 a m').2, fun o => let ⟨n, e⟩ := (l a (k _ (Finset.mem_singleton_self _))).1 o; ⟨ϖ ^ n, by rw [e, X.gd.2.1, norm_zpow]⟩⟩
theorem Lt_inertia_onto_and_exists_near_Ld {τ : X.P →* Multiplicative ℤ_[p]} (l : HasLogarithmicForm X ζ τ m) : (∃ t ∈ X.TowerInertiaSet X.v, τ t = ofAdd 1) ∧ ∃ r < 1, ∀ γ > 0, ∃ m', nhC X.v r m' m ∧ IsLeadApproximation X.T X.v X.D ζ (τ.comp (⊤ : Subgroup _).subtype) m' γ := by
  obtain ⟨ct, m1, -, y, k, rfl⟩ := l
  obtain ⟨x, g⟩ := mk_g1 (X := X)
  obtain ⟨Y, ι, c, i, ri, h⟩ := exists_local_inertia_pullbackTower ⊤ sm z g
  obtain ⟨I, e, -, -, -, -, s, ms, b⟩ := sm p X _ x g
  replace b : IsSmoothWithCoordinate X.v X.D (fx _ (pullbackTower₂ X ((⊤ : Subgroup _).subtype.comp ι) c i).af ⊤) s := by
    convert b using 1
    exact SetLike.ext fun a => (T.L.section12_lemma24 _ a).trans ((tower_mem_fixedField_iff X.T I a).trans ⟨fun o d => o _ (e.ge ((ri _).2 ⟨d, rfl⟩)), fun o d m => by
      obtain ⟨d', q⟩ := (ri ⟨d, trivial⟩).1 (e.le m)
      exact (congrArg (fun d => X.T.af d.1 a) q).symm.trans (o d')⟩).symm
  obtain ⟨r, r1, r2⟩ := exists_between (val_prime_pos_and_lt_one g.1).2
  have vs : X.v (p ^ 1 * X.D s) < r := by
    rw [pow_one, map_mul]
    exact (mul_le_of_le_one_right (X.v.nonneg _) ((X.gd.2.2.2.1.2.2.2.2 s ms).2.trans (by simpa [X.gd.2.2.1] using b.1.2.1))).trans_lt r1
  let τ' := (τ.comp (⊤ : Subgroup _).subtype).comp ι
  have q : ∀ d : (⊤ : Subgroup Y.Q), ∃ m, τ.comp (⊤ : Subgroup _).subtype ⟨_, m⟩ = τ'.comp (Subgroup.subtype _) d := fun d => ⟨(ι d).2, rfl⟩
  have c' : Continuous (τ'.comp (⊤ : Subgroup _).subtype) := ct.comp (c.comp continuous_subtype_val)
  have cg : Continuous (τ.comp (⊤ : Subgroup _).subtype) := ct.comp continuous_subtype_val
  have l := leafData_logDeriv_kummer_root h isOpen_univ c' b (kummer_root_pullbackTower (O := ⊤) q k) vs
  rw [pow_one] at l
  refine ⟨?_, r, r2, fun γ γ0 => ?_⟩
  · obtain ⟨j, f, -, sf, ef⟩ := exists_surjective_pow_eq_of_form_ne_zero h (leafData_mono l (m1 ▸ r2.le))
    obtain ⟨t, tt⟩ := sf (ofAdd 1)
    rcases j with - | j
    · exact ⟨ι t, (ri _).2 ⟨t, rfl⟩, (DFunLike.congr_fun ef t).symm.trans (by simpa)⟩
    exact absurd (val_le_max_of_leafData_of_pow_dvd h isOpen_univ b (m := 1) (fun d => dvd_trans (by rw [pow_one, pow_succ', mul_assoc]; exact dvd_mul_right _ _) (toAdd_eq_pow_mul_toAdd_of_pow_eq (O := ⊤) ef d.1).symm.dvd) l) (by rw [m1, max_eq_left vs.le]; exact r2.not_ge)
  obtain ⟨n, a, a'⟩ := (l.2.and (eventually_val_prime_pow_mul_lt g.1 (X.D s) γ0)).exists
  obtain ⟨y', k'⟩ := exists_kummer_root_of_isPrimitiveRoot (O := ⊤) z cg n
  exact ⟨_, by rw [nhC, m1, mul_one]; exact a y' (kummer_root_pullbackTower (O := ⊤) q k'), leafData_of_pullbackTower (O := ⊤) q cg (leafData_logDeriv_kummer_root h isOpen_univ c' b (kummer_root_pullbackTower (O := ⊤) q k') a')⟩
theorem exists_near_form_relation_lt (tD : ∀ a, X.D (θ a) = θ (X.D a)) (tz : ∀ k, θ (algebraMap _ _ (ζ k)) = algebraMap _ _ (ζ k)) {W : OpenSubgroup X.P} {S : Subgroup X.P} (le : W.toSubgroup ≤ S) {κ : S → S}
    (kW : ∀ d, d.1 ∈ W → (κ d).1 ∈ W) (hκ : ∀ (d : S) y, X.T.af d (θ y) = θ (X.T.af (κ d) y)) {e : W.toSubgroup →* Multiplicative ℤ_[p]} {E : S → ℤ_[p]} (eE : ∀ (d : S) m, (e ⟨d, m⟩).toAdd = E d) {Φ : Polynomial ℤ}
    (rl : ∀ d, d.1 ∈ W → Φ.sum (fun i x => x * E (κ^[i] d)) = 0) (l : IsLeadApproximation X.T X.v X.D ζ e φ (X.v φ)) : ∃ η, nhC X.v 1 η φ ∧ X.v (Φ.sum fun i x => x * (θ ^ i) η) < X.v η := by
  obtain ⟨s, b⟩ := exists_deriv_bound_and_value_scalar z sm W
  obtain ⟨n, a, a'⟩ := (l.2.and (eventually_val_prime_pow_mul_lt tower_value_normalized (X.D s) (mk_pos z W.isOpen X.gd.1 l))).exists
  obtain ⟨y, k⟩ := exists_kummer_root_of_isPrimitiveRoot z l.1 n
  have c : nhC X.v 1 _ φ := (a y k).trans_eq (one_mul _).symm
  let χ := (algebraMap (Qb p) X.T.KK).toMonoidHom.comp (g2c (z n).1.1)
  have q (i : ℕ) : (∀ d : S, d.1 ∈ W → X.T.af d ((θ ^ i) y) = χ (ofAdd (E (κ^[i] d))) * (θ ^ i) y) ∧ X.D ((θ ^ i) y) = (θ ^ i) (X.D y) := by
    induction i with
    | zero => exact ⟨fun d m => (k.2 ⟨d, m⟩).trans (by rw [eE, Algebra.smul_def]; rfl), rfl⟩
    | succ i ih =>
      simp only [pow_succ', RingAut.mul_apply]
      refine ⟨fun d m => ?_, by rw [tD, ih.2]⟩
      rw [hκ, ih.1 _ (kW d m), map_mul]
      congr 1
      exact (fun j : ℕ => show θ (algebraMap _ _ (ζ n ^ j)) = algebraMap _ _ (ζ n ^ j) by rw [map_pow, map_pow, tz]) _
  have y0 (i : ℕ) : (θ ^ i) y ≠ 0 := (map_ne_zero _).2 k.1
  have u0 : ∏ i ∈ Φ.support, (θ ^ i) y ^ Φ.coeff i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (y0 i)
  have := (b (∏ i ∈ Φ.support, (θ ^ i) y ^ Φ.coeff i) ((tower_mem_fixedField_iff X.T _ _).2 fun d m => by
    have := congrArg (fun x => χ (ofAdd x)) (rl ⟨d, le m⟩ m)
    simp only [Polynomial.sum, ofAdd_sum, map_prod, ← zsmul_eq_mul, ofAdd_zsmul, map_zpow, ofAdd_zero, map_one] at this
    simp only [map_prod, map_zpow₀, (q _).1 ⟨d, le m⟩ m, mul_zpow, Finset.prod_mul_distrib, this, one_mul])).1
  rw [← div_le_iff₀' (X.v.pos u0), ← map_div₀, logDeriv_prod_zpow_eq_sum _ _ _ _ y0] at this
  refine ⟨_, c, ?_⟩
  rw [valuation_eq_of_valuationClose X.gd.1 le_rfl c]
  refine lt_of_le_of_lt ?_ a'
  rw [map_mul]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left this (X.v.nonneg _))
  rw [← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp only [(q i).2, map_div₀, map_mul, map_pow, map_natCast]; ring)
end
theorem mem_valuationSubring_of_norm_of_form (rh : RegularFormsStatement) (d0 : CurvesPositiveChar.D0) {U : OpenSubgroup X.P} {e : U.toSubgroup →* Multiplicative ℤ_[p]} (l : IsLeadApproximation X.T X.v X.D ζ e (m * φ) (X.v φ)) (m1 : X.v m = 1) (mL : m ∈ fx (Qb p) X.T.af ⊤) {J : Type} [Fintype J] {c : J → X.P}
    (cD : ∀ j, c j ∈ X.DecompositionSet₂ X.v) (cN : ∀ ψ ∈ fx (Qb p) X.T.af U, ∏ j, X.T.af (c j) ψ ∈ fx (Qb p) X.T.af ⊤) {κ : Qb p} (hl : h = (∏ j, X.T.af (c j) φ) * algebraMap _ _ κ) (h1 : X.v h = 1)
    (W s₀) (pt : IsSpecialFibrePoint₂ p X.v W) (un : IsParameterAt (fx (Qb p) X.T.af ⊤) W s₀) (w : W.valuation (m / X.D s₀) = 1) : h ∈ W := by
  obtain ⟨na, vc, dx, ⟨⟨xL, x1, x2⟩, -, -, -, dL⟩, -⟩ := X.gd
  obtain ⟨A, ⟨s, sA⟩, _, hA, vs, -, -, -, a1, a2⟩ := (d0 p _ X.v X.D _ X.odd na vc X.g X.x X.auxiliaryFullCondition.1 (tower_isGalois_fixedField_top X.T) dx X.gd.2.2.2).2 W pt s₀ un
  have sL := (a1_lr pt (hA.le sA)).1
  have m0 : m ≠ 0 := X.v.pos_iff.1 (m1 ▸ one_pos)
  have s1 : X.v (X.D s₀) = 1 := by simpa [m1] using D.abs_eq_one_of_valuation_eq_one pt w
  have s2 : X.v (X.D s - X.D s₀) < 1 := by simpa [dx] using (dL _ (sub_mem sL un.1)).2.trans_lt (by simpa [dx] using vs)
  have s3 : X.v (X.D s) = 1 := (valuation_eq_of_valuationClose na le_rfl (by rwa [nhC, s1, one_mul])).trans s1
  have s0 : X.D s ≠ 0 := X.v.pos_iff.1 (s3 ▸ one_pos)
  have s4 : X.D s / m ∈ W := by
    rw [← sub_add_cancel (X.D s) (X.D s₀), add_div]
    exact add_mem (pt.2.1 _ (by simpa [m1])) ((W.valuation_le_one_iff _).1 (by rw [← inv_div, map_inv₀, w, inv_one]))
  replace x2 (c : Qb p) : 1 ≤ X.v (X.x - algebraMap _ _ c) := by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    exact map_pow (algebraMap (Qb p) X.T.KK) b p ▸ x2 _ (IntermediateField.algebraMap_mem _ b)
  replace x1 : X.v X.x = 1 := x1.antisymm (by simpa using x2 0)
  obtain ⟨u, uW, ue, uL, u1, u2⟩ : ∃ u ∈ W, (u = X.x ∨ u = X.x⁻¹) ∧ u ∈ fx (Qb p) X.T.af ⊤ ∧ X.v (X.D u) = 1 ∧ ∀ c : Qb p, 1 ≤ X.v (u - algebraMap _ _ c) := (W.mem_or_inv_mem X.x).elim
    (fun o => ⟨_, o, .inl rfl, xL, by simp [dx], x2⟩) fun o => ⟨_, o, .inr rfl, inv_mem xL, by simp [Derivation.leibniz_inv, dx, x1], fun c => not_lt.1 fun k => by
      have c1 : X.v (algebraMap _ _ c) = 1 := (valuation_eq_of_valuationClose na le_rfl (b := X.x⁻¹) (by rw [nhC, X.v.map_sub]; simpa [x1])).trans (by simp [x1])
      have := X.v.pos_iff.1 (c1 ▸ one_pos)
      have := X.v.pos_iff.1 (x1 ▸ one_pos)
      refine (x2 c⁻¹).not_gt ?_
      rw [X.v.map_sub, map_inv₀, show _ - _ = (X.x⁻¹ - algebraMap _ _ c) * X.x / algebraMap _ _ c by field_simp]
      simpa [x1, c1]⟩
  obtain ⟨C, n, r⟩ := rh p X U u (tower_fixedField_top_le X.T _ uL) (transcendental_of_ne_algebraMap₂ fun c e => by simpa [e, zero_lt_one.not_ge] using u2 c)
  obtain ⟨M, a, a'⟩ := (l.2.and (((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)).const_div_atTop C).eventually_lt_const (mk_pos z U.isOpen na l))).exists
  obtain ⟨y, k⟩ := exists_kummer_root_of_isPrimitiveRoot z l.1 M
  obtain ⟨ψ, ψ1, ψ2, ψ3⟩ := r M y ((tower_mem_fixedField_iff X.T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, smul_pow, pow_right_comm, (z M).1.pow_eq_one, one_pow, one_smul])
  have n1 : nhC X.v 1 (ψ * m⁻¹) (m * φ * m⁻¹) := isNearWithin_mul_right (by
    rw [nhC, map_mul, m1, one_mul, one_mul, ← sub_sub_sub_cancel_left _ _ (p ^ M * X.D y / y)]
    exact (val_sub_le_max tower_value_normalized _ _).trans_lt (max_lt (a y k) (by simpa [u1] using (ψ3 X.v 1 ⟨tower_value_normalized, pt.1 u uW, one_pos, u2⟩).trans_lt a'))) (inv_ne_zero m0)
  rw [show ψ * m⁻¹ = ψ / X.D s * (X.D s / m) by field_simp, mul_right_comm, mul_inv_cancel₀ m0, one_mul] at n1
  have n2 := isNearWithin_mul_right (c := algebraMap _ _ κ) (isNearWithin_prod na le_rfl one_pos .univ fun j _ => valuationClose_map_of_isometry (cD j) n1) fun o => by simp [hl, o] at h1
  simp only [map_mul, (tower_mem_fixedField_top_iff X.T _).1 (div_mem (dL s sL).1 mL), Finset.prod_mul_distrib, Finset.prod_const, ← hl] at n2
  rw [mul_right_comm] at n2
  have n3 := valuation_eq_of_valuationClose na le_rfl n2
  rw [map_mul, map_pow, map_div₀, s3, m1, div_one, one_pow, mul_one, h1] at n3
  rw [nhC, h1, one_mul] at n2
  refine (sub_sub_self _ h) ▸ sub_mem (mul_mem (a1_lr pt (hA.le (a1 _ (mul_mem (cN _ (div_mem ψ1 (tower_fixedField_top_le X.T _ (dL s sL).1))) (IntermediateField.algebraMap_mem _ _)) n3.le fun V sz => ?_))).2 (pow_mem s4 _)) (pt.2.1 _ n2)
  have cV (c : Qb p) : algebraMap _ _ c ∈ V := sz.1.2 _ (isAlgebraic_algebraMap c)
  refine mul_mem (prod_mem fun j _ => ?_) (cV _)
  have uA : u ∈ ModelLocalRing (fx (Qb p) X.T.af ⊤) X.x W := a0_lr uW ue ⟨uL, isIntegral_algebraMap (R := Subring.closure _) (x := ⟨u, Subring.subset_closure (.inl rfl)⟩)⟩
  obtain ⟨c₀, v0, -⟩ := sz.2 u uA
  obtain ⟨c₁, v1, -⟩ := sz.2 s (hA.le sA)
  obtain ⟨t1, t2, t3⟩ := (a2 V c₁ sz v1).1
  have c0 : ‖c₀‖ ≤ 1 := not_lt.1 fun o => by
    have i : ‖c₀⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ o
    obtain ⟨c', b1, b2⟩ := sz.2 _ (hA.le (A.mul_mem (hA.ge (a0_c i.le)) (hA.ge uA)))
    replace b2 := b2 (D.tower_valuation_lt_one_of_abs_lt_one pt (by rw [map_mul, vc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) i (pt.1 u uW)))
    have := V.valuation.map_sub_lt b1 ((map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (cV c₀⁻¹)) zero_le v0))
    rw [mul_sub, sub_sub_sub_cancel_left, ← map_mul, inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans o)), ← map_sub, Z.valuation_lt_one_iff_eq_zero_or_inv_not_mem₄, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
    exact this.elim (fun o => by simp [← o] at b2) (· (cV _))
  let σ := X.T.af (c j)
  let V' := V.comap (σ : X.T.KK →+* X.T.KK)
  have q : V'.valuation.IsEquiv (V.valuation.comap (σ : X.T.KK →+* X.T.KK)) := Valuation.isEquiv_iff_val_le_one.2 fun {x} => (V'.valuation_le_one_iff x).trans (V.valuation_le_one_iff _).symm
  have q' {a} (m : a ∈ fx (Qb p) X.T.af ⊤) : V.valuation.comap (σ : X.T.KK →+* X.T.KK) a = V.valuation a := congrArg V.valuation ((tower_mem_fixedField_top_iff X.T _).1 m _)
  have pl : IsPlaceTrivialOnConstants (Qb p) V' := ⟨fun o => sz.1.1 (eq_top_iff.2 fun x _ => by simpa [V'] using (o.ge (trivial : σ.symm x ∈ ⊤) : σ (σ.symm x) ∈ V)),
    fun x o => sz.1.2 _ (o.algHom (AlgEquiv.ofRingEquiv (f := σ) (X.T.lin.1 _)).toAlgHom)⟩
  have := ψ2 V' c₀ _ pl c0 (by rwa [q.lt_one_iff_lt_one, q' (sub_mem uL (IntermediateField.algebraMap_mem _ _))]) ⟨tower_fixedField_top_le X.T _ t1, by rwa [q.lt_one_iff_lt_one, q' t1], fun a _ o => by
    obtain ⟨b, bL, e⟩ := Z.generic_fibre_place_unramified X pl a
    rw [e, q.lt_one_iff_lt_one, q' bL] at o
    rw [e, q, q' bL, q' t1]
    exact t3 b bL o⟩
  rwa [map_sub, X.D.map_algebraMap, sub_zero] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
