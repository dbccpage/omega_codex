import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Finset
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
private lemma norm_primitiveRoot_sub_one_pow_le {ζ : Qb p} (h : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) ≤ ‖(p : Qb p)‖ := by
  have A : ∀ x : Qb p, x ^ p = 1 → ∀ i, ‖1 - x ^ i‖ ≤ ‖1 - x‖ := fun x o i => by
    have n : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, o, norm_one])
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 1 - x ^ (i + 1) = 1 - x ^ i + x ^ i * (1 - x) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_mul, norm_pow, n, one_pow, one_mul]))
  have e : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  have h1 := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := p - 1) (μ := ζ) (by rwa [e])
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, e] at h1
  rw [← h1, norm_prod, norm_sub_rev, ← card_range (p - 1), ← prod_const, card_range]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k m => ?_
  have q := h.pow_of_coprime (k + 1) (Nat.coprime_of_lt_prime k.succ_ne_zero (by have := mem_range.1 m; omega) hp.out).symm
  obtain ⟨i, -, hi⟩ := q.eq_pow_of_pow_eq_one h.pow_eq_one
  simpa only [hi] using A _ q.pow_eq_one i

private lemma pow_dvd_appr_iff_pow_dvd₂ (x : ℤ_[p]) {k m : ℕ} (h : k ≤ m) : p ^ k ∣ x.appr m ↔ (p : ℤ_[p]) ^ k ∣ x := by
  have := (pow_dvd_pow _ h).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x))
  rw [dvd_iff_dvd_of_dvd_sub this, ← Int.cast_natCast (R := ℤ_[p]) (x.appr m), PadicInt.pow_p_dvd_int_iff]
  norm_cast

private lemma exists_parameter_adjoin_mul_val_deriv_le_max (s0 : ProPGrothendieck.CurveTowers.F.S0) (nd : ProPGrothendieck.CurveTowers.F.KummerNormalForm) (st : ProPGrothendieck.CurveTowers.F.ST) (et : ProPGrothendieck.CurveTowers.F.UnramifiedStepLemma) {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D} {L : IntermediateField (Qb p) F} (p2 : p ≠ 2) (na : IsNonarchimedean v)
    (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {s y : F} {ζ : Qb p} (σ : F ≃ₐ[L] F) (sm : IsSmoothWithCoordinate v D L s) (hζ : IsPrimitiveRoot ζ p) (y0 : y ≠ 0) (yL : y ^ p ∈ L) (hσ : σ y = ζ • y)
    (vσ : ∀ a, v (σ a) = v a) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (ha : a ^ p = v p) : ∃ s', IsSmoothWithCoordinate v D (L⟮y⟯.restrictScalars (Qb p)) s' ∧ a * v (D s') ≤ max (v (D y / y)) (v (D s)) := by
  obtain ⟨g, gL, G, mG, η, e, G1, h⟩ := nd p F v D L p2 na vc s ζ sm hζ _ yL (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun o => pow_ne_zero p y0 (by rw [e, o, zero_pow hp.out.ne_zero, zero_mul])
  obtain ⟨w, rfl⟩ : ∃ w, y = g * w := ⟨y / g, by field_simp⟩
  have w0 : w ≠ 0 := right_ne_zero_of_mul y0
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e
  rw [map_mul, show σ g = g from σ.commutes ⟨g, gL⟩, ← mul_smul_comm, mul_right_inj' g0] at hσ
  have ad : L⟮g * w⟯ = L⟮w⟯ := le_antisymm (adjoin_simple_le_iff.2 (mul_mem (IntermediateField.algebraMap_mem _ (⟨g, gL⟩ : L)) (mem_adjoin_simple_self _ _)))
    (adjoin_simple_le_iff.2 (by simpa [g0] using mul_mem (inv_mem (IntermediateField.algebraMap_mem L⟮g * w⟯ (⟨g, gL⟩ : L))) (mem_adjoin_simple_self L (g * w))))
  rw [ad]
  obtain rfl | ⟨h1, h2, h3⟩ := h
  · exact ⟨s, et p F v D L p2 na vc s ζ G w σ sm hζ mG G1 e hσ vσ, (mul_le_of_le_one_left (v.nonneg _) a1).trans (le_max_right _ _)⟩
  have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
  obtain ⟨-, s1, s2⟩ := (s0 p F v D L p2 na vc s sm).2 G mG
  obtain ⟨t1, -, t2, -⟩ := st p F v D L p2 na vc ζ η G w (η⁻¹ • (w - 1)) σ _ _ ⟨hζ, h1, h2, s2 h3, e, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0)]; ring, hσ⟩ rfl rfl
  refine ⟨_, t1, ?_⟩
  have dG := (s1 G1).1 h3
  generalize v (D (η⁻¹ • (w - 1))) = u at t2 ⊢
  have vs : ∀ (c : Qb p) x, v (c • x) = ‖c‖ * v x := fun c x => by rw [Algebra.smul_def, map_mul, vc]
  have k1 : v (w ^ p) ≤ 1 := e ▸ (na _ _).trans (max_le (map_one v).le (by rw [vs, norm_pow]; exact mul_le_one₀ (pow_le_one₀ η0.le h2) (v.nonneg _) G1))
  have k2 : η ^ p • D G = p * (w ^ p * (D w / w)) := by
    have := congrArg D e
    rw [map_add, D.map_one_eq_zero, zero_add, D.map_smul, D.leibniz_pow] at this
    rw [← this, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.out.ne_zero w]
    field_simp
  have k3 : v (D w / w) ≤ max (v (D (g * w) / (g * w))) (v (D s)) := by
    rw [show D w / w = D (g * w) / (g * w) + -(D g / g) by rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring]
    refine (na _ _).trans (max_le_max le_rfl ?_)
    rw [v.map_neg, map_div₀, div_le_iff₀' (v.pos g0)]
    exact (sm.2.2.2.2 g gL).2
  have k4 := le_max_right (v (D (g * w) / (g * w))) (v (D s))
  generalize max (v (D (g * w) / (g * w))) (v (D s)) = m at k3 k4 ⊢
  have d0 := v.nonneg (D s)
  have k5 : ‖η‖ ^ p * v (D s) ≤ a ^ p * m := by
    rw [← dG, ← norm_pow, ← vs, k2, map_mul, map_mul, ← ha]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (v.nonneg _) k1).trans k3) (by positivity)
  rw [dG, ← ha, div_mul_eq_mul_div, eq_div_iff (by positivity)] at t2
  generalize v (D s) = d, ‖η‖ = b at *
  have n1 := hp.out.pos
  clear * - a0 η0 d0 k4 k5 t2 n1
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at t2
  refine le_of_mul_le_mul_left (a := a ^ n) (le_of_pow_le_pow_left₀ n1.ne' (mul_nonneg (by positivity) (d0.trans k4)) ?_) (by positivity)
  calc _ = (b ^ (n + 1) * d) ^ n * d := by rw [← mul_assoc, ← pow_succ, ← t2]; ring
    _ ≤ (a ^ (n + 1) * m) ^ n * m := by have := d0.trans k4; gcongr
    _ = _ := by ring

private lemma exists_kummer_generator_fixedField {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (U U' : Subgroup Q) {y : T.KK} (y0 : y ≠ 0) (h : ∀ d ∈ U, ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y)
    (h' : ∀ d, d ∈ U' ↔ d ∈ U ∧ T.af d y = y) : U' = U ∨ ∃ (ζ : Qb p) (σ : Q), IsPrimitiveRoot ζ p ∧ σ ∈ U ∧ T.af σ y = ζ • y ∧ y ^ p ∈ fx (Qb p) T.af U ∧ fx (Qb p) T.af U' = (fx (Qb p) T.af U)⟮y⟯.restrictScalars (Qb p) := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have l : ∀ d (c : Qb p) x, T.af d (c • x) = c • T.af d x := fun d c x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (tower_mem_fixedField_top_iff T _).1 (IntermediateField.algebraMap_mem _ c)]
  have mu : ∀ d d' x, T.af (d * d') x = T.af d (T.af d' x) := fun d d' x => by rw [map_mul]; rfl
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨σ, s1, s2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (fun d m => ((h' d).1 m).1 : U' ≤ U) ne)
  obtain ⟨ζ, z1, z2⟩ := h σ s1
  have hζ : IsPrimitiveRoot ζ p := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime z1 fun o => s2 ((h' σ).2 ⟨s1, by rw [z2, o, one_smul]⟩)] at this
  have pw : ∀ i, T.af (σ ^ i) y = ζ ^ i • y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, z2, l, ih, smul_smul, pow_succ']
  have nm : ∀ d ∈ U', ∀ g ∈ U, g⁻¹ * (d * g) ∈ U' := fun d m g o => by
    obtain ⟨c, -, e⟩ := h g o
    exact (h' _).2 ⟨mul_mem (inv_mem o) (mul_mem ((h' d).1 m).1 o), by rw [mu, mu, e, l, ((h' d).1 m).2, ← e, ← mu, inv_mul_cancel, map_one]; rfl⟩
  have tr : ∀ w ∈ fx (Qb p) T.af U', ∑ i ∈ range p, T.af (σ ^ i) w ∈ fx (Qb p) T.af U := fun w m => by
    rw [tower_mem_fixedField_iff] at m ⊢
    have a1 : T.af σ (∑ i ∈ range p, T.af (σ ^ i) w) = ∑ i ∈ range p, T.af (σ ^ i) w := by
      have := sum_range_succ (fun i => T.af (σ ^ i) w) p
      rw [sum_range_succ', m (σ ^ p) ((h' _).2 ⟨pow_mem s1 _, by rw [pw, z1, one_smul]⟩), pow_zero, m 1 U'.one_mem, add_left_inj] at this
      rw [map_sum, ← this]
      simp only [← mu, pow_succ']
    intro d o
    obtain ⟨c, c1, c2⟩ := h d o
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one c1
    have a2 : (σ ^ i)⁻¹ * d ∈ U' := (h' _).2 ⟨mul_mem (inv_mem (pow_mem s1 _)) o, by rw [mu, c2, ← pw, ← mu, inv_mul_cancel, map_one]; rfl⟩
    rw [← mul_inv_cancel_left (σ ^ i) d, mu, map_sum, sum_congr rfl (g := fun k => T.af (σ ^ k) w) fun k _ => by
      rw [← mu, ← mul_inv_cancel_left (σ ^ k) (_ * σ ^ k), mu, m _ (nm _ a2 _ (pow_mem s1 _))]]
    clear a2 c1 c2
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, a1, ih]
  have yU : y ∈ fx (Qb p) T.af U' := (tower_mem_fixedField_iff T _ _).2 fun d m => ((h' d).1 m).2
  have le : fx (Qb p) T.af U ≤ fx (Qb p) T.af U' := fun x m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d ((h' d).1 o).1
  refine ⟨ζ, σ, hζ, s1, z2, (tower_mem_fixedField_iff T _ _).2 fun d o => ?_, le_antisymm (fun x m => ?_) fun x m => (adjoin_simple_le_iff (K := extendScalars le)).2 yU m⟩
  · obtain ⟨c, c1, c2⟩ := h d o
    rw [map_pow, c2, _root_.smul_pow, c1, one_smul]
  have : x = (p : T.KK)⁻¹ * ∑ k ∈ range p, (∑ i ∈ range p, T.af (σ ^ i) (x * y ^ k)) / y ^ k := by
    have : ∀ k i, T.af (σ ^ i) (x * y ^ k) / y ^ k = (ζ ^ i) ^ k • T.af (σ ^ i) x := fun k i => by
      rw [map_mul, map_pow (T.af (σ ^ i)), pw, _root_.smul_pow, mul_smul_comm, ← smul_mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ y0)]
    simp only [sum_div, this]
    rw [sum_comm, sum_eq_single 0]
    · simp [hp.out.ne_zero]
    · intro i hi hi0
      rw [← sum_smul, (hζ.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 (mem_range.1 hi) hp.out).symm).geom_sum_eq_zero hp.out.one_lt, zero_smul]
    · intro h; exact absurd (mem_range.2 hp.out.pos) h
  rw [this]
  exact mul_mem (inv_mem (_root_.natCast_mem _ _)) (sum_mem fun k _ => div_mem ((fx (Qb p) T.af U)⟮y⟯.algebraMap_mem ⟨_, tr _ (mul_mem m (pow_mem yU k))⟩) (pow_mem (mem_adjoin_simple_self (fx (Qb p) T.af U) y) k))

theorem ordinaryDivisionLemma_of_kummerFormExists (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) : ProPGrothendieck.CurveTowers.A.P.OrdinaryDivisionLemma := by
  have s0 := ProPGrothendieck.CurveTowers.F.s0_holds
  have nd := ProPGrothendieck.CurveTowers.F.kummerNormalForm_of s0
  have st := ProPGrothendieck.CurveTowers.F.st_of s0
  have et := ProPGrothendieck.CurveTowers.F.et_of s0
  intro p hp Y T v D ζ t x na vc hζ rt vi ki sx dx O e e' ξ ξ' l l' hξ
  obtain ⟨s₀, hs₀⟩ := ((ls p Y T v D ζ t x na vc hζ rt vi ki sx dx).2 O).1
  have K := fun e m c => (ku p Y T v D ζ t x na vc hζ rt vi ki sx dx O e s₀ m c hs₀).1
  have vp : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) T.KK)]
  obtain ⟨a, a0, a1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ p = v p := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) hp.out.pos
    have n : ‖w‖ ^ p = ‖(p : Qb p)‖ := by rw [← norm_pow, hw]
    refine ⟨‖w‖, norm_pos_iff.2 fun o => ?_, (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 ?_, n.trans vp.symm⟩
    · rw [o, zero_pow hp.out.ne_zero] at hw
      exact Nat.cast_ne_zero.2 hp.out.ne_zero hw.symm
    · rw [n, ← map_natCast (algebraMap ℚ_[p] (Qb p))]
      exact (PadicAlgCl.norm_extends p _).trans_lt Padic.norm_p_lt_one
  have S : ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) j (U U' : Subgroup O.toSubgroup) y s, Km T ζ e (j + 1) y → (∀ d ∈ U, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) →
      (∀ d, d ∈ U' ↔ d ∈ U ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd) → IsSmoothWithCoordinate v D (fx (Qb p) T.af (U.map O.toSubgroup.subtype)) s → ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af (U'.map O.toSubgroup.subtype)) s' ∧
        a * v (p ^ (j + 1) * D s') ≤ max (v (p ^ (j + 1) * D y / y)) (v (p ^ (j + 1) * D s)) := by
    intro e j U U' y s km h h' sm
    have k : ∀ d : O.toSubgroup, (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd ↔ T.af d y = y := fun d => by
      rw [← pow_dvd_appr_iff_pow_dvd₂ _ le_rfl, ← (hζ _).1.pow_eq_one_iff_dvd, km.2, Algebra.smul_def, mul_eq_right₀ km.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
    obtain o | ⟨z, σ, z1, z2, z3, z4, z5⟩ := exists_kummer_generator_fixedField T (U.map O.toSubgroup.subtype) (U'.map O.toSubgroup.subtype) km.1 (by
        rintro _ ⟨d, m, rfl⟩
        exact ⟨_, by rw [← pow_mul, (hζ _).1.pow_eq_one_iff_dvd, pow_succ]; exact mul_dvd_mul_right ((pow_dvd_appr_iff_pow_dvd₂ _ j.le_succ).2 (h d m)) _, km.2 d⟩)
      fun d => ⟨fun ⟨o, m, q⟩ => q ▸ ⟨⟨o, ((h' o).1 m).1, rfl⟩, (k o).1 ((h' o).1 m).2⟩, fun ⟨⟨o, m, q⟩, r⟩ => ⟨o, (h' o).2 ⟨m, (k o).2 (by subst q; exact r)⟩, q⟩⟩
    · exact ⟨s, o ▸ sm, (mul_le_of_le_one_left (v.nonneg _) a1.le).trans (le_max_right _ _)⟩
    obtain ⟨s', q1, q2⟩ := exists_parameter_adjoin_mul_val_deriv_le_max s0 nd st et Y.odd na vc (.ofRingEquiv (f := T.af σ) fun w => (tower_mem_fixedField_iff T _ _).1 w.2 σ z2) sm z1 km.1 z4 z3 (vi σ) a0 a1.le ha
    refine ⟨s', z5 ▸ q1, ?_⟩
    rw [mul_div_assoc, map_mul, map_mul, map_mul, ← mul_max_of_nonneg _ _ (v.nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left q2 (v.nonneg _)
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℕ → Subgroup O.toSubgroup, ∀ i j d, d ∈ V i j ↔ (p : ℤ_[p]) ^ i ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' d).toAdd :=
    ⟨fun i j => (Ideal.span {(p : ℤ_[p]) ^ i}).toAddSubgroup.toSubgroup.comap e ⊓ (Ideal.span {(p : ℤ_[p]) ^ j}).toAddSubgroup.toSubgroup.comap e',
      fun i j d => and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton⟩
  have dv : ∀ j (z : ℤ_[p]), (p : ℤ_[p]) ^ (j + 1) ∣ z → (p : ℤ_[p]) ^ j ∣ z := fun j z => (pow_dvd_pow _ j.le_succ).trans
  have S2 : ∀ j s, IsSmoothWithCoordinate v D (fx (Qb p) T.af ((V j j).map O.toSubgroup.subtype)) s → ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af ((V (j + 1) (j + 1)).map O.toSubgroup.subtype)) s' ∧
      ((∀ y, Km T ζ e (j + 1) y → v (p ^ (j + 1) * D y / y) ≤ 1) → (∀ y, Km T ζ e' (j + 1) y → v (p ^ (j + 1) * D y / y) ≤ 1) →
        a ^ 2 * v (p ^ (j + 1) * D s') ≤ max 1 (a * (a ^ 2 * v (p ^ j * D s)))) := fun j s sm => by
    obtain ⟨y, km⟩ := K e (j + 1) l.1
    obtain ⟨y', km'⟩ := K e' (j + 1) l'.1
    obtain ⟨s1, q1, q2⟩ := S e j _ (V (j + 1) j) y s km (fun d m => ((hV ..).1 m).1) (fun d => by have := dv j (e d).toAdd; rw [hV, hV]; tauto) sm
    obtain ⟨s2, r1, r2⟩ := S e' j _ (V (j + 1) (j + 1)) y' s1 km' (fun d m => ((hV ..).1 m).2) (fun d => by have := dv j (e' d).toAdd; rw [hV, hV]; tauto) q1
    refine ⟨s2, r1, fun b b' => ?_⟩
    rw [sq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left r2 a0.le).trans ?_
    rw [mul_max_of_nonneg _ _ a0.le]
    refine max_le (le_max_of_le_left (mul_le_one₀ a1.le (v.nonneg _) (b' _ km'))) (q2.trans (max_le_max (b _ km) ?_))
    rw [pow_succ', mul_assoc, map_mul, ← ha, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one a0.le a1.le (m := 3) ?_).trans_eq (by ring)) (v.nonneg _)
    have := hp.out.two_le; have := Y.odd; omega
  have E : ∀ j, ∃ s, IsSmoothWithCoordinate v D (fx (Qb p) T.af ((V j j).map O.toSubgroup.subtype)) s := fun j => by
    induction j with
    | zero => exact ⟨s₀, by rwa [show V 0 0 = ⊤ from top_unique fun d _ => by simp [hV], ← MonoidHom.range_eq_map, Subgroup.range_subtype]⟩
    | succ j ih => exact ih.elim fun s sm => (S2 j s sm).imp fun _ => And.left
  have B : ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ, IsLeadApproximation T v D ζ e ξ 1 → v ξ = 1 → ∀ᶠ m in atTop, ∀ y, Km T ζ e m y → v (p ^ m * D y / y) ≤ 1 := fun e ξ l o =>
    l.2.mono fun m h y km => by
      rw [← sub_add_cancel (p ^ m * D y / y) ξ]
      exact (na _ _).trans (max_le (h y km).le o.le)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((B e ξ l (by simpa using hξ 1 0)).and (B e' ξ' l' (by simpa using hξ 0 1)))
  obtain ⟨s₁, hs₁⟩ := E N
  have I : ∀ n, ∃ s, IsSmoothWithCoordinate v D (fx (Qb p) T.af ((V (N + n) (N + n)).map O.toSubgroup.subtype)) s ∧ a ^ 2 * v (p ^ (N + n) * D s) ≤ max 1 (a ^ n * (a ^ 2 * v (p ^ N * D s₁))) := fun n => by
    induction n with
    | zero => exact ⟨s₁, hs₁, by simp⟩
    | succ n ih =>
      obtain ⟨s, sm, q⟩ := ih
      obtain ⟨s', r1, r2⟩ := S2 _ s sm
      refine ⟨s', r1, (r2 (hN _ (by omega)).1 (hN _ (by omega)).2).trans (max_le (le_max_left _ _) ((mul_le_mul_of_nonneg_left q a0.le).trans ?_))⟩
      rw [mul_max_of_nonneg _ _ a0.le]
      exact max_le_max (by linarith) (le_of_eq (by ring))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one a0.le a1).mul_const (a ^ 2 * v (p ^ N * D s₁))).eventually (ge_mem_nhds ((zero_mul _).trans_lt one_pos)))
  refine eventually_atTop.2 ⟨N + M, fun j hj W s hW sm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = N + n := ⟨j - N, by omega⟩
  obtain ⟨s', sm', q⟩ := I n
  obtain rfl : W = (V (N + n) (N + n)).map O.toSubgroup.subtype := Subgroup.ext fun d => (hW d).trans (exists_congr fun o => and_comm.trans (and_congr_left' (hV ..).symm))
  rw [max_eq_left (hM n (by omega)), map_mul, ← (((s0 p _ v D _ Y.odd na vc s' sm').2 s sm.1.1).2.1 sm.1.2.1).1 sm.1, ← map_mul] at q
  have z : ‖ζ 1 - 1‖ ^ p < a ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ (p - 1) (by positivity) ?_
    rw [pow_right_comm, ← pow_mul a]
    refine (pow_le_pow_left₀ (by positivity) ((norm_primitiveRoot_sub_one_pow_le (by simpa using (hζ 1).1)).trans_eq (ha.trans vp).symm) p).trans_lt ?_
    rw [← pow_mul]
    refine pow_lt_pow_right_of_lt_one₀ a0 a1 ?_
    obtain ⟨k, hk⟩ : ∃ k, p = k + 3 := ⟨p - 3, by have := hp.out.two_le; have := Y.odd; omega⟩
    rw [show p - 1 = k + 2 by omega]
    nlinarith
  have u0 := v.nonneg (p ^ (N + n) * D s)
  generalize v (p ^ (N + n) * D s) = u at q u0
  rcases u0.eq_or_lt with rfl | u0
  · simp
  calc _ < a ^ 4 * u ^ 2 := by gcongr
    _ = (a ^ 2 * u) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) q
end ProPGrothendieck.CurveTowers.A.P
