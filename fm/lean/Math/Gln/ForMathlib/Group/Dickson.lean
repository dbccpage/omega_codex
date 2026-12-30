import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Matrix MulAction
open scoped MatrixGroups

namespace Dickson

theorem exists_le_of_orbit_equation {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {m : ι → ℕ}
    (hn : 0 < n) (dvd : ∀ i, m i ∣ n) (sum_eq : ∑ i, (n - m i) + 2 = 2 * n) : ∃ i, m i ≤ 12 := by
  classical
  obtain ⟨i, least⟩ := Finite.exists_min m
  refine ⟨i, not_lt.1 fun large => ?_⟩
  have gap (s : Finset ι) : ∑ j ∈ s, (n - m j) = 0 ∨ n ≤ 2 * ∑ j ∈ s, (n - m j) :=
    s.sum_induction _ (fun t => t = 0 ∨ n ≤ 2 * t) (by omega) (by omega) fun j _ => by
      grind [Nat.eq_of_dvd_of_lt_two_mul hn.ne' (dvd j)]
  have dvd_size (j) : m i ∣ 6 * m j := by
    obtain rfl | hj := eq_or_ne j i
    · exact dvd_mul_left ..
    obtain ⟨e, he⟩ := dvd j
    have lt : n < 4 * m j := by
      rw [Fintype.sum_eq_add_sum_compl i, ← Finset.add_sum_erase _ _ (a := j) (by simpa)] at sum_eq
      grind [least j, gap (.erase {i}ᶜ j)]
    have e_lt : e < 4 := by nlinarith
    have e_dvd : e ∣ 6 := by interval_cases e <;> omega
    exact (dvd i).trans (by rw [he, mul_comm 6]; gcongr)
  have dvd_sum : m i ∣ 6 * ∑ j, (n - m j) := by
    simp only [Finset.mul_sum, Nat.mul_sub]
    exact Finset.dvd_sum fun j _ => Nat.dvd_sub ((dvd i).mul_left 6) (dvd_size j)
  have dvd_twelve : m i ∣ 6 * 2 := by
    rw [← Nat.dvd_add_right dvd_sum, ← mul_add, sum_eq, ← mul_assoc]
    exact (dvd i).mul_left _
  exact large.not_ge (Nat.le_of_dvd (by norm_num) dvd_twelve)

theorem exists_index_stabilizer_le {Γ X : Type*} [Group Γ] [Finite Γ] [Finite X] [Nonempty X]
    [MulAction Γ X] (ncard_eq : ∀ g : Γ, g ≠ 1 → (fixedBy X g).ncard = 2) :
    ∃ x : X, (stabilizer Γ x).index ≤ 12 := by
  classical
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite X
  let m (ω : orbitRel.Quotient Γ X) := (stabilizer Γ ω.out).index
  have pos : 0 < Nat.card Γ := Nat.card_pos
  have dvd (ω) : m ω ∣ Nat.card Γ := Subgroup.index_dvd_card _
  have orbits : ∑ ω, m ω = Nat.card X := by
    rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer Γ X), Nat.card_sigma]
    rfl
  have burnside : ∑ _ : orbitRel.Quotient Γ X, Nat.card Γ =
      Nat.card X + (Nat.card Γ - 1) * 2 := calc
    _ = ∑ g : Γ, (fixedBy X g).ncard := by
      simp [← sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Nat.card_coe_set_eq]
    _ = Nat.card X + ∑ g ∈ {(1 : Γ)}ᶜ, 2 := by
      rw [Fintype.sum_eq_add_sum_compl 1, fixedBy_one_eq_univ, Set.ncard_univ,
        Finset.sum_congr rfl fun g hg => ncard_eq g (by simpa using hg)]
    _ = _ := by simp [Finset.card_compl]
  have : Nonempty (orbitRel.Quotient Γ X) := (nonempty_quotient_iff _).2 ‹_›
  obtain ⟨ω, hω⟩ := exists_le_of_orbit_equation pos dvd <| by
    rw [Finset.sum_tsub_distrib _ fun ω _ => Nat.le_of_dvd pos (dvd ω), burnside, orbits]
    omega
  exact ⟨ω.out, hω⟩

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [NeZero (2 : k)]

theorem dvd_orderOf_of_isParabolic {g : GL (Fin 2) k} (hg : g.IsParabolic) : p ∣ orderOf g := by
  by_contra not_dvd
  have prime : p.Prime := Fact.out
  obtain ⟨a, n, g_eq, -, sq_eq⟩ := isParabolic_iff_exists.1 hg
  have pow_eq : g.1 ^ p = scalar _ (a ^ p) := by
    rw [g_eq, add_pow_char_of_commute p (scalar_commute a (Commute.all a) n),
      pow_eq_zero_of_le prime.two_le sq_eq, add_zero, map_pow]
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (prime.coprime_iff_not_dvd.2 not_dvd)
  exact hg.1 ⟨(a ^ p) ^ m, by simpa only [map_pow, ← pow_eq] using! congrArg Units.val hm⟩

open OnePoint in
theorem ncard_fixedBy [DecidableEq k] {g : GL (Fin 2) k} (hg : g.1.discr ≠ 0)
    (square : IsSquare g.1.discr) : (fixedBy (OnePoint k) g).ncard = 2 := by
  have fixed_iff (x : k) : g • (x : OnePoint k) = x ↔
      g 1 0 * (x * x) + (g 1 1 - g 0 0) * x + -g 0 1 = 0 := by
    simp [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff,
      GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg]
  rw [discr_fin_two, trace_fin_two, det_fin_two] at hg square
  rw [Set.ncard_eq_two]
  by_cases corner : g 1 0 = 0
  ·
    refine ⟨∞, ↑(g 0 1 / (g 1 1 - g 0 0)), infty_ne_coe _, Set.ext fun x => ?_⟩
    cases x <;> simp [smul_infty_eq_self_iff, fixed_iff, corner]
    grind
  ·
    set b := g 1 1 - g 0 0
    obtain ⟨s, hs⟩ : IsSquare (discrim (g 1 0) b (-g 0 1)) := by
      convert square using 1
      grind [discrim]
    refine ⟨↑((-b + s) / (2 * g 1 0)), ↑((-b - s) / (2 * g 1 0)), ?_, Set.ext fun x => ?_⟩
    · simp [discrim] at hs ⊢
      grind [NeZero.ne (2 : k)]
    · cases x <;> simp [smul_infty_eq_self_iff, fixed_iff, corner, quadratic_eq_zero_iff corner hs]

theorem _root_.GaloisField.isSquare_algebraMap (hp : p ≠ 2) (a : ZMod p) :
    IsSquare (algebraMap (ZMod p) (GaloisField p 2) a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  have := Fintype.ofFinite (GaloisField p 2)
  obtain ⟨n, hn⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have half : p ^ 2 / 2 = (p - 1) * (n + 1) := by
    rw [hn, Nat.add_sub_cancel]
    grind
  rw [FiniteField.isSquare_iff (by rwa [ringChar.eq _ p]) (by simpa), ← Nat.card_eq_fintype_card,
    GaloisField.card p 2 two_ne_zero, half, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ne]
  simp

open scoped Matrix.Module in
theorem exists_line_orbit_card_le_of_not_dvd_card (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬p ∣ Nat.card G) : ∃ v ≠ (0 : Fin 2 → GaloisField p 2), ∃ T : Finset _, T.card ≤ 12 ∧
      ∀ g ∈ G, ∃ w ∈ T, ∃ t : GaloisField p 2, g.1 • v = t • w := by
  classical
  let k := GaloisField p 2
  have := Fintype.ofFinite k
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero (by rwa [ringChar.eq k p])⟩
  let f := GeneralLinearGroup.map (n := Fin 2) (algebraMap (ZMod p) k)
  let ρ := (toPermHom (GL (Fin 2) k) (OnePoint k)).comp f
  obtain ⟨x, index_le⟩ : ∃ x : OnePoint k, (stabilizer (G.map ρ) x).index ≤ 12 := by
    refine exists_index_stabilizer_le ?_
    rintro ⟨_, g, mem, rfl⟩ ne_one
    have not_scalar : (f g).1 ∉ Set.range (scalar (Fin 2)) := by
      rintro ⟨a, ha⟩
      have a_ne : a ≠ 0 := by simpa [← ha] using (f g).det_ne_zero
      refine ne_one (Subtype.ext (Equiv.ext fun x => ?_))
      cases x <;> simp [ρ, OnePoint.smul_infty_eq_self_iff, OnePoint.smul_some_eq_ite, ← ha, a_ne]
    have not_parabolic : ¬(f g).IsParabolic := fun parabolic => hG <| by
      grw [dvd_orderOf_of_isParabolic parabolic, orderOf_map_dvd, G.orderOf_dvd_natCard mem]
    refine ncard_fixedBy (g := f g) (fun discr_eq => not_parabolic ⟨not_scalar, discr_eq⟩) ?_
    simpa [f, discr_fin_two, trace_fin_two, det_fin_two, map_ofNat] using
      GaloisField.isSquare_algebraMap hp g.1.discr
  let rep (y : OnePoint k) := (OnePoint.equivProjectivization k y).rep
  have rep_ne (y) : rep y ≠ 0 := Projectivization.rep_ne_zero _
  have rep_smul (g : GL (Fin 2) k) : ∃ t : k, t • rep (g • x) = g • rep x := by
    rw [← Projectivization.mk_eq_mk_iff' k _ _ ((smul_ne_zero_iff_ne _).2 (rep_ne x)) (rep_ne _),
      ← Projectivization.smul_mk _ (rep_ne x)]
    simpa only [rep, Projectivization.mk_rep] using! (OnePoint.equivProjectivization_smul x).symm
  let O := (orbit (G.map ρ) x).toFinite.toFinset
  have card_le : (O.image rep).card ≤ 12 := by
    grw [Finset.card_image_le, ← Set.ncard_eq_toFinset_card, ← index_stabilizer, index_le]
  refine ⟨rep x, rep_ne x, O.image rep, card_le, fun g hg => ?_⟩
  have mem : f g • x ∈ O := (Set.Finite.mem_toFinset _).2 ⟨⟨ρ g, g, hg, rfl⟩, rfl⟩
  obtain ⟨t, ht⟩ := rep_smul (f g)
  refine ⟨_, Finset.mem_image_of_mem rep mem, t, .trans ?_ ht.symm⟩
  ext
  simp [f, Units.smul_def, Algebra.smul_def, -mulVec_fin_two]

theorem transvection_pow {i j : Fin 2} (hij : i ≠ j) (a : ZMod p) (n : ℕ) :
    SpecialLinearGroup.transvection hij a ^ n = SpecialLinearGroup.transvection hij (n * a) := by
  induction n <;> simp [*, pow_succ, add_mul, SpecialLinearGroup.transvection_add]

theorem transvection_mem_zpowers {u : GL (Fin 2) (ZMod p)} (order : orderOf u = p) {i j : Fin 2}
    (hij : i ≠ j) (fixed : u • (Pi.single i 1 : Fin 2 → ZMod p) = Pi.single i 1) (c : ZMod p) :
    (SpecialLinearGroup.transvection hij c).toGL ∈ Subgroup.zpowers u := by
  have pow_eq : u.1 ^ p = 1 := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.1 order.dvd)
  have det_eq : u.1.det = 1 := by rw [← ZMod.pow_card u.1.det, ← det_pow, pow_eq, det_one]
  obtain ⟨a, rfl⟩ : ∃ a, u = (SpecialLinearGroup.transvection hij a).toGL := by
    refine ⟨u i j, Units.ext ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    all_goals
      simp [Units.smul_def, funext_iff, det_fin_two, ← Matrix.ext_iff,
        SpecialLinearGroup.transvection_coe] at fixed det_eq ⊢
      grind
  have a_ne : a ≠ 0 := by
    rintro rfl
    simp [eq_comm, (Fact.out : p.Prime).ne_one] at order
  exact ⟨(c / a).val, by
    simp only [zpow_natCast, ← map_pow, transvection_pow, ZMod.natCast_zmod_val,
      div_mul_cancel₀ c a_ne]⟩

theorem ker_le_of_transvection_mul_eq {G : Subgroup (GL (Fin 2) (ZMod p))}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (transvection : ∀ i j (hij : i ≠ j) c,
      ∃ g ∈ G, (SpecialLinearGroup.transvection hij c : SL(2, ZMod p)) * X = X * g) :
    GeneralLinearGroup.det.ker ≤ G := by
  have intertwines (s : SL(2, ZMod p)) : ∃ g ∈ G, s * X = X * g := by
    induction s using SL2.transvection_induction with
    | htransvec i j hij c => exact transvection i j hij c
    | hmul s t hs ht =>
      obtain ⟨g, hg, eq⟩ := hs
      obtain ⟨g', hg', eq'⟩ := ht
      exact ⟨g * g', mul_mem hg hg', by simp [mul_assoc, eq', ← mul_assoc _ X, eq]⟩
  have det_ne : X.det ≠ 0 := fun zero => hX <| by
    have kills (s : SL(2, ZMod p)) : X.adjugate * (s * X) = 0 := by
      obtain ⟨g, -, eq⟩ := intertwines s
      rw [eq, ← mul_assoc, adjugate_mul, zero, zero_smul, zero_mul]
    have upper := kills ⟨!![1, 1; 0, 1], by simp⟩
    have lower := kills ⟨!![1, 0; 1, 1], by simp⟩
    simp [← Matrix.ext_iff, adjugate_fin_two, Matrix.mul_apply, -cons_mul] at upper lower ⊢
    grind
  obtain ⟨U, rfl⟩ : IsUnit X := (isUnit_iff_isUnit_det X).2 det_ne.isUnit
  intro s hs
  obtain ⟨g, hg, eq⟩ : ∃ g ∈ G, U.1 * s.1 * U⁻¹.1 * U = U * g :=
    intertwines ⟨_, (det_units_conj ..).trans congr(($hs).1)⟩
  rwa [show s = g from Units.ext (by simpa using eq)]

theorem ker_det_le_or_exists_invariant_line (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : p ∣ Nat.card G) :
    GeneralLinearGroup.det.ker ≤ G ∨
      ∃ w : Fin 2 → ZMod p, w ≠ 0 ∧ ∀ g ∈ G, ∃ t : ZMod p, g.1 *ᵥ w = t • w := by
  obtain ⟨⟨u, hu⟩, order⟩ := exists_prime_orderOf_dvd_card' p hG
  rw [Subgroup.orderOf_mk] at order
  obtain ⟨w, fixed, w_ne⟩ : ∃ w : Fin 2 → ZMod p, u • w = w ∧ w ≠ 0 :=
    Equiv.Perm.exists_fixed_point_of_prime' (p := p) (n := 1) (σ := toPermHom _ _ u) (by simp)
      (by rw [← map_pow, pow_one, orderOf_dvd_iff_pow_eq_one.1 order.dvd, map_one]) (smul_zero u)
  refine or_iff_not_imp_right.2 fun no_line => ?_
  obtain ⟨g, hg, moved⟩ : ∃ g ∈ G, ∀ t : ZMod p, t • w ≠ g.1 *ᵥ w := by
    simpa [w_ne, eq_comm] using fun h => no_line ⟨w, w_ne, h⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : GL (Fin 2) (ZMod p), ∀ i, Q • Pi.single i 1 = ![w, g • w] i := by
    obtain ⟨Q, hQ⟩ : IsUnit (of ![w, g.1 *ᵥ w])ᵀ :=
      linearIndependent_col_iff_isUnit.1 ((LinearIndependent.pair_iff' w_ne).2 moved)
    exact ⟨Q, fun i => (mulVec_single_one _ i).trans (hQ ▸ rfl)⟩
  refine ker_le_of_transvection_mul_eq Q⁻¹.ne_zero fun i j hij c => ?_
  obtain ⟨h, hh, basis_eq⟩ : ∃ h ∈ G, Q • Pi.single i 1 = h • w := by
    fin_cases i
    · exact ⟨1, G.one_mem, by simp [hQ]⟩
    · exact ⟨g, hg, hQ 1⟩
  let u' := MulAut.conj (Q⁻¹ * h) u
  have mem : u' ∈ G.comap (MulAut.conj Q).toMonoidHom := by
    simpa [u', mul_assoc] using mul_mem hh (mul_mem hu (inv_mem hh))
  have fixes : u' • (Pi.single i 1 : Fin 2 → ZMod p) = Pi.single i 1 := by
    simp only [u', MulAut.conj_apply, mul_smul, _root_.mul_inv_rev, inv_inv, basis_eq,
      inv_smul_smul, fixed, inv_smul_eq_iff]
  have conj_mem : Q * (SpecialLinearGroup.transvection hij c).toGL * Q⁻¹ ∈ G :=
    Subgroup.zpowers_le_of_mem mem
    (transvection_mem_zpowers (by rwa [MulEquiv.orderOf_eq]) hij fixes c)
  exact ⟨_, conj_mem, by simp [← mul_assoc]⟩

open scoped Matrix.Module in
theorem exists_line_orbit_card_le (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (misses : ¬GeneralLinearGroup.det.ker ≤ G) : ∃ v ≠ (0 : Fin 2 → GaloisField p 2),
    ∃ T : Finset _, T.card ≤ 12 ∧ ∀ g ∈ G, ∃ w ∈ T, ∃ t : GaloisField p 2, g.1 • v = t • w := by
  by_cases! order : ¬p ∣ Nat.card G
  · exact exists_line_orbit_card_le_of_not_dvd_card hp order
  obtain ⟨w, hw, stable⟩ := (ker_det_le_or_exists_invariant_line _ order).resolve_left misses
  let f := algebraMap (ZMod p) (GaloisField p 2)
  refine ⟨f ∘ w, by simpa [funext_iff] using hw, {f ∘ w}, by simp, fun g hg => ⟨f ∘ w, by simp, ?_⟩⟩
  obtain ⟨t, ht⟩ : ∃ t, g.1 *ᵥ w = t • w := stable g hg
  exact ⟨f t, funext fun i => by
    simpa [Algebra.smul_def, mulVec, dotProduct] using congr(f ($ht i))⟩

theorem exists_normal {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin 2) (ZMod p))
    (misses : ¬GeneralLinearGroup.det.ker ≤ ρ.range) : ∃ v ≠ 0, ∃ N : Subgroup Γ, N.Normal ∧
      ¬p ∣ N.index ∧ ∀ x ∈ N, ∃ t : ZMod p, (ρ x).1 *ᵥ v = t • v := by
  by_cases order : p ∣ Nat.card ρ.range
  · obtain ⟨v, hv, stable⟩ := (ker_det_le_or_exists_invariant_line _ order).resolve_left misses
    exact ⟨v, hv, ⊤,
      inferInstance, by simp [(Fact.out : p.Prime).ne_one], fun x _ => stable _ ⟨x, rfl⟩⟩
  · exact ⟨1, one_ne_zero, ρ.ker,
      inferInstance, by rwa [Subgroup.index_ker], fun x hx => ⟨1, by simp_all⟩⟩

end Dickson
