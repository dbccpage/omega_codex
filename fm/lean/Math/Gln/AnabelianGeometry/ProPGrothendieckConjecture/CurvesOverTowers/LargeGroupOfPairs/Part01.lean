import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.IntegersModuloPrimePower

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.ForallProSigmaSurfaceQuotients Module
open scoped Classical
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {R : Finset K} {π : K} (r1 : ∀ a ∈ R, ‖a‖ ≤ 1)
include r1
theorem exists_finset_cover_unitBall_card_le_pow (π0 : π ≠ 0) (π1 : ‖π‖ ≤ 1) (h : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖x - a‖ ≤ ‖π‖) (j : ℕ) : ∃ U : Finset K, U.card ≤ R.card ^ j ∧ ∀ x, ‖x‖ ≤ 1 → ∃ u ∈ U, ‖u‖ ≤ 1 ∧ ‖x - u‖ ≤ ‖π‖ ^ j := by
  induction j with
  | zero => exact ⟨{0}, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨U, c, k⟩ := ih
    refine ⟨Finset.image₂ (fun u a => a + π * u) U R, (Finset.card_image₂_le ..).trans (Nat.mul_le_mul_right _ c), fun x m => ?_⟩
    obtain ⟨a, a1, a2⟩ := h x m
    obtain ⟨u, u1, u2, u3⟩ := k ((x - a) / π) (by rwa [norm_div, div_le_one (norm_pos_iff.2 π0)])
    refine ⟨_, Finset.mem_image₂_of_mem u1 a1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (r1 a a1) ((norm_mul _ _).trans_le (mul_le_one₀ π1 (norm_nonneg _) u2))), ?_⟩
    rw [show x - (a + π * u) = ((x - a) / π - u) * π by field_simp; ring, norm_mul, pow_succ]
    gcongr
theorem exists_finset_separated_unitBall_card_eq_pow (π0 : π ≠ 0) (π1 : ‖π‖ < 1) (h : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ‖a - b‖ = 1) (j : ℕ) : ∃ U : Finset K, U.card = R.card ^ j ∧ ∀ u ∈ U, ‖u‖ ≤ 1 ∧ ∀ v ∈ U, u ≠ v → ∃ i < j, ‖u - v‖ = ‖π‖ ^ i := by
  induction j with
  | zero => exact ⟨{0}, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨U, c, k⟩ := ih
    have s : ∀ u ∈ U, ‖π * u‖ < 1 := fun u m => (norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) π1 (k u m).1)
    have d : ∀ u ∈ U, ∀ a ∈ R, ∀ v ∈ U, ∀ b ∈ R, (u, a) ≠ (v, b) → ∃ i < j + 1, ‖a + π * u - (b + π * v)‖ = ‖π‖ ^ i := fun u m a o v m' b o' n => by
      by_cases e : a = b
      · obtain ⟨i, l, q⟩ := (k u m).2 v m' fun f => n (by rw [e, f])
        exact ⟨i + 1, by omega, by rw [e, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, q, pow_succ']⟩
      · have := (ne_lt (s u m) ((norm_neg _).trans_lt (s v m'))).trans_eq (h a o b o' e).symm
        exact ⟨0, by omega, by rw [add_sub_add_comm, sub_eq_add_neg (π * u), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, h a o b o' e, pow_zero]⟩
    refine ⟨Finset.image₂ (fun u a => a + π * u) U R, (Finset.card_image₂_iff.2 fun x m y o e => by_contra fun n => ?_).trans (by rw [c, pow_succ]), Finset.forall_mem_image₂.2 fun u m a o =>
      ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (r1 a o) (s u m).le), Finset.forall_mem_image₂.2 fun v m' b o' n => d u m a o v m' b o' fun f => n (by rw [(Prod.mk.inj f).1, (Prod.mk.inj f).2])⟩⟩
    obtain ⟨i, -, q⟩ := d _ m.1 _ m.2 _ o.1 _ o.2 n
    rw [sub_eq_zero.2 e, norm_zero] at q
    exact (pow_pos (norm_pos_iff.2 π0) i).ne q
end
theorem mk_holds : DifferenceSizesOffPowers := by
  intro p hp _ η r s η0 hη r0 rs
  have w : ∀ {σ : padicAbsGaloisGroup p}, IsWildElement σ ↔ σ ∈ WildInertia₂ p := ⟨fun h => (_root_.mem_fixingSubgroup_iff _).2 fun y ⟨n, a, b⟩ => h n y a b, fun h n y a b => (_root_.mem_fixingSubgroup_iff _).1 h y ⟨n, a, b⟩⟩
  obtain ⟨b, db, z, eb⟩ := ne_b0 η0 fun σ o => hη σ (w.2 o)
  have s0 := r0.trans rs
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (norm_prime_algClosure_pos (p := p)) ((div_lt_one s0).2 rs)
  have c0 : 0 < p * c := mul_pos hp.1.pos (Nat.pos_of_ne_zero fun o => by rw [o, pow_zero] at hc; exact hc.not_gt norm_p_Qb_lt_one)
  refine ⟨3 * (p * c), 2 * (p * c), fun E γ _ wγ n _ => ?_⟩
  obtain ⟨π, mπ, π0, π1, al⟩ := ne_unif E
  obtain ⟨ϖ, mϖ, a, m, -, e, ix⟩ := ne_a1 E
  have f := relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen (WildInertia₂ p)
  obtain ⟨N, N0, N1, hN, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero f (w.1 wγ)
  obtain ⟨i, j, dj, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0.ne' p hp.1.ne_one
  have li : 2 * (p * c) < i := not_le.1 fun l => n (by
    rw [← Nat.add_sub_cancel' l, pow_add, pow_mul]
    exact pow_mem (show _ ∈ E.fixingSubgroup from fun x => apply_eq_of_wild_pow_apply_eq (pow_mem (w.1 wγ) _) dj (by rw [← pow_mul]; exact hN x)) _)
  have la : i ≤ a := (Nat.pow_le_pow_iff_right hp.1.one_lt).1 ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul N0.ne'))).trans (N1.trans ix))
  have e0 : p ^ a * m ≠ 0 := fun o => by rw [o, pow_zero] at e; exact norm_p_Qb_lt_one.ne' e
  obtain ⟨k, hk⟩ := al ϖ mϖ fun o => by rw [o, norm_zero, zero_pow e0] at e; exact norm_prime_algClosure_pos.ne e
  have k0 : 0 < k := (zpow_lt_one_iff_right_of_lt_one₀ π0 π1).1 (hk ▸ (pow_lt_one_iff_of_nonneg (norm_nonneg _) e0).1 (e.trans_lt norm_p_Qb_lt_one))
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  rw [hk, zpow_natCast, ← pow_mul, mul_left_comm] at e
  have le : 2 * (p * c) ≤ p ^ a * (k * m) := ((li.le.trans la).trans (Nat.lt_pow_self hp.1.one_lt).le).trans (Nat.le_mul_of_pos_right _ (mul_pos (by omega) (Nat.pos_of_ne_zero (right_ne_zero_of_mul e0))))
  have vl := fun (j : ℤ) dj t => ne_val (a := j) f ix (by omega) db dj π0 e eb (t := t)
  generalize p ^ a * (k * m) = ε at e le
  obtain ⟨φ, h1, h2⟩ := lattice_exists_surjective_integers_zmod_prime_pow E 1
  choose T T1 T2 using h2
  let ρ : E → E := fun x => Classical.epsilon fun y => ‖x - y‖ < 1
  have ρ1 : ∀ x, ‖x - ρ x‖ < 1 := fun x => Classical.epsilon_spec (p := fun y => ‖x - y‖ < 1) ⟨x, by simp⟩
  have tr : ∀ {x y z : E}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun a b => by simpa using ne_lt a b
  have ρ2 : ∀ x y, ‖x - y‖ < 1 → ρ x = ρ y := fun x y o => congrArg Classical.epsilon (funext fun z => propext ⟨tr (norm_sub_rev x y ▸ o), tr o⟩)
  have r1 : ∀ a ∈ Finset.univ.image (ρ ∘ T), ‖a‖ ≤ 1 := Finset.forall_mem_image.2 fun x _ => by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (T1 x) ((norm_neg _).trans_le (ρ1 (T x)).le))
  let P : E := ⟨π, mπ⟩
  have P0 : P ≠ 0 := norm_pos_iff.1 π0
  obtain ⟨U, u1, u2⟩ := exists_finset_cover_unitBall_card_le_pow r1 P0 π1.le (fun x o => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ x)), by
    have l := tr (((h1 _ _ o (T1 _)).1 (T2 _).symm).trans_lt (by simpa using norm_p_Qb_lt_one)) (ρ1 (T (φ x)))
    rw [Function.comp_apply]
    generalize x - ρ (T (φ x)) = y at l ⊢
    by_cases y0 : y.1 = 0
    · exact (norm_eq_zero.2 y0).trans_le π0.le
    obtain ⟨j, q⟩ := al y y.2 y0
    exact q.trans_le ((zpow_le_zpow_right_of_le_one₀ π0 π1.le ((zpow_lt_one_iff_right_of_lt_one₀ π0 π1).1 (q.symm.trans_lt l))).trans_eq (zpow_one _))⟩) ε
  have cu := Finset.card_le_card_of_surjOn φ (s := U) (t := Finset.univ) fun x _ => (u2 _ (T1 x)).elim fun u o => ⟨u, o.1, ((h1 _ _ (T1 x) o.2.1).2 (o.2.2.trans_eq (e.trans (pow_one _).symm))).symm.trans (T2 x)⟩
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one] at cu
  have q1 : ‖π‖ ^ p < 1 := pow_lt_one₀ π0.le π1 hp.1.ne_zero
  obtain ⟨V, v1, v2⟩ := exists_finset_separated_unitBall_card_eq_pow r1 (pow_ne_zero p P0) ((norm_pow _ _).trans_lt q1) (fun x o y o' n => le_antisymm (by
      simpa [← sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (r1 x o) ((norm_neg _).trans_le (r1 y o')))) (not_lt.1 fun l => n (by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 o
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 o'
    exact ρ2 _ _ (tr (ρ1 _) (tr l (norm_sub_rev (T y) _ ▸ ρ1 _)))))) (ε / (p * c) - 1)
  have n0 := norm_pos_iff.2 η0
  obtain ⟨g, g1, g2⟩ := exists_mem_Ioc_zpow (div_pos s0 n0) ((one_lt_inv₀ (pow_pos π0 p)).2 q1)
  rw [inv_zpow', ← zpow_natCast, ← zpow_mul] at g1 g2
  have d1 := (Nat.le_div_iff_mul_le c0).2 le
  have nm : ∀ x : E, ‖η * (P ^ (p * -g + 1) * x : E)‖ = ‖η‖ * (‖π‖ ^ (p * -g + 1) * ‖x‖) := fun x => by rw [norm_mul]; exact congrArg _ ((norm_mul _ x).trans (by rw [norm_zpow]; rfl))
  refine ⟨V.image (P ^ (p * -g + 1) * ·), ?_, Finset.forall_mem_image.2 fun u o => ⟨?_, Finset.forall_mem_image.2 fun v o' n => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (zpow_ne_zero _ P0)), v1, ← pow_mul]
    refine cu.trans (u1.trans (Nat.pow_le_pow_right (Finset.univ_nonempty.image _).card_pos ((Nat.lt_div_mul_add (a := ε) c0).le.trans ?_)))
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le d1
    rw [hM, show 2 + M - 1 = M + 1 by omega]; nlinarith
  · rw [nm, ← lt_div_iff₀' n0]
    exact ((mul_le_of_le_one_right (by positivity) (v2 u o).1).trans (zpow_le_zpow_right_of_le_one₀ π0 π1.le (by omega))).trans_lt g1
  obtain ⟨j, l, q⟩ := (v2 u o).2 v o' fun f => n (by rw [f])
  rw [← AddSubgroupClass.coe_sub, ← mul_sub, nm, q, norm_pow, ← pow_mul, show ‖P‖ = ‖π‖ from rfl, ← zpow_natCast, ← zpow_add₀ π0.ne']
  refine ⟨?_, fun y o => ?_⟩
  · have : r / s < ‖π‖ ^ (p * (j + 2)) := lt_of_pow_lt_pow_left₀ c (by positivity) (hc.trans_le (by
      rw [← e, ← pow_mul]
      exact pow_le_pow_of_le_one π0.le π1.le ((by ring : p * (j + 2) * c = (j + 2) * (p * c)) ▸ (Nat.le_div_iff_mul_le c0).1 (by omega))))
    rw [← div_lt_iff₀' n0, ← div_mul_div_cancel₀ s0.ne']
    refine (mul_lt_mul this g2 (div_pos s0 n0) (by positivity)).trans_le ?_
    rw [← zpow_natCast, ← zpow_add₀ π0.ne']
    exact zpow_le_zpow_right_of_le_one₀ π0 π1.le (by push_cast; nlinarith [(Nat.one_le_cast.2 hp.1.pos : (1 : ℤ) ≤ p)])
  by_cases y0 : y = 0
  · rw [y0, norm_zero, zero_pow hp.1.ne_zero]; positivity
  refine vl _ (fun d => hp.1.ne_one (Int.natCast_dvd_natCast.1 (show (p : ℤ) ∣ (1 : ℕ) from ?_) |> Nat.dvd_one.1)) y y0 fun σ x y => o σ y (w.2 x)
  simpa using (Int.dvd_add_right (dvd_mul_right _ _)).1 ((Int.dvd_add_left (by simp)).1 d)
end ProPGrothendieck.CurvesOverTowers
