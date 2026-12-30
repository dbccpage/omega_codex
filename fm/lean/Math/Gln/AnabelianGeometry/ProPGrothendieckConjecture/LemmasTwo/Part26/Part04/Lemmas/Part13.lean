import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem mem_of_solvable_quotient_of_characters_trivial {G k : Type} [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Field k] [IsAlgClosed k] [CharZero k] (sol : ∃ n, derivedSeries G n ≤ N)
    (h : ∀ χ : G →* k, (∀ y ∈ N, χ y = 1) → ∀ y, χ y = 1) (y : G) : y ∈ N := by
  have : Group.IsSolvable (G ⧸ N) := (Group.isSolvable_def _).2 (sol.imp fun n o => eq_bot_iff.2 ((derivedSeries_le_map_derivedSeries (QuotientGroup.mk'_surjective N) n).trans (by
    rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']; exact o)))
  by_contra hy
  have : Nontrivial (G ⧸ N) := ⟨⟨(y : G ⧸ N), 1, fun e => hy ((QuotientGroup.eq_one_iff y).1 e)⟩⟩
  obtain ⟨q, -, hq⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ N))
  have a1 : Abelianization.of q ≠ 1 := fun e => hq ((QuotientGroup.eq_one_iff q).1 e)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization (G ⧸ N)) k a1
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  exact hφ (Units.ext (h ((Units.coeHom k).comp (φ.comp (Abelianization.of.comp (QuotientGroup.mk' N)))) (fun y hy => by simp [(QuotientGroup.eq_one_iff y).2 hy]) z))
section
variable {p : ℕ} [Fact p.Prime]
theorem eq_one_of_pow_eq_one_of_valuation_sub_one_lt {F : Type} [Field F] [Algebra (Qb p) F] {W : ValuationSubring F} (pc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) {n : ℕ} (hn : ¬ p ∣ n) {u : F} (u1 : u ^ n = 1)
    (u2 : W.valuation (u - 1) < 1) : u = 1 := by
  by_contra q
  have s : ∑ i ∈ Finset.range n, u ^ i = 0 := (mul_eq_zero.1 ((geom_sum_mul u n).trans (by rw [u1, sub_self]))).resolve_right (sub_ne_zero.2 q)
  have n0 : n ≠ 0 := fun e => hn (e ▸ dvd_zero p)
  have w1 : W.valuation u = 1 := (pow_eq_one_iff.1 (by rw [← map_pow, u1, map_one] : W.valuation u ^ n = 1)).resolve_right n0
  have k : ∀ m : ℕ, W.valuation (u ^ m - 1) < 1 ∧ W.valuation (∑ i ∈ Finset.range m, u ^ i - m) < 1 := fun m => m.rec (by simp) fun m ⟨a, b⟩ =>
    ⟨by rw [show u ^ (m + 1) - 1 = u * (u ^ m - 1) + (u - 1) by ring]; exact (W.valuation.map_add _ _).trans_lt (max_lt (by rwa [map_mul, w1, one_mul]) u2),
      by rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]; exact (W.valuation.map_add _ _).trans_lt (max_lt b a)⟩
  have h := (k n).2
  rw [s, zero_sub, Valuation.map_neg, ← map_natCast (algebraMap (Qb p) F)] at h
  have c := (W.valuation_le_one_iff _).2 (pc (n : Qb p)⁻¹ (by
    rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact inv_le_one_of_one_le₀ (not_lt.1 (mt Padic.norm_natCast_lt_one_iff.1 hn))))
  rw [map_inv₀, map_inv₀] at c
  exact c.not_gt ((one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 n0))))).2 h)
end
theorem solubleTameCoveringsSplit_of (km : Z.TowerLayersStatement) (we : DiscDivisorsPrincipal) (de : DiscLiftsToPointField) : SolubleTameCoveringsSplit := by
  intro p _ X U O W s le nm dk hp ⟨n, sol⟩ d hd
  obtain ⟨U', W', hU', lo, dk', -, -⟩ := de p X U O W s le nm dk
  have fxU := (km p X U' _ rfl).2.2.2.2.2.1
  have fxO := (km p X O _ rfl).2.2.2.2.2.1
  have leU : U'.toSubgroup ≤ U.toSubgroup := fun d h => ((hU' d).1 h).1
  have leO : O.toSubgroup ≤ U'.toSubgroup := fun d h => (hU' d).2 ⟨le h, fun a m _ => by rw [(fxO a).1 m d h, sub_self, map_zero]; exact zero_lt_one⟩
  have nm' : (O.toSubgroup.subgroupOf U').Normal := ⟨fun x hx g => nm.conj_mem ⟨x.1, leU x.2⟩ hx ⟨g.1, leU g.2⟩⟩
  have pm : ¬ p ∣ O.toSubgroup.relIndex U' := fun h => hp (h.trans ⟨_, (Subgroup.relIndex_mul_relIndex _ _ _ leO leU).symm⟩)
  have m0 : O.toSubgroup.relIndex U' ≠ 0 := fun e => pm (e ▸ dvd_zero p)
  have : (O.toSubgroup.subgroupOf U').FiniteIndex := ⟨m0⟩
  refine mem_of_solvable_quotient_of_characters_trivial (k := Qb p) (O.toSubgroup.subgroupOf U') ⟨n, fun x hx => sol (map_derivedSeries_le_derivedSeries (Subgroup.inclusion leU) n ⟨x, hx, rfl⟩)⟩ (fun χ hχ d => ?_) ⟨d, (hU' d).2 hd⟩
  have cm : ∀ y, χ y ^ O.toSubgroup.relIndex U' = 1 := fun y => by rw [← map_pow]; exact hχ _ (Subgroup.pow_index_mem _ y)
  have lc : IsLocallyConstant χ := (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{y | x⁻¹ * y ∈ O.toSubgroup.subgroupOf U'},
    O.isOpen.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id)), by simp [one_mem], fun y hy => by
      calc χ y = χ (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
        _ = χ x := by rw [map_mul, hχ _ hy, mul_one]⟩
  obtain ⟨y, y0, hy⟩ := (km p X U' _ rfl).2.2.2.2.2.2.2 χ lc
  obtain ⟨g, gm, g1, g2⟩ := we p X U' O W' s leO nm' dk' y y0 _ m0 ((fxU _).2 fun d hd => by rw [map_pow, hy ⟨d, hd⟩, smul_pow, cm, one_smul])
  have az : ∀ d : U'.toSubgroup, X.T.af d (g * y) = χ d • (g * y) := fun d => by rw [map_mul, (fxU g).1 gm d d.2, hy, mul_smul_comm]
  have w1 : W'.valuation (g * y) = 1 := (pow_eq_one_iff.1 (by
    rw [← map_pow, ← add_sub_cancel 1 ((g * y) ^ _)]; exact W'.valuation.map_one_add_of_lt g2 : W'.valuation (g * y) ^ O.toSubgroup.relIndex U' = 1)).resolve_right m0
  have h := (dm_of_lo_of_dk km lo dk' leO d.2 ((hU' d).1 d.2)).2 _ ((fxO _).2 fun e he => by rw [az ⟨e, leO he⟩, hχ _ he, one_smul])
    (IsIntegral.of_pow (Nat.pos_of_ne_zero m0) (isIntegral_algebraMap (x := (⟨_, g1⟩ : W'.A))))
  rw [az, Algebra.smul_def, ← sub_one_mul, map_mul, w1, mul_one] at h
  exact (algebraMap (Qb p) X.T.KK).injective ((eq_one_of_pow_eq_one_of_valuation_sub_one_lt dk'.1.2.2.1 pm (by rw [← map_pow, cm, map_one]) h).trans (map_one _).symm)
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
