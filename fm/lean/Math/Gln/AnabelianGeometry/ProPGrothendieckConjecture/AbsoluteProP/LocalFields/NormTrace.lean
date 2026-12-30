import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [Fact p.Prime] {J J' : Subgroup (G0 p)} {π π' : Qb p}
theorem norm_galois_invariant (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem tr_le (u : IsUniformizerOfFixedField J π) {x : Qb p} (a : IsFixedBySubgroup₅ J x) (b : ‖x‖ < 1) : ‖x‖ ≤ ‖π‖ := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  obtain ⟨k, e⟩ := u.2.2.2 x x0 a
  have c := norm_pos_iff.2 u.2.1
  rw [e, zpow_lt_one_iff_right_of_lt_one₀ c u.2.2.1] at b
  exact e.trans_le ((zpow_le_zpow_right_of_le_one₀ c u.2.2.1.le b).trans_eq (zpow_one _))
theorem tr_step (l : L1) (h : J' ≤ J) (hi : J ≤ PadicInertiaSubgroup₂ p) (u : IsUniformizerOfFixedField J π) (u' : IsUniformizerOfFixedField J' π') {k : ℕ} (k0 : 0 < k) (e : ‖π‖ = ‖π'‖ ^ k) {z : Qb p} (f : IsFixedBySubgroup₅ J' z) :
    ∃ (s : Qb p) (i : Fin k), IsFixedBySubgroup₅ J s ∧ ‖z - s * π' ^ i.1‖ ≤ ‖π'‖ * ‖z‖ := by
  obtain rfl | z0 := eq_or_ne z 0
  · exact ⟨0, ⟨0, k0⟩, fun g _ => map_zero g, by simp⟩
  obtain ⟨n, hn⟩ := u'.2.2.2 z z0 f
  have k1 : (0 : ℤ) < k := by exact_mod_cast k0
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n k1.ne')
  have y1 : ‖π ^ (n / k) * π' ^ r‖ = ‖z‖ := by
    rw [norm_mul, norm_zpow, norm_pow, e, hn, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (norm_ne_zero_iff.2 u'.2.1), ← hr, Int.mul_ediv_add_emod]
  have y0 : π ^ (n / k) * π' ^ r ≠ 0 := norm_ne_zero_iff.1 (y1 ▸ norm_ne_zero_iff.2 z0)
  obtain ⟨ζ, ⟨a, b⟩, -⟩ := (l p).2.1 (z / (π ^ (n / k) * π' ^ r)) (by rw [norm_div, y1, div_self (norm_ne_zero_iff.2 z0)])
  have fz : IsFixedBySubgroup₅ J ζ := fun g o => (mem_fixingSubgroup_iff _).1 (hi o) ζ a
  refine ⟨ζ * π ^ (n / k), ⟨r, by have := Int.emod_lt_of_pos n k1; omega⟩, fun g o => by rw [map_mul, map_zpow₀, fz g o, u.1 g o], ?_⟩
  have := tr_le u' (fun g o => by rw [map_sub, map_div₀, map_mul, map_zpow₀, map_pow, f g o, fz g (h o), u.1 g (h o), u'.1 g o]) b
  rw [mul_assoc, ← div_mul_cancel₀ z y0, ← sub_mul, norm_mul, div_mul_cancel₀ z y0, y1]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
theorem tr_gen (l : L1) (h : J' ≤ J) (hi : J ≤ PadicInertiaSubgroup₂ p) (c : IsClosed (J' : Set (G0 p))) [(J'.subgroupOf J).FiniteIndex] (u : IsUniformizerOfFixedField J π) (u' : IsUniformizerOfFixedField J' π') : ‖π‖ = ‖π'‖ ^ J'.relIndex J := by
  have := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  have q0 := norm_pos_iff.2 u'.2.1
  have q1 := u'.2.2.1
  obtain ⟨k, e⟩ := u'.2.2.2 π u.2.1 fun g o => u.1 g (h o)
  have k0 : 0 < k := (zpow_lt_one_iff_right_of_lt_one₀ q0 q1).1 (e ▸ u.2.2.1)
  lift k to ℕ using k0.le
  rw [zpow_natCast] at e
  have ix : J'.relIndex J = Fintype.card (J ⧸ J'.subgroupOf J) := Nat.card_eq_fintype_card
  rw [e, ix]; congr 1
  refine le_antisymm ?_ ?_
  · have := tr_le u (x := ∏ c : J ⧸ J'.subgroupOf J, c.out.1 π') (fun g o => by
      rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm (⟨g, o⟩ : J)) fun c : J ⧸ J'.subgroupOf J => c.out.1 π']
      refine Finset.prod_congr rfl fun c _ => ?_
      obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (J'.subgroupOf J) (⟨g, o⟩ * c.out)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, e]
      change _ = g (c.out.1 (t.1.1 π'))
      rw [u'.1 t.1.1 t.2]) (by simpa [norm_galois_invariant] using pow_lt_one₀ q0.le q1 Fintype.card_ne_zero)
    simp only [norm_prod, norm_galois_invariant, Finset.prod_const, Finset.card_univ, e] at this
    exact (pow_le_pow_iff_right_of_lt_one₀ q0 q1).1 this
  · let ρ : J ⧸ J'.subgroupOf J → IntermediateField.fixedField J' →* Qb p := fun c => (c.out.1.toAlgHom.comp (IntermediateField.val _)).toRingHom.toMonoidHom
    have inj : Function.Injective ρ := fun a b o => by
      rw [← a.out_eq, ← b.out_eq]
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ((InfiniteGalois.fixingSubgroup_fixedField ⟨J', c⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => ?_)))
      exact a.out.1.symm_apply_eq.2 (DFunLike.congr_fun o ⟨x, m⟩).symm
    have li := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ _).comp ρ inj)
    refine (LinearIndependent.fintype_card_le_finrank (R := Qb p) (b := fun (c : J ⧸ J'.subgroupOf J) (i : Fin k) => c.out.1 (π' ^ i.1)) (Fintype.linearIndependent_iff.2 fun a o => li a ?_)).trans_eq (by simp)
    have b : ∀ m z, IsFixedBySubgroup₅ J' z → ‖∑ c, a c * c.out.1 z‖ ≤ ‖π'‖ ^ m * ((∑ c, ‖a c‖) * ‖z‖) := fun m => by
      induction m with
      | zero => intro z _; simpa [norm_galois_invariant, Finset.sum_mul] using norm_sum_le Finset.univ fun c => a c * c.out.1 z
      | succ m ih =>
        intro z f
        obtain ⟨s, i, fs, n⟩ := tr_step l h hi u u' (by exact_mod_cast k0) e f
        have t : ∑ c, a c * c.out.1 (z - s * π' ^ i.1) = ∑ c, a c * c.out.1 z - s * ∑ c, a c * c.out.1 (π' ^ i.1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by rw [map_sub, map_mul, fs _ c.out.2]; ring
        have w : ∑ c, a c * c.out.1 (π' ^ i.1) = 0 := by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun o i
        rw [w, mul_zero, sub_zero] at t
        rw [← t, pow_succ, mul_assoc, mul_left_comm ‖π'‖]
        refine (ih _ fun g o => by rw [map_sub, map_mul, map_pow, f g o, fs g (h o), u'.1 g o]).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg q0.le _)
    funext z
    have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).mul_const _) fun m => b m z fun g o => z.2 ⟨g, o⟩
    rw [zero_mul, norm_le_zero_iff] at this
    rw [Finset.sum_apply]; exact this
theorem tr_of (l : L1) : InertiaUniformizerNormPower := fun p _ G _ G' h o π π' u u' => by
  have := G'.quotient_finite_of_isOpen o
  have : G'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ((G' ⊓ PadicInertiaSubgroup₂ p).subgroupOf (G ⊓ PadicInertiaSubgroup₂ p)).FiniteIndex := Subgroup.finiteIndex_of_le (H := G'.subgroupOf _) fun x m => ⟨m, x.2.2⟩
  exact tr_gen l (inf_le_inf_right _ h) inf_le_right ((G'.isClosed_of_isOpen o).inter ((l p).2.2.2.2 _ (by simp)).2) u u'
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
