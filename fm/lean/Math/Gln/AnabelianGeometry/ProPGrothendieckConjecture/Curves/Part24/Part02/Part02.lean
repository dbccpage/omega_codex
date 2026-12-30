import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Subgroup
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] {τ : Q →* Multiplicative ℤ_[p]} {k : ℕ} {t : Q}
theorem mem_level_iff_pow_dvd {d} : d ∈ LevelSubgroupAt τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
instance : (LevelSubgroupAt τ k).Normal := ⟨fun a m g => mem_level_iff_pow_dvd.2 (by simpa using mem_level_iff_pow_dvd.1 m)⟩
theorem isOpen_level_of_continuous [TopologicalSpace Q] (c : Continuous τ) : IsOpen (LevelSubgroupAt τ k : Set Q) := by
  convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-k : ℤ) (NeZero.ne (p : ℝ)))).preimage (continuous_toAdd.comp c)
  exact Set.ext fun d => (mem_closedBall_zero_iff.trans (PadicInt.norm_le_pow_iff_mem_span_pow _ k)).symm
theorem inv_pow_mul_pow_mem_level_iff (h : (τ t).toAdd = 1) (i j : ℕ) : (t ^ i)⁻¹ * t ^ j ∈ LevelSubgroupAt τ k ↔ (i : ZMod (p ^ k)) = j := by
  rw [mem_level_iff_pow_dvd, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]; simp [h, neg_add_eq_zero]
omit hp in
theorem freeClassesOnHighLevels_of (r1 : R1) : FreeClassesOnHighLevels := by
  rintro p hp Y I τ U ⟨c, t, tI, t1, bg⟩
  have fU : U.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  filter_upwards [Filter.eventually_ge_atTop (3 * U.toSubgroup.index)] with k hk O hO
  obtain ⟨l, y, z, cl, yI, hz, n⟩ := bg k
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let β := ZMod.finEquiv (p ^ k)
  have hβ : ∀ i : Fin (p ^ k), (β i).val = i := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ k))
    revert β; generalize p ^ k = N at *; subst e; exact fun _ => rfl
  have m : ∀ {d}, d ∈ I ⊓ τ.ker → d ∈ LevelSubgroupAt τ k := fun o => mem_level_iff_pow_dvd.2 (by simp [show τ _ = 1 from o.2])
  refine r1 p Y ⟨_, isOpen_level_of_continuous c⟩ O (hO.trans_le inf_le_right) _ (p ^ k) (fun i => l.comp (MulAut.conjNormal (t ^ i.1)).toMonoidHom) (lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left 3 ?_) hk) (Nat.lt_pow_self hp.out.one_lt)) (fun i => cl.comp (r1_cc _)) fun a h i => by_contra fun o => n ((r1_z _).1 ?_)
  · rw [hO, show (_ ⊓ _ : Subgroup Y.Q).relIndex _ = _ from inf_relIndex_right _ _]
    exact Nat.le_of_dvd fU.1.bot_lt (relIndex_dvd_index_of_normal _ _)
  have := one_mem_of_translation_stable_of_isPGroup (G := Multiplicative (ZMod (p ^ k))) (.of_card (n := k) (by simp)) ⟨⟨⟨{x | ∀ d : LevelSubgroupAt τ k, d.1 ∈ I ⊓ τ.ker → ∑ q, x q * (l (MulAut.conjNormal (t ^ q.toAdd.val) d)).toAdd.toZMod = 0},
    fun a b d o => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, a d o, b d o, add_zero]⟩, by simp⟩, fun c _ a d o => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, a d o, mul_zero]⟩ (fun g x a d o => by
      rw [← a (MulAut.conjNormal (t ^ g⁻¹.toAdd.val) d) ⟨I.mul_mem (I.mul_mem (I.pow_mem tI _) o.1) (I.inv_mem (I.pow_mem tI _)), τ.normal_ker.conj_mem _ o.2 _⟩]
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun q => congrArg (fun a : Multiplicative ℤ_[p] => x (q * g) * PadicInt.toZMod a.toAdd) ?_
      rw [← MulAut.mul_apply, ← map_mul, ← pow_add]
      exact map_conjNormal_eq_of_inv_mul_mem l ((inv_pow_mul_pow_mem_level_iff t1 _ _).2 (by simp)) d) (x := fun q => (a (β.symm q.toAdd)).toZMod) (fun d o => by
      rw [← (r1_z _).2 (h d o), map_sum]
      exact (Fintype.sum_equiv (β.toEquiv.trans ofAdd) _ _ fun i => by simp [hβ]).symm) (fun e => o ((r1_z _).1 (by simpa using congrFun e (ofAdd (β i))))) ⟨y, m yI⟩ yI
  rw [← this, toAdd_prod, map_sum]
  exact Fintype.sum_equiv (β.toEquiv.trans ofAdd) _ _ fun i => by simp [hβ, show z i = MulAut.conjNormal (t ^ i.1) ⟨y, m yI⟩ from Subtype.ext (hz i)]
omit hp in
theorem enoughLayersLemma_of_freeClassesOnHighLevels (fi : FreeClassesOnHighLevels) (r2 : R2) : EnoughLayersLemma := by
  intro p hp Y I τ bg U
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) U.isOpen U.one_mem
  obtain ⟨k, fi, k4⟩ := ((fi p Y I τ N bg).and (Filter.eventually_ge_atTop 4)).exists
  obtain ⟨c, t, tI, t1, -⟩ := bg
  let O : OpenNormalSubgroup Y.Q := ⟨N.toOpenSubgroup ⊓ ⟨LevelSubgroupAt τ k, isOpen_level_of_continuous c⟩, normal_inf_normal N.toSubgroup (LevelSubgroupAt τ k)⟩
  obtain ⟨l₀, c0, id⟩ := fi O rfl
  refine ⟨LevelSubgroupAt τ k, O, l₀, fun d m => hN m.1, c0, fun g m => (id g m).imp fun x o => ⟨trivial, o.2⟩, fun l m cl e => ?_⟩
  obtain ⟨S, le, a, b⟩ := r2 p Y ⟨_, isOpen_level_of_continuous c⟩ O inf_le_right _ l m cl fun g m => (id g m).imp fun x o => ⟨o.1, fun f k => (dvd_iff_dvd_of_dvd_sub (e _)).trans (o.2 f k)⟩
  refine ⟨S, fun b u => ?_, le, ?_, b⟩
  · have s : (p : ℤ_[p]) ^ (b + k) ∣ (τ (u * (t ^ (τ u).toAdd.appr (b + k))⁻¹)).toAdd := by simpa [t1, sub_eq_add_neg] using Ideal.mem_span_singleton.1 ((τ u).toAdd.appr_spec (b + k))
    obtain ⟨d, m, o⟩ := a _ (mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ (k.le_add_left b)).trans s))
    refine ⟨d * t ^ (τ u).toAdd.appr (b + k), mul_mem m.1 (pow_mem tI _), ?_⟩
    rw [mul_inv_rev, ← mul_assoc]
    exact ⟨o, (LevelSubgroupAt τ b).mul_mem (mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ (b.le_add_right k)).trans s)) ((LevelSubgroupAt τ b).inv_mem (mem_level_iff_pow_dvd.2 (by simp [show τ d = 1 from m.2])))⟩
  have := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  have q := k4.trans_lt (Nat.lt_pow_self hp.out.one_lt)
  simpa [index] using Nat.card_le_card_of_injective (fun i : Fin 5 => ((t ^ i.1 : Y.Q) : _ ⧸ S.toSubgroup)) fun i j o => Fin.ext (by
    simpa [ZMod.val_cast_of_lt (i.2.trans_le q), ZMod.val_cast_of_lt (j.2.trans_le q)] using congrArg ZMod.val ((inv_pow_mul_pow_mem_level_iff t1 _ _).1 (le (QuotientGroup.eq.1 o))))
end ProPGrothendieck.CurveTowers.X.E
