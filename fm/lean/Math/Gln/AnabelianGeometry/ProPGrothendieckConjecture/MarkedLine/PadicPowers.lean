import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ProfiniteLimits

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PadicInt

theorem isLocallyConstant_toZModPow₆ (p : ℕ) [hp : Fact p.Prime] (e : ℕ) : IsLocallyConstant (toZModPow e : ℤ_[p] → ZMod (p ^ e)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp.out.pos : (0 : ℝ) < p) (-e : ℤ))] with b hb
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow]
  exact mem_closedBall_iff_norm.1 hb

theorem exists_continuous_padicPow (p : ℕ) [hp : Fact p.Prime] : ForallProPGroups p fun Q _ _ _ => ∃ F : Q × ℤ_[p] → Q, Continuous F ∧ ∀ y (m : ℕ), F (y, m) = y ^ m := by
  intro Q _ _ _ _ _ _ hQ
  choose e he using fun N : OpenNormalSubgroup Q => hQ N.toOpenSubgroup
  let f (N : OpenNormalSubgroup Q) (z : Q × ℤ_[p]) : Q ⧸ N.toSubgroup := (z.1 : Q ⧸ N.toSubgroup) ^ (toZModPow (e N) z.2).val
  have k (N) (y : Q) (u : ℤ_[p]) (m : ℕ) (h : toZModPow (e N) (m : ℤ_[p]) = toZModPow (e N) u) : f N (y, u) = (y ^ m : Q) := by
    show _ ^ (toZModPow (e N) u).val = _
    rw [← h, map_natCast, ZMod.val_natCast, ← he, QuotientGroup.mk_pow]
    exact (pow_eq_pow_mod m pow_card_eq_one').symm
  obtain ⟨F, hF, h⟩ := exists_continuous_lift_of_compatible_quotients f (fun N => ((isLocallyConstant_mk_openNormalSubgroup N).comp_continuous continuous_fst).comp₂ ((isLocallyConstant_toZModPow₆ p (e N)).comp_continuous continuous_snd) fun a b => a ^ b.val)
    fun N N' hle ⟨y, u⟩ g hg => by
      obtain ⟨m, h1, h2⟩ := denseRange_natCast.mem_nhds (((isLocallyConstant_toZModPow₆ p (e N)).eventually_eq u).and ((isLocallyConstant_toZModPow₆ p (e N')).eventually_eq u))
      rw [k _ _ _ _ h1] at hg
      rw [k _ _ _ _ h2]
      exact QuotientGroup.eq.2 (hle (QuotientGroup.eq.1 hg))
  exact ⟨F, hF, fun y m => eq_of_forall_openNormalSubgroup_mk_eq fun N => (h N _).trans (k N y m m rfl)⟩

theorem padicPowers_holds₄ : PW := by
  intro p _ Q _ _ _ _ _ _ hQ
  obtain ⟨F, hF, h⟩ := exists_continuous_padicPow p Q hQ
  have ha (y a b) : F (y, a + b) = F (y, a) * F (y, b) ∧ F (y, a * b) = F (F (y, a), b) := by
    refine denseRange_natCast.induction_on₂ (p := fun a b => F (y, a + b) = F (y, a) * F (y, b) ∧ F (y, a * b) = F (F (y, a), b))
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) (fun a b => ?_) a b
    rw [← Nat.cast_add, ← Nat.cast_mul, h, h, h, h, h, pow_add, pow_mul]
    exact ⟨rfl, rfl⟩
  let E (y : Q) : Multiplicative ℤ_[p] →* Q := .mk' (fun u => F (y, u.toAdd)) fun a b => (ha y _ _).1
  have hc (y) : Continuous fun u => F (y, u) := by fun_prop
  have h1 (y) : E y (.ofAdd 1) = y := show F (y, 1) = y by simpa using h y 1
  have hz (y) (m : ℤ) : F (y, m) = y ^ m := by
    rw [← congrArg (· ^ m) (h1 y), ← map_zpow, ← ofAdd_zsmul, zsmul_one]
    rfl
  refine ⟨Function.curry F, hF, fun y u w => ⟨fun ⟨s, hs, hy, hw⟩ => hw ▸ ?_, fun hw => ⟨E y, (hc y).comp continuous_toAdd, h1 y, hw.symm⟩⟩,
    fun y => ⟨subset_antisymm ?_ (closure_minimal ?_ (isCompact_range (hc y)).isClosed), hz y, ha y⟩⟩
  · refine denseRange_natCast.induction_on (p := fun u => s (.ofAdd u) = F (y, u)) u (isClosed_eq (hs.comp continuous_ofAdd) (hc y)) fun m => ?_
    rw [h, ← hy, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  · rintro _ ⟨u, rfl⟩
    refine denseRange_natCast.induction_on (p := fun u => F (y, u) ∈ closure (Subgroup.zpowers y : Set Q)) u (isClosed_closure.preimage (hc y)) fun m => ?_
    exact subset_closure (h y m ▸ Subgroup.npow_mem_zpowers y m)
  · rintro _ ⟨m, rfl⟩
    exact ⟨m, hz y m⟩
end ProPGrothendieck.MarkedLine
