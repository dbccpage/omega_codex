import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.UnitLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Cocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.TateBound

noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.PadicGaloisTowers.Gal Filter Topology

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem mem_closed_subgroup_of_cyclotomicChar_sub_one_le_atEveryPrime (hp3 : 2 ≤ p) (V Z : Subgroup (padicInertiaSubgroup p)) (hZ : IsClosed (Z : Set (padicInertiaSubgroup p)))
    (hZV : Z ≤ V) (h0 : V ⊓ cyclotomicCharKer p ≤ Z) {γ : padicInertiaSubgroup p} (hγ : γ ∈ Z) {l : ℕ} (hl : 2 ≤ l)
    (hn : ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) (σ : padicInertiaSubgroup p) (hσ : σ ∈ V)
    (hσl : ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) : σ ∈ Z := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨hnat, hadd, hnorm, lg, -, hlg, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.Claim.padicIntPowLogProps_holds_atEveryPrime (p := p) hp3 _ l hl hn
  let t : ℕ → Set (padicInertiaSubgroup p) := fun M =>
    (Z : Set (padicInertiaSubgroup p)) ∩ {z | ‖inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p z‖ ≤ (p : ℝ) ^ (-(M : ℤ))}
  have hcl : ∀ M, IsClosed (t M) := fun M =>
    hZ.inter (isClosed_le (continuous_const.sub inertiaCyclotomicChar_cont).norm continuous_const)
  have hdec : ∀ M, t (M + 1) ⊆ t M := fun M z hz =>
    ⟨hz.1, le_trans hz.2 (zpow_le_zpow_right₀ hp1.le (by push_cast; omega))⟩
  have hne : ∀ M, (t M).Nonempty := fun M => by
    set x := lg (inertiaCyclotomicCharVal p σ)
    refine ⟨γ ^ x.appr M, Z.pow_mem hγ _, ?_⟩
    have h1 := hadd (x.appr M) (x - x.appr M)
    rw [add_sub_cancel, hlg _ hσl, hnat] at h1
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ M).2 (PadicInt.appr_spec M x)
    change ‖inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p (γ ^ x.appr M)‖ ≤ _
    rw [AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.cyclotomicChar_map_pow₂, h1, ← mul_sub_one, norm_mul, hnorm]
    calc _ ≤ 1 * ((p : ℝ) ^ (-(M : ℤ)) * 1) := by
          gcongr <;> exact PadicInt.norm_le_one _
      _ = _ := by ring
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hz
  have he : inertiaCyclotomicCharVal p σ = inertiaCyclotomicCharVal p z := by
    by_contra hne0
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hne0))
      (inv_lt_one_of_one_lt₀ hp1)
    have : ‖inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p z‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := (hz M).2
    rw [zpow_neg, zpow_natCast, ← inv_pow] at this
    linarith
  have h3 : z⁻¹ * σ ∈ Z := h0 ⟨V.mul_mem (V.inv_mem (hZV (hz 0).1)) hσ, by
    show z⁻¹ * σ ∈ (inertiaCyclotomicChar p).ker
    rw [MonoidHom.mem_ker, map_mul, map_inv, Units.ext he, inv_mul_cancel]⟩
  simpa using Z.mul_mem (hz 0).1 h3

theorem tate_bound_twisted_operator_atEveryPrime (hp3 : 2 ≤ p) (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p)))
    {m : ℤ} (hm : m ≠ 0) : ∃ γ ∈ V, ∃ C : ℝ, 0 < C ∧ ∀ o : ℂ_[p],
      (∀ h ∈ V ⊓ cyclotomicCharKer p, h • o = o) → ‖o‖ ≤ C * ‖cyclotomicCharZPow₂ m γ * γ • o - o‖ := by
  obtain ⟨γ, l, hγ, hl, hn⟩ := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.exists_mem_norm_cyclotomicChar_sub_one_eq_atEveryPrime V hV
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.AbelRelationTateTwists.U.tate_bound_cyclotomic_twist_of_ne_zero_atEveryPrime hp3 hm V hV
  refine ⟨γ, hγ, (p : ℝ) ^ ((l : ℝ) + cT), Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _,
    fun o ho => hcT l o _ fun σ hσ hσl => ?_⟩
  set r := ‖cyclotomicCharZPow₂ m γ * γ • o - o‖ with hr
  let Z : Subgroup (padicInertiaSubgroup p) :=
    { carrier := (V : Set (padicInertiaSubgroup p)) ∩ {g | ‖cyclotomicCharZPow₂ m g * g • o - o‖ ≤ r}
      mul_mem' := by
        rintro g h ⟨hg, hg2⟩ ⟨hh, hh2⟩
        refine ⟨V.mul_mem hg hh, ?_⟩
        change ‖cyclotomicCharZPow₂ m (g * h) * (g * h) • o - o‖ ≤ r
        rw [twisted_coboundary_mul]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hg2)
        rw [norm_mul, norm_cyclotomicCharZPow, one_mul, b_isom]; exact hh2
      one_mem' := ⟨V.one_mem, by
        change ‖cyclotomicCharZPow₂ m 1 * (1 : padicInertiaSubgroup p) • o - o‖ ≤ r
        rw [cyclotomicCharZPow_eq_one_of_mem_ker m (one_mem _), padicInertia_one_smul₂, one_mul, sub_self, norm_zero]; positivity⟩
      inv_mem' := by
        rintro g ⟨hg, hg2⟩
        refine ⟨V.inv_mem hg, ?_⟩
        have e := twisted_coboundary_mul m o g g⁻¹
        rw [mul_inv_cancel, cyclotomicCharZPow_eq_one_of_mem_ker m (one_mem _), padicInertia_one_smul₂, one_mul, sub_self] at e
        have e2 := congrArg norm (eq_neg_of_add_eq_zero_left e.symm)
        rw [norm_mul, norm_cyclotomicCharZPow, one_mul, b_isom, norm_neg] at e2
        change ‖cyclotomicCharZPow₂ m g⁻¹ * g⁻¹ • o - o‖ ≤ r
        rw [e2]; exact hg2 }
  have hZ : IsClosed (Z : Set (padicInertiaSubgroup p)) := (V.isClosed_of_isOpen hV).inter (isClosed_le
    (((continuous_cyclotomicCharZPow m).mul (sub_orbit_cont (padicInertiaSubgroup p) o)).sub continuous_const).norm
    continuous_const)
  exact (mem_closed_subgroup_of_cyclotomicChar_sub_one_le_atEveryPrime hp3 V Z hZ (fun g hg => hg.1) (fun g hg => ⟨hg.1, by
    change ‖cyclotomicCharZPow₂ m g * g • o - o‖ ≤ r
    rw [cyclotomicCharZPow_eq_one_of_mem_ker m hg.2, ho g hg, one_mul, sub_self, norm_zero]; positivity⟩)
    (γ := γ) ⟨hγ, hr.ge⟩ hl hn σ hσ ((AbsoluteGrothendieck.AbelRelationTateTwists.U.isOneModPow_iff_norm_sub_one_le l _).1 hσl)).2

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
