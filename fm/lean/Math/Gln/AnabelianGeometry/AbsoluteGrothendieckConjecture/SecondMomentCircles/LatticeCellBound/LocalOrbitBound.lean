import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.UniformLevel

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_close_principalUnit {ι : Type} (κ : ℕ) (hκ : 2 ≤ κ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (hss : ∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) (x : Lat p ι) (hx : s' x ∈ U2 p) :
    ‖s x‖ = 1 := by
  have h1 : ‖s' x‖ = 1 := U2_norm hx
  have : ‖s x - s' x‖ < ‖s' x‖ := by
    rw [h1]; exact lt_of_le_of_lt (hss x) (prime_zpow_neg_lt_one κ (by omega))
  rw [ultrametric_norm_eq_of_norm_sub_lt this, h1]

theorem aeval_apply_comm_of_commute {ι : Type} (Φ ρ : Module.End ℤ_[p] (Lat p ι)) (h : ρ * Φ = Φ * ρ)
    (q : ℤ_[p][X]) (x : Lat p ι) : aeval Φ q (ρ x) = ρ (aeval Φ q x) :=
  (LinearMap.congr_fun (commute_aeval_of_commute₄ Φ ρ h q) x).symm

theorem L4c_thm (h3 : VanishingOfOrderTwoGrowth p) (hLOC : LocalProperty p) (hUNI : AuxiliaryLinearStatement p) (hU1 : U1_Cut p)
    (hORB : FreeOrbitSumBound p) : BoundFromPushforwardBound p := by
  intro ι _ μ Φ S u u' K κ s s' G _ _ ρ γ Y g R hSU hΦ hu hu' hK hκ hκK hs hs' hss
    hρΦ hρs hρs' hρI hfree hO hF hR hI hSc hY hγ hg hR0 hB
  classical
  have huu : u ≠ u' := by
    intro e
    rw [e, sub_self, norm_zero] at hK
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact (zpow_pos hp0 _).ne' hK.symm
  have hYρ : ∀ h x, s' x ∈ U2 p → Y (ρ h x) = (ρ h (Y x).1, ρ h (Y x).2) := by
    intro h x hx
    have hx' : s' (ρ h x) ∈ U2 p := by rw [hρs']; exact hx
    have hsx : s x ≠ 0 := by
      intro e; have := norm_eq_one_of_close_principalUnit κ hκ s s' hss x hx; rw [e, norm_zero] at this; norm_num at this
    have hs'x : s' x ≠ 0 := by
      intro e; have := U2_norm hx; rw [e, norm_zero] at this; norm_num at this
    obtain ⟨a1, a2⟩ := hY x hx
    obtain ⟨b1, b2⟩ := hY (ρ h x) hx'
    rw [hρs, aeval_apply_comm_of_commute Φ (ρ h) (hρΦ h), ← a1, map_smul] at b1
    rw [hρs', aeval_apply_comm_of_commute Φ (ρ h) (hρΦ h), ← a2, map_smul] at b2
    exact Prod.ext (smul_right_injective _ hsx b1) (smul_right_injective _ hs'x b2)
  have hmemρ : ∀ h x, (s' (ρ h x) ∈ U2 p ∧ ‖s (ρ h x) - γ * s' (ρ h x)‖ ≤ InvPrimePow₂ p K) ↔
      (s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K) := by
    intro h x; rw [hρs, hρs']
  have hgρ : ∀ h x, g (ρ h x) = g x := by
    intro h x
    by_cases hm : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K
    · rw [(hg x).1 hm, (hg _).1 ((hmemρ h x).mpr hm)]
    · rw [(hg x).2 hm, (hg _).2 (fun e => hm ((hmemρ h x).mp e))]
  have hinv : ∀ h (F1 F2 : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p]),
      (∀ y, F2 y = F1 (ρ h y.1, ρ h y.2)) →
      push p (res p μ g) Y F2 = push p (res p μ g) Y F1 := by
    intro h F1 F2 hF
    simp only [base_push_apply, base_res_apply]
    apply hρI h
    intro x
    show g x * F2 (Y x) = g (ρ h x) * F1 (Y (ρ h x))
    by_cases hm : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K
    · rw [hgρ, hYρ h x hm.1, hF]
    · rw [hgρ, (hg x).2 hm, zero_mul, zero_mul]
  have hvan : ∀ F1 : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p],
      (∀ x, s' x ∈ U2 p → ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K →
        aeval Φ ((X - C u) * (X - C u')) x = 0 → F1 (Y x) = 0) →
      push p (res p μ g) Y F1 = 0 := by
    intro F1 hF1
    simp only [base_push_apply, base_res_apply]
    apply dist_eq_zero_of_vanish_on_two_eigenspaces h3 hLOC hUNI hU1 μ Φ S u u' κ s s' hSU hΦ hu hu' huu hκ hs hs' hss hO hF hR
      hI hSc
    intro x hx
    show g x * F1 (Y x) = 0
    by_cases hm : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K
    · rcases hx with hx | hx
      · exact absurd hm.1 hx
      · rw [hF1 x hm.1 hm.2 hx, mul_zero]
    · rw [(hg x).2 hm, zero_mul]
  let Kc : Set (Lat p ι) := {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K ∧
    aeval Φ ((X - C u) * (X - C u')) x = 0}
  have hsc : Continuous s := LinearMap.continuous_on_pi s
  have hs'c : Continuous s' := LinearMap.continuous_on_pi s'
  have hKc : IsCompact Kc := by
    apply IsClosed.isCompact
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_le (continuous_norm.comp (hs'c.sub continuous_const)) continuous_const
    · exact isClosed_le (continuous_norm.comp (hsc.sub (continuous_const.mul hs'c)))
        continuous_const
    · exact isClosed_eq (LinearMap.continuous_on_pi _) continuous_const
  let D : G → Lat p ι → Lat p ι × Lat p ι := fun h x => (ρ h (Y x).1 - (Y x).1, ρ h (Y x).2 - (Y x).2)
  have hD : ∀ h, Continuous (D h) := by
    intro h
    have hρc : Continuous (ρ h) := LinearMap.continuous_on_pi _
    exact Continuous.prodMk
      ((hρc.comp (continuous_fst.comp Y.continuous)).sub (continuous_fst.comp Y.continuous))
      ((hρc.comp (continuous_snd.comp Y.continuous)).sub (continuous_snd.comp Y.continuous))
  have hne : ∀ h, h ≠ 1 → ∀ x ∈ Kc, D h x ≠ 0 := by
    intro h h1 x hx hD0
    apply h1
    obtain ⟨hx1, hx2, hx3⟩ := hx
    have e1 : ρ h (Y x).1 = (Y x).1 := sub_eq_zero.mp (congrArg Prod.fst hD0)
    have e2 : ρ h (Y x).2 = (Y x).2 := sub_eq_zero.mp (congrArg Prod.snd hD0)
    have hYe : Y (ρ h x) = Y x := by rw [hYρ h x hx1, e1, e2]
    have hx' : s' (ρ h x) ∈ U2 p := by rw [hρs']; exact hx1
    have q1 := (hY (ρ h x) hx').1
    have q2 := (hY (ρ h x) hx').2
    rw [hYe, hρs] at q1
    rw [hYe, hρs'] at q2
    rw [(hY x hx1).1] at q1
    rw [(hY x hx1).2] at q2
    have hk : aeval Φ ((X - C u) * (X - C u')) (ρ h x) = 0 := by
      rw [aeval_apply_comm_of_commute Φ (ρ h) (hρΦ h), hx3, map_zero]
    have := eq_of_two_eigenprojectors_eq Φ S hΦ u u' hu hu' huu (ρ h x) x hk hx3 q1.symm q2.symm
    exact hfree h x hx1 hx3 this
  obtain ⟨n, hn⟩ := exists_uniform_level_nonvanishing Kc hKc D hD hne
  let A := (ι → ZMod (p ^ n)) × (ι → ZMod (p ^ n))
  let red2 : Lat p ι × Lat p ι → A := fun y => (latticeReduceModPow n y.1, latticeReduceModPow n y.2)
  have hP : ∀ h x, latticeReduceModPow n (ρ h x) = latticeReduceModPow n (ρ h (latticeStandardLift n (latticeReduceModPow n x))) :=
    fun h x => latticeReduceModPow_lin n (ρ h) _ _ (latticeReduceModPow_lift n (latticeReduceModPow n x)).symm
  let act : G → A → A := fun h a => (latticeReduceModPow n (ρ h (latticeStandardLift n a.1)), latticeReduceModPow n (ρ h (latticeStandardLift n a.2)))
  let _ : MulAction G A :=
    { smul := act
      one_smul := fun a => by
        show act 1 a = a
        simp only [act, map_one, Module.End.one_apply, latticeReduceModPow_lift, Prod.mk.eta]
      mul_smul := fun h1 h2 a => by
        show act (h1 * h2) a = act h1 (act h2 a)
        simp only [act, map_mul, Module.End.mul_apply]
        rw [← hP h1, ← hP h1] }
  have homologyReduction_act : ∀ h y, red2 (ρ h y.1, ρ h y.2) = h • red2 y := fun h y =>
    Prod.ext (hP h y.1) (hP h y.2)
  have hred2 : IsLocallyConstant red2 := by
    rw [IsLocallyConstant.iff_continuous]
    exact Continuous.prodMk ((latticeReduceModPow_cont n).comp continuous_fst)
      ((latticeReduceModPow_cont n).comp continuous_snd)
  let ind : A → LocallyConstant (Lat p ι × Lat p ι) ℂ_[p] := fun a =>
    ⟨fun y => if red2 y = a then 1 else 0, hred2.comp (fun b => if b = a then (1 : ℂ_[p]) else 0)⟩
  have hind : ∀ a y, ind a y = if red2 y = a then 1 else 0 := fun a y => rfl
  let f : A → ℂ_[p] := fun a => push p (res p μ g) Y (ind a)
  have hsum : μ g = ∑ a, f a := by
    have h1 : (1 : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p]) = ∑ a, ind a := by
      ext y
      have hT : ∀ T : Finset A, (∑ a ∈ T, ind a) y = ∑ a ∈ T, ind a y := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert b T hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, LocallyConstant.add_apply, ih]
      rw [hT]
      simp only [hind]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      rfl
    have h2 : μ g = push p (res p μ g) Y 1 := by
      simp only [base_push_apply, base_res_apply]
      congr 1; ext x; simp
    rw [h2, h1, map_sum]
  have hfinv : ∀ (h : G) (a : A), f (h • a) = f a := by
    intro h a
    symm
    apply hinv h (ind (h • a)) (ind a)
    intro y
    simp only [hind, homologyReduction_act, smul_left_cancel_iff]
  have hfR : ∀ a, ‖f a‖ ≤ R := by
    intro a
    apply hB (ind a) {y | red2 y = a}
    intro y
    constructor
    · intro hy; rw [hind, if_pos (show red2 y = a from hy)]
    · intro hy; rw [hind, if_neg (show ¬ red2 y = a from hy)]
  have hffree : ∀ a, f a ≠ 0 → MulAction.stabilizer G a = ⊥ := by
    intro a hfa
    rw [Subgroup.eq_bot_iff_forall]
    intro h hh
    rw [MulAction.mem_stabilizer_iff] at hh
    by_contra h1
    apply hfa
    apply hvan
    intro x hx1 hx2 hx3
    rw [hind, if_neg]
    intro hra
    apply hn h h1 x ⟨hx1, hx2, hx3⟩
    intro i
    have e : red2 (ρ h (Y x).1, ρ h (Y x).2) = red2 (Y x) := by
      rw [homologyReduction_act, hra]; exact hh
    have e1 : latticeReduceModPow n (ρ h (Y x).1) = latticeReduceModPow n (Y x).1 := congrArg Prod.fst e
    have e2 : latticeReduceModPow n (ρ h (Y x).2) = latticeReduceModPow n (Y x).2 := congrArg Prod.snd e
    exact ⟨(latticeReduceModPow_eq_iff n _ _).mp e1 i, (latticeReduceModPow_eq_iff n _ _).mp e2 i⟩
  rw [hsum]
  exact hORB G A f R hR0 hfinv hfR hffree

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
