import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.OpenSubgroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.EveryLattice

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def cyclotomicTwistAction (i : ℕ) (σ : padicInertiaSubgroup p) (y : ℂ_[p]) : ℂ_[p] :=
  (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) ^ i * σ • y

theorem rankOneBaseCp_iota_eq_padicIntToCp (a : ℤ_[p]) : (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι a = padicIntToCp a := rfl

theorem padicInertia_smul_pow (σ : padicInertiaSubgroup p) (x : ℂ_[p]) (n : ℕ) : σ • x ^ n = (σ • x) ^ n :=
  map_pow (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x n

theorem cyclotomicTwistAction_one {i : ℕ} (y : ℂ_[p]) : cyclotomicTwistAction i (1 : padicInertiaSubgroup p) y = y := by
  unfold cyclotomicTwistAction
  rw [map_one, Units.val_one, map_one, one_pow, one_mul, inertia_one_smul]

theorem cyclotomicTwistAction_mul {i : ℕ} (σ τ : padicInertiaSubgroup p) (y : ℂ_[p]) :
    cyclotomicTwistAction i (σ * τ) y = cyclotomicTwistAction i σ (cyclotomicTwistAction i τ y) := by
  unfold cyclotomicTwistAction
  rw [map_mul, Units.val_mul, map_mul, inertia_mul_smul₂, inertia_smul_mul₂, padicInertia_smul_pow,
    AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe, mul_pow]
  ring

theorem cyclotomicTwistAction_sub {i : ℕ} (σ : padicInertiaSubgroup p) (y z : ℂ_[p]) :
    cyclotomicTwistAction i σ (y - z) = cyclotomicTwistAction i σ y - cyclotomicTwistAction i σ z := by
  unfold cyclotomicTwistAction
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_sub, mul_sub]

theorem cyclotomicTwistAction_sum {i : ℕ} {ι : Type*} (s : Finset ι) (σ : padicInertiaSubgroup p) (f : ι → ℂ_[p]) :
    cyclotomicTwistAction i σ (∑ j ∈ s, f j) = ∑ j ∈ s, cyclotomicTwistAction i σ (f j) := by
  unfold cyclotomicTwistAction
  rw [inertia_smul_finset_sum, Finset.mul_sum]

theorem norm_cyclotomicTwistAction {i : ℕ} (σ : padicInertiaSubgroup p) (y : ℂ_[p]) : ‖cyclotomicTwistAction i σ y‖ = ‖y‖ := by
  unfold cyclotomicTwistAction
  rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, PadicInt.norm_units, one_pow, one_mul,
    norm_inertia_smul]

theorem cyclotomicTwistAction_mul_of_fixed {i : ℕ} (σ : padicInertiaSubgroup p) (y x : ℂ_[p]) (hx : σ • x = x) :
    cyclotomicTwistAction i σ (y * x) = cyclotomicTwistAction i σ y * x := by
  unfold cyclotomicTwistAction
  rw [inertia_smul_mul₂, hx, mul_assoc]

theorem cyclotomicTwistAction_mul_smul {i : ℕ} (σ : padicInertiaSubgroup p) (y x : ℂ_[p]) :
    cyclotomicTwistAction i σ (y * x) = cyclotomicTwistAction i σ y * σ • x := by
  unfold cyclotomicTwistAction
  rw [inertia_smul_mul₂, mul_assoc]

def tateBoundTrivialRepCyclotomicPow (i : ℕ) : Prop :=
  ∀ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) → ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p])
    (ε : ℝ), (∀ σ ∈ H', cyclotomicCongrOne p ν σ → ‖cyclotomicTwistAction i σ o - o‖ ≤ ε) →
    ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

theorem tateBoundTrivialRepCyclotomicPow_thm (hp3 : 3 ≤ p) {i : ℕ} (hi : 1 ≤ i) : tateBoundTrivialRepCyclotomicPow (p := p) i := by
  intro H' hH'
  obtain ⟨cT, hcT⟩ := tate_bound_cyclotomic_pow_openSubgroup hp3 hi H' hH'
  refine ⟨cT, fun ν o ε hε => hcT ν o ε fun σ hσ hχ => ?_⟩
  have h := hε σ hσ hχ
  unfold cyclotomicTwistAction at h
  rwa [rankOneBaseCp_iota_eq_padicIntToCp, padicIntToCp_pow] at h

def tateBoundTwisted (i : ℕ) : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))),
    (∀ v, Continuous fun σ : H => ρ σ v) →
    ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
      (∀ σ : H, (∀ v i, ‖(ρ σ v - v) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
        ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖cyclotomicTwistAction i (σ : padicInertiaSubgroup p) o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tateBoundTwisted_of_tateBoundTrivialRep {i : ℕ} (hTB : tateBoundTrivialRepCyclotomicPow (p := p) i) (hI : indicatorSumIdentity p) :
    tateBoundTwisted (p := p) i := by
  classical
  intro H hH r ρ hρ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨H', c, C, hH'o, hH'H, hF⟩ := hI H hH r ρ hρ
  obtain ⟨cT, hcT⟩ := hTB H' hH'o
  have hC : 0 ≤ C := by
    obtain ⟨lam0, -, -, hl0, -⟩ := hF 0
    exact (norm_nonneg _).trans (hl0 0)
  refine ⟨|cT| + c + 2 * Real.logb p (C + 1), fun ν o ε hε => ?_⟩
  obtain ⟨lam, x, hlt, hlC, hxC, hxfix, hid⟩ := hF ν
  set Gs : Subgroup (padicInertiaSubgroup p) := H' ⊓ cyclotomicCongrSubgroup (ν + c) with hGsdef
  set Gl : Subgroup (padicInertiaSubgroup p) := Gs ⊓ repCongrSubgroup ρ ν with hGldef
  have hGs : IsOpen (Gs : Set (padicInertiaSubgroup p)) := hH'o.inter (cyclotomicCongrSubgroup_open _)
  have hGl : IsOpen (Gl : Set (padicInertiaSubgroup p)) := hGs.inter (repCongrSubgroup_open ρ hH hρ ν)
  set K : Subgroup Gs := Gl.subgroupOf Gs with hKdef
  have hK : IsOpen (K : Set Gs) := by
    rw [hKdef, Subgroup.coe_subgroupOf]
    exact hGl.preimage continuous_subtype_val
  have : Finite (Gs ⧸ K) := Subgroup.quotient_finite_of_isOpen' Gs K hGs hK
  let _ : Fintype (Gs ⧸ K) := Fintype.ofFinite _
  have hGlε : ∀ u ∈ Gl, ‖cyclotomicTwistAction i u o - o‖ ≤ ε := by
    intro u hu
    obtain ⟨⟨-, hcl⟩, ⟨huH, hv⟩⟩ := hu
    exact hε ⟨u, huH⟩ hv (cyclotomicCongrOne_mono (Nat.le_add_right ν c) hcl)
  have hGlx : ∀ u ∈ Gl, ∀ k, u • x k = x k := by
    intro u hu k
    obtain ⟨⟨huH', hcl⟩, hrl⟩ := hu
    exact hxfix k u huH' hcl hrl
  have hε0 : 0 ≤ ε := by
    have h := hGlε 1 Gl.one_mem
    rw [cyclotomicTwistAction_one, sub_self, norm_zero] at h
    exact h
  set t : ℕ → ℂ_[p] := fun k => ∑ q : Gs ⧸ K, cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) (o * x k)
    with htdef
  have hGsmem : ∀ g : Gs, (g : padicInertiaSubgroup p) ∈ H' ∧ cyclotomicCongrOne p (ν + c) (g : padicInertiaSubgroup p) :=
    fun g => g.2
  have hKiff : ∀ g : Gs, g ∈ K ↔ repCongrOne p ρ ν (g : padicInertiaSubgroup p) := by
    intro g
    rw [hKdef, Subgroup.mem_subgroupOf]
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  have hout : ∀ q : Gs ⧸ K, ((q.out : Gs) : Gs ⧸ K) = q := fun q => QuotientGroup.out_eq' q
  have hmem1 : ∀ q : Gs ⧸ K, q.out ∈ K ↔ q = ((1 : Gs) : Gs ⧸ K) := by
    intro q
    constructor
    · intro h
      rw [← hout q]
      exact QuotientGroup.eq.2 (by simpa using h)
    · intro h
      have h2 := QuotientGroup.eq.1 (show ((q.out : Gs) : Gs ⧸ K) = ((1 : Gs) : Gs ⧸ K) by
        rw [hout, h])
      simpa using h2
  have hsum : ∑' k, lam k * t k =
      cyclotomicTwistAction i ((((1 : Gs) : Gs ⧸ K).out : Gs) : padicInertiaSubgroup p) o := by
    have hin : ∀ q : Gs ⧸ K, ∑' k, lam k * cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) =
        cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) o *
          (if repCongrOne p ρ ν ((q.out : Gs) : padicInertiaSubgroup p) then 1 else 0) := by
      intro q
      have e : ∀ k, lam k * cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) =
          cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) o * (lam k * ((q.out : Gs) : padicInertiaSubgroup p) • x k) := by
        intro k; rw [cyclotomicTwistAction_mul_smul]; ring
      simp_rw [e]
      rw [tsum_mul_left, hid _ (hGsmem _).1 (hGsmem _).2]
    have hsm : ∀ q ∈ (Finset.univ : Finset (Gs ⧸ K)),
        Summable fun k => lam k * cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) := by
      intro q _
      refine summable_mul_of_tendsto_zero_of_norm_le (M := ‖o‖ * C) hlt fun k => ?_
      rw [norm_cyclotomicTwistAction, norm_mul]
      exact mul_le_mul_of_nonneg_left (hxC k) (norm_nonneg _)
    simp_rw [htdef, Finset.mul_sum]
    rw [Summable.tsum_finsetSum hsm]
    simp_rw [hin]
    rw [Finset.sum_eq_single ((1 : Gs) : Gs ⧸ K)]
    · rw [if_pos]
      · rw [mul_one]
      · rw [← hKiff, hmem1]
    · intro q _ hne
      rw [if_neg, mul_zero]
      intro h
      exact hne ((hmem1 q).1 ((hKiff _).2 h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnear : ∀ k, ∀ σ ∈ H', cyclotomicCongrOne p (ν + c) σ → ‖cyclotomicTwistAction i σ (t k) - t k‖ ≤ C * ε := by
    intro k σ hσ hcl
    set g : Gs := ⟨σ, hσ, hcl⟩ with hgdef
    set F : Gs ⧸ K → ℂ_[p] := fun q => cyclotomicTwistAction i ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) with hFdef
    have ht' : t k = ∑ q, F (g • q) :=
      (Fintype.sum_equiv (MulAction.toPerm g) (fun q => F (g • q)) F (fun q => rfl)).symm
    have hstep : ∀ q, ‖cyclotomicTwistAction i σ (F q) - F (g • q)‖ ≤ C * ε := by
      intro q
      set u : Gs := ((g • q).out)⁻¹ * (g * q.out) with hudef
      have hu : u ∈ K := by
        apply QuotientGroup.eq.1
        rw [hout (g • q)]
        conv_lhs => rw [← hout q]
        exact MulAction.Quotient.smul_mk _ _ _
      have hgq : σ * ((q.out : Gs) : padicInertiaSubgroup p) =
          (((g • q).out : Gs) : padicInertiaSubgroup p) * (u : padicInertiaSubgroup p) := by
        rw [hudef, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, mul_inv_cancel_left]
      have huGl : (u : padicInertiaSubgroup p) ∈ Gl := (Subgroup.mem_subgroupOf).1 hu
      simp only [hFdef]
      rw [← cyclotomicTwistAction_mul, hgq, cyclotomicTwistAction_mul, cyclotomicTwistAction_mul_of_fixed _ _ _ (hGlx _ huGl k), ← cyclotomicTwistAction_sub,
        norm_cyclotomicTwistAction, ← sub_mul, norm_mul, mul_comm C]
      exact mul_le_mul (hGlε _ huGl) (hxC k) (norm_nonneg _) hε0
    have e : cyclotomicTwistAction i σ (t k) - t k = ∑ q, (cyclotomicTwistAction i σ (F q) - F (g • q)) := by
      rw [Finset.sum_sub_distrib, ← cyclotomicTwistAction_sum, ← ht']
    rw [e]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hε0)
      fun q _ => hstep q
  set M : ℝ := (p : ℝ) ^ (((ν + c : ℕ) : ℝ) + cT) * (C * ε) with hMdef
  have ht : ∀ k, ‖t k‖ ≤ M := fun k => hcT (ν + c) (t k) (C * ε) fun σ hσ hcl => hnear k σ hσ hcl
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (mul_nonneg hC hε0)
  have hS : ‖∑' k, lam k * t k‖ ≤ C * M := padicComplex_norm_tsum_le_of_forall_le (mul_nonneg hC hM0) fun k => by
    rw [norm_mul]; exact mul_le_mul (hlC k) (ht k) (norm_nonneg _) hC
  have ho1 : ‖o - ∑' k, lam k * t k‖ ≤ ε := by
    rw [hsum, norm_sub_rev]
    exact hGlε _ ((Subgroup.mem_subgroupOf).1 ((hmem1 _).2 rfl))
  have ho : ‖o‖ ≤ max ε (C * M) := by
    calc ‖o‖ = ‖(o - ∑' k, lam k * t k) + ∑' k, lam k * t k‖ := by rw [sub_add_cancel]
      _ ≤ max ‖o - ∑' k, lam k * t k‖ ‖∑' k, lam k * t k‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max ε (C * M) := max_le_max ho1 hS
  set L := Real.logb p (C + 1) with hLdef
  have hL0 : 0 ≤ L := Real.logb_nonneg hp1 (by linarith)
  have hexp0 : 0 ≤ (ν : ℝ) + (|cT| + c + 2 * L) := by positivity
  have h1 : ε ≤ (p : ℝ) ^ ((ν : ℝ) + (|cT| + c + 2 * L)) * ε :=
    le_mul_of_one_le_left hε0 (Real.one_le_rpow hp1.le hexp0)
  have e2 : (p : ℝ) ^ (2 * L) = (C + 1) ^ 2 := by
    rw [show 2 * L = L * 2 by ring, Real.rpow_mul hp0.le, hLdef,
      Real.rpow_logb hp0 hp1.ne' (by linarith), Real.rpow_two]
  have e3 : (p : ℝ) ^ ((ν : ℝ) + (|cT| + c + 2 * L)) =
      (p : ℝ) ^ ((ν : ℝ) + c + |cT|) * (p : ℝ) ^ (2 * L) := by
    rw [← Real.rpow_add hp0]; ring_nf
  have h4 : (p : ℝ) ^ (((ν + c : ℕ) : ℝ) + cT) ≤ (p : ℝ) ^ ((ν : ℝ) + c + |cT|) :=
    Real.rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith [le_abs_self cT])
  have h5 : C * C ≤ (C + 1) ^ 2 := by nlinarith
  have h2 : C * M ≤ (p : ℝ) ^ ((ν : ℝ) + (|cT| + c + 2 * L)) * ε := by
    calc C * M = (C * C) * (p : ℝ) ^ (((ν + c : ℕ) : ℝ) + cT) * ε := by rw [hMdef]; ring
      _ ≤ (C + 1) ^ 2 * (p : ℝ) ^ ((ν : ℝ) + c + |cT|) * ε := by gcongr
      _ = (p : ℝ) ^ ((ν : ℝ) + (|cT| + c + 2 * L)) * ε := by rw [e3, e2]; ring
  exact ho.trans (max_le h1 h2)


theorem tateBoundTwisted_holds (hp3 : 3 ≤ p) {i : ℕ} (hi : 1 ≤ i) : tateBoundTwisted (p := p) i :=
  tateBoundTwisted_of_tateBoundTrivialRep (tateBoundTrivialRepCyclotomicPow_thm hp3 hi) (indicatorSumIdentity_of_integralMatrix (integralMatrixIndicatorIdentity_of_three_le hp3))

end

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
