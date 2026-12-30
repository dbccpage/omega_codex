import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TwistedAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.CongruenceSubgroups

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicTwistedAction_one₂ (y : ℂ_[p]) : cyclotomicTwistedAction (1 : padicInertiaSubgroup p) y = y := by
  unfold cyclotomicTwistedAction
  rw [map_one, Units.val_one, map_one, one_mul, inertia_one_smul]

theorem cyclotomicCongrOne_mono {m n : ℕ} (h : m ≤ n) {σ : padicInertiaSubgroup p} (hσ : cyclotomicCongrOne p n σ) :
    cyclotomicCongrOne p m σ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact hσ.trans (zpow_le_zpow_right₀ hp1 (by omega))

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tateBoundForRep_of_trivialRep_of_identity (hTB : tateBoundTrivialRep p) (hI : indicatorSumIdentity p) : tateBoundForRep p := by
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
  have hGlε : ∀ u ∈ Gl, ‖cyclotomicTwistedAction u o - o‖ ≤ ε := by
    intro u hu
    obtain ⟨⟨-, hcl⟩, ⟨huH, hv⟩⟩ := hu
    exact hε ⟨u, huH⟩ hv (cyclotomicCongrOne_mono (Nat.le_add_right ν c) hcl)
  have hGlx : ∀ u ∈ Gl, ∀ k, u • x k = x k := by
    intro u hu k
    obtain ⟨⟨huH', hcl⟩, hrl⟩ := hu
    exact hxfix k u huH' hcl hrl
  have hε0 : 0 ≤ ε := by
    have h := hGlε 1 Gl.one_mem
    rw [cyclotomicTwistedAction_one₂, sub_self, norm_zero] at h
    exact h
  set t : ℕ → ℂ_[p] := fun k => ∑ q : Gs ⧸ K, cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) (o * x k)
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
      cyclotomicTwistedAction ((((1 : Gs) : Gs ⧸ K).out : Gs) : padicInertiaSubgroup p) o := by
    have hin : ∀ q : Gs ⧸ K, ∑' k, lam k * cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) =
        cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) o *
          (if repCongrOne p ρ ν ((q.out : Gs) : padicInertiaSubgroup p) then 1 else 0) := by
      intro q
      have e : ∀ k, lam k * cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) =
          cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) o * (lam k * ((q.out : Gs) : padicInertiaSubgroup p) • x k) := by
        intro k; rw [cyclotomicTwistedAction_mul_smul]; ring
      simp_rw [e]
      rw [tsum_mul_left, hid _ (hGsmem _).1 (hGsmem _).2]
    have hsm : ∀ q ∈ (Finset.univ : Finset (Gs ⧸ K)),
        Summable fun k => lam k * cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) := by
      intro q _
      refine summable_mul_of_tendsto_zero_of_norm_le (M := ‖o‖ * C) hlt fun k => ?_
      rw [norm_cyclotomicTwistedAction, norm_mul]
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
  have hnear : ∀ k, ∀ σ ∈ H', cyclotomicCongrOne p (ν + c) σ → ‖cyclotomicTwistedAction σ (t k) - t k‖ ≤ C * ε := by
    intro k σ hσ hcl
    set g : Gs := ⟨σ, hσ, hcl⟩ with hgdef
    set F : Gs ⧸ K → ℂ_[p] := fun q => cyclotomicTwistedAction ((q.out : Gs) : padicInertiaSubgroup p) (o * x k) with hFdef
    have ht' : t k = ∑ q, F (g • q) :=
      (Fintype.sum_equiv (MulAction.toPerm g) (fun q => F (g • q)) F (fun q => rfl)).symm
    have hstep : ∀ q, ‖cyclotomicTwistedAction σ (F q) - F (g • q)‖ ≤ C * ε := by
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
      rw [← cyclotomicTwistedAction_mul₃, hgq, cyclotomicTwistedAction_mul₃, cyclotomicTwistedAction_mul_of_smul_eq _ _ _ (hGlx _ huGl k), ← cyclotomicTwistedAction_sub,
        norm_cyclotomicTwistedAction, ← sub_mul, norm_mul, mul_comm C]
      exact mul_le_mul (hGlε _ huGl) (hxC k) (norm_nonneg _) hε0
    have e : cyclotomicTwistedAction σ (t k) - t k = ∑ q, (cyclotomicTwistedAction σ (F q) - F (g • q)) := by
      rw [Finset.sum_sub_distrib, ← cyclotomicTwistedAction_sum₂, ← ht']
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

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
