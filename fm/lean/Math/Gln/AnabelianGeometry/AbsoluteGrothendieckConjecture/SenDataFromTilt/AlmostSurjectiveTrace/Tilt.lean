import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.CosetTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂

open AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_representatives_inf_cyclotomicCharKer (H1 H2 : Subgroup (baseGaloisGroup p)) (hH1 : IsOpen (H1 : Set (baseGaloisGroup p))) :
    ∃ Q : Finset (baseGaloisGroup p), (∀ q ∈ Q, q ∈ H2 ⊓ cyclotomicCharKer p) ∧
      (∀ g ∈ H2 ⊓ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1) := by
  have : Finite (baseGaloisGroup p ⧸ H1) := Subgroup.quotient_finite_of_isOpen H1 hH1
  have : H1.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact exists_finset_leftCoset_representatives (H2 ⊓ cyclotomicCharKer p) H1

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem smul_iterateFrobeniusEquiv_symm₂ (n : ℕ) (σ : baseGaloisGroup p) (x : Cb) :
    σ • (iterateFrobeniusEquiv Cb p n).symm x = (iterateFrobeniusEquiv Cb p n).symm (σ • x) := by
  have hφ : ∀ y : Cb, iterateFrobeniusEquiv Cb p n y = y ^ (p ^ n) := fun y => by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  apply (iterateFrobeniusEquiv Cb p n).injective
  rw [RingEquiv.apply_symm_apply, hφ, ← smul_pow', ← hφ, RingEquiv.apply_symm_apply]

theorem norm_iterateFrobeniusEquiv_symm_pow (n : ℕ) (x : Cb) :
    ‖(iterateFrobeniusEquiv Cb p n).symm x‖ ^ (p ^ n) = ‖x‖ := by
  have hφ : ∀ y : Cb, iterateFrobeniusEquiv Cb p n y = y ^ (p ^ n) := fun y => by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [← norm_pow, ← hφ, RingEquiv.apply_symm_apply]

theorem T1b_B (TD : CyclotomicTiltData p Cb) (B : ℝ) (hB : 1 < B)
    (H1 H2 : Subgroup (baseGaloisGroup p)) (hH1 : IsOpen (H1 : Set (baseGaloisGroup p))) (h12 : H1 ≤ H2) :
    ∃ α : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) α ∧ ‖α‖ ≤ B ∧
      ∃ Q : Finset (baseGaloisGroup p), (∀ q ∈ Q, q ∈ H2 ⊓ cyclotomicCharKer p) ∧
        (∀ g ∈ H2 ⊓ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1) ∧ ∑ q ∈ Q, q • α = 1 := by
  classical
  obtain ⟨Q, hQ, hu⟩ := exists_representatives_inf_cyclotomicCharKer p H1 H2 hH1
  set M := H2 ⊓ cyclotomicCharKer p
  let S : Submonoid Cb :=
    { carrier := {x | isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x}
      mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
      one_mem' := fun σ _ => smul_one σ }
  have hne : Q.Nonempty := by
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hu 1 M.one_mem
    exact ⟨q, hq⟩
  have hd : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ x ∈ S, q • x ≠ q' • x := by
    intro q hq q' hq' hqq
    have hqM := hQ q hq
    have hq'M := hQ q' hq'
    have hnot : q⁻¹ * q' ∉ H1 := by
      intro h
      have e1 := (hu q' hq'M).unique ⟨hq, h⟩ ⟨hq', by simp [H1.one_mem]⟩
      exact hqq e1
    have hK : q⁻¹ * q' ∈ cyclotomicCharKer p :=
      (cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem (Subgroup.mem_inf.1 hqM).2)
        (Subgroup.mem_inf.1 hq'M).2
    obtain ⟨x, hx, hxm⟩ := TD.faithful H1 hH1 _ hK hnot
    refine ⟨x, hx, fun h => hxm ?_⟩
    rw [mul_smul, ← h, ← mul_smul, inv_mul_cancel, one_smul]
  obtain ⟨x, hx, hy⟩ := dedekind_exists_sum_smul_ne_zero S Q hne hd
  have hxz : ∀ σ ∈ H1, σ ∈ M → σ • x = x := fun σ h1 hm =>
    hx σ (Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 hm).2⟩)
  obtain ⟨hfix, hsum⟩ := sum_translates_normalized_eq_one M H1 Q hQ hu x hxz hy
  set α0 := x * (∑ q ∈ Q, q • x)⁻¹
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖α0‖ hB
  refine ⟨(iterateFrobeniusEquiv Cb p N).symm α0, ?_, ?_, Q, hQ, hu, ?_⟩
  · intro σ hσ
    rw [smul_iterateFrobeniusEquiv_symm₂]
    obtain ⟨h1, h0⟩ := Subgroup.mem_inf.1 hσ
    rw [hfix σ h1 (Subgroup.mem_inf.2 ⟨h12 h1, h0⟩)]
  · by_contra! h
    have hpN : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h1 : B ^ N ≤ B ^ (p ^ N) := pow_le_pow_right₀ hB.le hpN
    have h2 : B ^ (p ^ N) ≤ ‖(iterateFrobeniusEquiv Cb p N).symm α0‖ ^ (p ^ N) :=
      pow_le_pow_left₀ (by linarith) h.le _
    rw [norm_iterateFrobeniusEquiv_symm_pow] at h2
    linarith
  · simp_rw [smul_iterateFrobeniusEquiv_symm₂]
    rw [← map_sum, hsum, map_one]

theorem tateSenTraceTilt_of_three_le (_hp : 3 ≤ p) (TD : CyclotomicTiltData p Cb) : tateSenTraceTilt p TD := by
  intro c1 hc1 H1 H2 hH1 h12 _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact T1b_B p TD _ (Real.one_lt_rpow hp1 hc1) H1 H2 hH1 h12

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂
