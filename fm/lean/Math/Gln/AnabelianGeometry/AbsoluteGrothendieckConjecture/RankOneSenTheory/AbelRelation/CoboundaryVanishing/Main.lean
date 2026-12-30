import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.NormalizedHomomorphism

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_setOf_pow_dvd_padicInt (n : ℕ) : IsOpen {z : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ z} := by
  have e : {z : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ z} =
      {z : ℤ_[p] | ‖z‖ < (p : ℝ) ^ (-(n : ℤ) + 1)} := by
    ext z
    simp only [Set.mem_setOf_eq]
    rw [← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
  rw [e]
  exact isOpen_lt continuous_norm continuous_const

theorem exists_not_pow_succ_dvd_of_ne_zero {x : ℤ_[p]} (hx : x ≠ 0) : ∃ n : ℕ, ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x := by
  refine ⟨x.valuation, fun h => ?_⟩
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow x (x.valuation + 1)).2
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.norm_le_pow_iff_le_valuation x hx] at h1
  omega

theorem padicInt_hom_eq_zero_of_coboundary (H : Subgroup (padicInertiaSubgroup p)) (g : padicInertiaSubgroup p → ℤ_[p]) (v : ℂ_[p])
    (hopen : IsOpen (H : Set (padicInertiaSubgroup p))) (hcont : ContinuousOn g H)
    (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ)
    (hv : ∀ τ ∈ H, τ • v - v = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (g τ)) : ∀ τ ∈ H, g τ = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨τ0, hτ0, hg0⟩ := hne
  have hex : ∃ n : ℕ, ∃ τ ∈ H, ¬ (p : ℤ_[p]) ^ (n + 1) ∣ g τ := by
    obtain ⟨n, hn⟩ := exists_not_pow_succ_dvd_of_ne_zero hg0
    exact ⟨n, τ0, hτ0, hn⟩
  set a := Nat.find hex with ha
  obtain ⟨γ, hγH, hγ⟩ := Nat.find_spec hex
  have hall : ∀ τ ∈ H, (p : ℤ_[p]) ^ a ∣ g τ := by
    intro τ hτ
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · by_contra hnd
      have hmin := Nat.find_min hex (m := a - 1) (by omega)
      apply hmin
      refine ⟨τ, hτ, ?_⟩
      rwa [Nat.sub_add_cancel hpos]
  let cf : padicInertiaSubgroup p → ℤ_[p] := fun τ => if h : τ ∈ H then Classical.choose (hall τ h) else 0
  have hcf : ∀ τ ∈ H, g τ = (p : ℤ_[p]) ^ a * cf τ := by
    intro τ hτ
    simp only [cf, dif_pos hτ]
    exact Classical.choose_spec (hall τ hτ)
  have hpa : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hw : ¬ (p : ℤ_[p]) ∣ cf γ := by
    rintro ⟨e, he⟩
    apply hγ
    exact ⟨e, by rw [hcf γ hγH, he]; ring⟩
  have hwu : IsUnit (cf γ) := by
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 fun h => hw ((PadicInt.norm_lt_one_iff_dvd _).1 h))
  obtain ⟨wu, hwu⟩ := hwu
  let g' : padicInertiaSubgroup p → ℤ_[p] := fun τ => (↑wu⁻¹ : ℤ_[p]) * cf τ
  have hcf' : ∀ τ, cf τ = (wu : ℤ_[p]) * g' τ := fun τ => by
    simp only [g', ← mul_assoc, Units.mul_inv, one_mul]
  have hadd' : ∀ σ ∈ H, ∀ τ ∈ H, g' (σ * τ) = g' σ + g' τ := by
    intro σ hσ τ hτ
    have h := hadd σ hσ τ hτ
    rw [hcf _ (H.mul_mem hσ hτ), hcf σ hσ, hcf τ hτ, ← mul_add] at h
    have h2 := mul_left_cancel₀ hpa h
    simp only [g', h2, mul_add]
  have hg' : g' γ = 1 := by simp only [g', ← hwu, Units.inv_mul]
  have hopen' : IsOpen ((homLevelSubgroup hadd' 1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    have e : ((homLevelSubgroup hadd' 1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) =
        (H : Set (padicInertiaSubgroup p)) ∩ g ⁻¹' {z : ℤ_[p] | (p : ℤ_[p]) ^ (a + 1) ∣ z} := by
      ext τ
      simp only [SetLike.mem_coe, mem_homLevelSubgroup_iff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_setOf_eq, pow_one]
      constructor
      · rintro ⟨hτ, e, he⟩
        refine ⟨hτ, (wu : ℤ_[p]) * e, ?_⟩
        rw [hcf τ hτ, hcf' τ, he]; ring
      · rintro ⟨hτ, e, he⟩
        refine ⟨hτ, (↑wu⁻¹ : ℤ_[p]) * e, ?_⟩
        rw [hcf τ hτ, pow_succ, mul_assoc] at he
        have h2 := mul_left_cancel₀ hpa he
        simp only [g', h2]; ring
    rw [e]
    exact hcont.isOpen_inter_preimage hopen (isOpen_setOf_pow_dvd_padicInt (a + 1))
  set c : ℂ_[p] := ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((p : ℤ_[p]) ^ a * wu))⁻¹ with hc
  have hι0 : (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((p : ℤ_[p]) ^ a * wu) ≠ 0 := by
    rw [← norm_ne_zero_iff, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_ne_zero_iff]
    exact mul_ne_zero hpa wu.ne_zero
  have hcfix : ∀ τ : padicInertiaSubgroup p, τ • c = c := fun τ => by
    rw [hc, inertia_smul_eq_inertiaAlgHom, map_inv₀, ← inertia_smul_eq_inertiaAlgHom, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_ι]
  have hv' : ∀ τ ∈ H, τ • (c * v) - c * v = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (g' τ) := by
    intro τ hτ
    rw [inertia_smul_mul_padicComplex, hcfix, ← mul_sub, hv τ hτ, hcf τ hτ, hcf' τ, ← mul_assoc, map_mul, hc,
      ← mul_assoc, inv_mul_cancel₀ hι0, one_mul]
  exact not_coboundary_of_normalized_hom hadd' hγH hg' hopen' hv'

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
