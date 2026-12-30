import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.NormBounds
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section GM
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem bijective_linearEquiv_pow (π : M ≃ₗ[K] M) (j : ℕ) : Function.Bijective (π.toLinearMap ^ j).toAddMonoidHom := by
  have hu : IsUnit π.toLinearMap := (Module.End.isUnit_iff _).2 π.bijective
  exact (Module.End.isUnit_iff _).1 (hu.pow _)

theorem exists_unit_eq_of_bijective (ψ : Module.End K M) (h : Function.Bijective ψ) :
    ∃ g : (Module.End K M)ˣ, (g : Module.End K M) = ψ :=
  ⟨((Module.End.isUnit_iff ψ).2 h).unit, rfl⟩

end GM

section C5
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R]
    [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem Nh_pow_prime_pow {ρ : ℝ} (hρl : (l : ℝ)⁻¹ ≤ ρ) (hρ0 : 0 ≤ ρ) (m : ℕ) : IsApproximateHom (fun c : ℂ_[l] => c ^ l ^ m) ρ :=
  isApproximateHom_pow_prime_pow₂ (Fact.out : l.Prime) hρ0 (by rw [norm_prime_padicComplex₁₄]; exact hρl)

theorem exists_lift_twisted_power (hW2 : W2) (E : El P b a ε) (σ : Au l) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (m : ℕ)
    (hk : ∀ c : IntegerSubring₃ k, ‖σ c.1 ^ l ^ m - c.1‖ < 1 → ‖σ c.1 ^ l ^ m - c.1‖ ≤ ρ)
    (hlt : ∀ c : IntegerSubring₃ k, ‖σ c.1 ^ l ^ m - c.1‖ < 1) :
    ∃ ψ : E.toSv.Z →+ E.toSv.Z, E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ ψ := by
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hlC : ‖(l : ℂ_[l])‖ < 1 := by rw [norm_prime_padicComplex₁₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  obtain ⟨ψ, hψ, -⟩ := hW2 l 0 (IntegerSubring₃ k) ℂ_[l] E.K ℂ_[l] E.K E.D E.C E.C (fun c => σ c ^ l ^ m) ρ hl hlC hlC hρ0 hρ1
    (isApproximateHom_comp_isometry (Nh_pow_prime_pow hρl hρ0.le m) σ hσ) (fun c _ => by
      rw [E.V.md.1]; exact hk c (hlt c))
  exact ⟨ψ, hψ⟩

theorem pi_pow_lifts_frobenius_pow (hN1 : N1) (E : El P b a ε) (j : ℕ) :
    E.C.LiftsCoefficientMap E.C (fun c => c ^ l ^ (2 * f * j)) ρ ((E.V.π.toLinearMap ^ j).toAddMonoidHom) := by
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hπ : E.C.LiftsCoefficientMap E.C (· ^ l ^ (2 * f)) ρ E.V.π.toLinearMap.toAddMonoidHom := E.V.md.2.2.2.1
  induction j with
  | zero =>
    refine lifts_congr_of_close E.C E.C id _ (fun c _ => by simp [hρ0.le]) _ ?_
    exact lifts_id_id hN1 E.C hρ0.le hρ1
  | succ j ih =>
    have h := lifts_comp₂ hN1 E.C E.C E.C _ _ hρ0 hρ1 (Nh_pow_prime_pow hρl hρ0.le _) (Nh_pow_prime_pow hρl hρ0.le _)
      _ _ ih hπ
    have e : (E.V.π.toLinearMap ^ (j + 1)).toAddMonoidHom =
        E.V.π.toLinearMap.toAddMonoidHom.comp (E.V.π.toLinearMap ^ j).toAddMonoidHom := by rw [pow_succ']; rfl
    rw [e]
    refine lifts_congr_of_close E.C E.C _ _ (fun c _ => ?_) _ h
    · show ‖(c ^ l ^ (2 * f * j)) ^ l ^ (2 * f) - c ^ l ^ (2 * f * (j + 1))‖ ≤ ρ
      rw [← pow_mul, ← pow_add, show 2 * f * j + 2 * f = 2 * f * (j + 1) by ring, sub_self, norm_zero]
      exact hρ0.le

theorem exists_linear_of_preserves_filtration (hN4 : N4) (E : El P b a ε) (ψ : E.toSv.Z →+ E.toSv.Z) (hct : E.C.toCe.IsRadiusContinuous E.C.toCe ψ) :
    ∃ ψL : Module.End ℚ_[l] E.toSv.Z, ∀ x, ψL x = ψ x := by
  have hl : l.Prime := Fact.out
  have hlC : ‖(l : ℂ_[l])‖ < 1 := by rw [norm_prime_padicComplex₁₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  have hMd : E.C.toCe.IsFilteredModule l := E.V.md.2.1
  have hlK : ‖(l : E.K)‖ < 1 := by rw [← map_natCast E.C.c, singleDisc_norm_const E.C.toLr]; exact hlC
  have hlin := ((hN4 l E.K E.C.toCe hlK).2 E.K E.C.toCe hlK).2
  refine ⟨⟨⟨ψ, ψ.map_add⟩, fun c x => ?_⟩, fun x => rfl⟩
  rw [RingHom.id_apply]; exact hlin ψ hMd hMd hct c x

theorem exists_unit_lift_twisted_power (hN1 : N1) (hW2 : W2) (hN4 : N4) (E : El P b a ε) (σ : Au l) (m : ℕ) (hWm : IsInverseFrobeniusPowerLift k σ m) :
    ∃ g : (Module.End ℚ_[l] E.toSv.Z)ˣ, E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ g.1.toAddMonoidHom := by
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hf0 : 0 < f := P.ul.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hlC : ‖(l : ℂ_[l])‖ < 1 := by rw [norm_prime_padicComplex₁₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  obtain ⟨hσ, hkσ, hres⟩ := hWm
  have hσ' : ∀ z, ‖σ.symm z‖ = ‖z‖ := fun z => by rw [← hσ (σ.symm z), RingEquiv.apply_symm_apply]
  obtain ⟨hΓ, -, -⟩ := E.ok.2.2.2.2.2.1
  have hmem1 : ∀ c : IntegerSubring₃ k, σ c.1 ^ l ^ m - c.1 ∈ k.1 := fun c =>
    sub_mem (pow_mem ((hkσ _).2 (coe_Ob_mem_field c)) _) (coe_Ob_mem_field c)
  obtain ⟨ψ, hψ⟩ := exists_lift_twisted_power hW2 E σ hσ m (fun c h => norm_le_radius_of_norm_lt_one P _ (hmem1 c) h)
    (fun c => hres c.1 (norm_integerSubring_le_one c))
  set m' := 2 * f * (m + 1) - m with hm'
  have hmm : m + m' = 2 * f * (m + 1) := by
    have : m ≤ 2 * f * (m + 1) := by nlinarith
    omega
  have hinvk : ∀ c : IntegerSubring₃ k, ‖σ.symm c.1 ^ l ^ m' - c.1‖ < 1 ∧ σ.symm c.1 ^ l ^ m' - c.1 ∈ k.1 := by
    intro c
    have hc1 := norm_integerSubring_le_one c
    have hdk : σ.symm c.1 ∈ k.1 := (hkσ _).1 (by rw [RingEquiv.apply_symm_apply]; exact coe_Ob_mem_field c)
    have hd1 : ‖σ.symm c.1‖ ≤ 1 := by rw [hσ']; exact hc1
    have h1 := hres (σ.symm c.1) hd1
    rw [RingEquiv.apply_symm_apply] at h1
    have h2 := norm_pow_sub_pow_le_norm_sub₅ (b := (c.1 : ℂ_[l]) ^ l ^ m) hd1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc1)
      (norm_pow_le_one_padicComplex _ hd1) (norm_pow_le_one_padicComplex _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc1)) (l ^ m')
    have h3 : ((c.1 : ℂ_[l]) ^ l ^ m) ^ l ^ m' = c.1 ^ (l ^ (2 * f)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_add, hmm, ← pow_mul]
    have h4 := norm_pow_pow_sub_self_le_max hc1 (norm_pow_le_one_padicComplex _ hc1) (norm_frobenius_sub_self_le P _ (coe_Ob_mem_field c) hc1) (m + 1)
    rw [max_eq_left hρ0.le] at h4
    rw [h3] at h2
    refine ⟨?_, sub_mem (pow_mem hdk _) (coe_Ob_mem_field c)⟩
    have e : σ.symm c.1 ^ l ^ m' - c.1 = (σ.symm c.1 ^ l ^ m' - c.1 ^ (l ^ (2 * f)) ^ (m + 1)) +
        (c.1 ^ (l ^ (2 * f)) ^ (m + 1) - c.1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (lt_of_le_of_lt h4 hρ1))
    refine lt_of_le_of_lt h2 ?_
    rw [← norm_neg, neg_sub]; exact h1
  obtain ⟨ψ', hψ'⟩ := exists_lift_twisted_power hW2 E σ.symm hσ' m' (fun c h => norm_le_radius_of_norm_lt_one P _ (hinvk c).2 h)
    (fun c => (hinvk c).1)
  have hNθ := isApproximateHom_comp_isometry (Nh_pow_prime_pow hρl hρ0.le m) σ hσ
  have hNθ' := isApproximateHom_comp_isometry (Nh_pow_prime_pow hρl hρ0.le m') σ.symm hσ'
  set Q : ℂ_[l] → ℂ_[l] := fun c => c ^ l ^ (2 * f * (m + 1)) with hQ
  have h12 : E.C.LiftsCoefficientMap E.C Q ρ (ψ'.comp ψ) := by
    refine lifts_congr_of_close E.C E.C _ _ (fun c _ => ?_) _
      (lifts_comp₂ hN1 E.C E.C E.C _ _ hρ0 hρ1 hNθ hNθ' ψ ψ' hψ hψ')
    show ‖(σ.symm (σ c ^ l ^ m)) ^ l ^ m' - c ^ l ^ (2 * f * (m + 1))‖ ≤ ρ
    rw [map_pow, RingEquiv.symm_apply_apply, ← pow_mul, ← pow_add, hmm, sub_self, norm_zero]; exact hρ0.le
  have h21 : E.C.LiftsCoefficientMap E.C Q ρ (ψ.comp ψ') := by
    refine lifts_congr_of_close E.C E.C _ _ (fun c _ => ?_) _
      (lifts_comp₂ hN1 E.C E.C E.C _ _ hρ0 hρ1 hNθ' hNθ ψ' ψ hψ' hψ)
    show ‖(σ (σ.symm c ^ l ^ m')) ^ l ^ m - c ^ l ^ (2 * f * (m + 1))‖ ≤ ρ
    rw [map_pow, RingEquiv.apply_symm_apply, ← pow_mul, ← pow_add, add_comm, hmm, sub_self, norm_zero]
    exact hρ0.le
  obtain ⟨ψ₀, -, huniq⟩ := hW2 l 0 (IntegerSubring₃ k) ℂ_[l] E.K ℂ_[l] E.K E.D E.C E.C Q ρ hl hlC hlC hρ0 hρ1
    (Nh_pow_prime_pow hρl hρ0.le _) (fun c _ => by
      rw [E.V.md.1]
      have h4 := norm_pow_pow_sub_self_le_max (norm_integerSubring_le_one c) (norm_pow_le_one_padicComplex _ (norm_integerSubring_le_one c))
        (norm_frobenius_sub_self_le P _ (coe_Ob_mem_field c) (norm_integerSubring_le_one c)) (m + 1)
      rw [max_eq_left hρ0.le, ← pow_mul] at h4
      exact h4)
  have hπ := pi_pow_lifts_frobenius_pow hN1 E (m + 1)
  have e12 : ψ'.comp ψ = (E.V.π.toLinearMap ^ (m + 1)).toAddMonoidHom :=
    (huniq _ h12).trans (huniq _ hπ).symm
  have e21 : ψ.comp ψ' = (E.V.π.toLinearMap ^ (m + 1)).toAddMonoidHom :=
    (huniq _ h21).trans (huniq _ hπ).symm
  have hbπ := bijective_linearEquiv_pow E.V.π (m + 1)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun x y h => hbπ.1 ?_, fun y => ?_⟩
    · have := congrArg ψ' h
      have e := congrFun (congrArg DFunLike.coe e12)
      rw [← e x, ← e y]; exact this
    · obtain ⟨z, hz⟩ := hbπ.2 y
      refine ⟨ψ' z, ?_⟩
      have e := congrFun (congrArg DFunLike.coe e21) z
      exact e.trans hz
  obtain ⟨ψL, hψL⟩ := exists_linear_of_preserves_filtration hN4 E ψ (preserves_filtration_of_coefficient_lift hN1 E.C hΓ hρ0 hρ1 hNθ ψ hψ)
  have hbL : Function.Bijective ψL := by
    have : (ψL : E.toSv.Z → E.toSv.Z) = ψ := funext hψL
    rw [this]; exact hbij
  obtain ⟨g, hg⟩ := exists_unit_eq_of_bijective ψL hbL
  refine ⟨g, ?_⟩
  have : (g : Module.End ℚ_[l] E.toSv.Z).toAddMonoidHom = ψ := AddMonoidHom.ext fun x => by rw [← hψL x, ← hg]; rfl
  rw [this]; exact hψ

end C5
end PadicSections.G.LocalCurveModels
