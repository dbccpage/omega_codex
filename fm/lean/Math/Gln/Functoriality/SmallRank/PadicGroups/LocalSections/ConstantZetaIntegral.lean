import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
theorem siegelLevi_mem_congruenceSubgroup {m : ℕ} {a : GL (Fin n) (Fv F v)} (h : a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) : mS a ∈ Kvc n v m := by
  have h0 : (0 : ℝ) ≤ (qv v)⁻¹ ^ m := (pow_pos (inv_residueCard_pos₂ v) m).le
  rintro (i | i) (j | j)
  · simpa [siegelLevi_val, Matrix.one_apply] using h.1 i j
  · simpa [siegelLevi_val] using h0
  · simpa [siegelLevi_val] using h0
  · simpa [siegelLevi_val, Matrix.one_apply, eq_comm] using h.2 j i
theorem exists_row (hn : 1 ≤ n) {l : ℕ} (hl : 0 < l) {r : Fin n → Fv F v}
    (h : ‖r - eA n _‖ ≤ (qv v)⁻¹ ^ l) : ∃ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l, eA n _ ᵥ* κ.val = r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨κ, hκ, e⟩ := Cong.exists_gl hl (g := 1 + vecMulVec (eA (m + 1) (Fv F v)) (r - eA (m + 1) _))
    (fun i j => by
      rw [add_sub_cancel_left, vecMulVec_apply, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((norm_le_pi_norm _ j).trans h)
      unfold eA; split_ifs <;> simp)
  refine ⟨κ, hκ, ?_⟩
  rw [e, vecMul_add, vecMul_one, vecMul_vecMulVec, eA_succ_eq_single_last]
  simp
theorem row_c {l : ℕ} {κ : GL (Fin n) (Fv F v)} (h : κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l) :
    ‖eA n _ ᵥ* κ.val - eA n _‖ ≤ (qv v)⁻¹ ^ l := by
  have h0 : (0 : ℝ) ≤ (qv v)⁻¹ ^ l := (pow_pos (inv_residueCard_pos₂ v) l).le
  have : eA n _ ᵥ* κ.val - eA n _ = eA n _ ᵥ* (κ.val - 1) := by rw [vecMul_sub, vecMul_one]
  rw [this]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => norm_sum_le_of_le_local _ _ h0 fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.1 i j)
  unfold eA; split_ifs <;> simp
theorem twd_mem_integralGL₂ (du : Bool) {a : GL (Fin n) (Fv F v)} (h : a ∈ IntegralGLSubgroup v (Fin n)) :
    signedDualTwist du a ∈ IntegralGLSubgroup v (Fin n) := by
  cases du
  · exact h
  · exact mul_mem dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 h)
theorem iwasawaIntegral_ind {S : Set (Sp n (Fv F v))} (ho : IsOpen S)
    (hS : ∀ μ, ∀ k ∈ Kv n v, mS (tμ n v μ) * k ∈ S → μ = 0) {c : ℂ} {I : Sp n (Fv F v) → ℂ}
    (hc : ∀ x ∈ S, I x = c) (h0 : ∀ x, I x ≠ 0 → x ∈ S) :
    iwasawaIntegral n v I = (normalizedHaar (Kv n v) Set.univ).real (Subtype.val ⁻¹' S) • c := by
  rw [iwasawaIntegral, tsum_eq_single 0]
  · rw [← integral_indicator_const _ (ho.preimage continuous_subtype_val).measurableSet]
    simp only [δinv, Pi.zero_apply, mul_zero, zpow_zero, Finset.prod_const_one, Complex.ofReal_one,
      one_mul, tμ_zero, siegelLevi_one₂]
    congr 1; ext k
    by_cases h : k.1 ∈ S
    · rw [hc _ h, Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h)]
      by_contra h'; exact h (h0 _ h')
  · intro μ hμ
    have : ∀ k : Kv n v, I (mS (tμ n v μ) * k.1) = 0 := fun k => by
      by_contra h; exact hμ (hS μ _ k.2 (h0 _ h))
    simp [this]
theorem localZetaConstantNonzero_holds (iw : SymplecticIwasawaDecomposition n v) (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1) (𝔣 : Fam n v)
    (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : LocalZetaConstantNonzero M 𝔣 𝒲 := by
  intro hW hK Λ hΛ du z₀
  obtain ⟨W', hW', hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1.2.1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  obtain ⟨W, hWm, hW1⟩ : ∃ W ∈ 𝒲, W 1 ≠ 0 := ⟨_, hW.1.1 g₀ _ hW', by simpa using hg₀⟩
  obtain ⟨m₀, hm₀⟩ := exists_Kvc (IsOpen.mem_nhds (hW.1.2.2.1 W hWm) (rightTranslate_one₃ W))
  obtain ⟨c, hcψ, -⟩ := exists_conductor ψ hc hψ
  obtain ⟨j₀, hj₀⟩ := exists_principalCongruenceSubgroupGL (ι := Fin n) (v := v)
    (U := (fun u => supA u.val) ⁻¹' {x | ‖x‖ ≤ qv v ^ c})
    (((isClopen_ball v _ (zpow_pos (residueCard_pos₃ v) c).ne').isOpen.preimage
      (continuous_superdiagonalSum.comp Units.continuous_val)).mem_nhds (by simpa using (zpow_pos (residueCard_pos₃ v) c).le))
  obtain ⟨ξ, hξ, hk⟩ := hK Λ hΛ du z₀ (PrincipalCongruenceSubgroupGL v _ (max m₀ j₀)) (principalCongruenceSubgroupGL_open _) (principalCongruenceSubgroupGL_le₄ _)
    fun u hu _ => hcψ _ (hj₀ u (principalCongruenceSubgroupGL_anti (le_max_right _ _) hu))
  obtain ⟨l, hl, hfix⟩ := exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace hξ) (max m₀ j₀ + 1)
  let Φ : SchwartzBruhatSpace n v := closedBallIndicator (eA n _) ((qv v)⁻¹ ^ l) (pow_pos (inv_residueCard_pos₂ v) l)
  obtain ⟨m₁, hm₁⟩ := exists_lev M ((M.ω_smooth Φ).inter (M.ω_smooth (oS n v))) (by simp)
  obtain ⟨f₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_section_supported_on_congruence_cell M du 0 ξ (max m₁ l)
    fun a ha => hfix a (principalCongruenceSubgroupGL_anti (le_max_right _ _) ha)
  have hv : IsInducedSection M 𝔣 du z₀ f₀ := ⟨h7 _ (𝔣.isRightInvariantSpace_inducedFamilySpace _) hξ, h1, by simpa using h2, h4⟩
  let S : Set (Sp n (Fv F v)) := {x | ∃ y ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ p ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀),
    eA n _ ᵥ* p.val = eA n _ ∧ ∃ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l, ∃ k ∈ Kvc n v (max m₁ l), x = y * (mS (p * κ) * k)}
  have So : IsOpen S := isOpen_iff_mem_nhds.2 fun x ⟨y, hy, p, hp, e, κ, hκ, k, hk, ex⟩ => by
    filter_upwards [((Kvc_open (max m₁ l)).preimage (continuous_const_mul x⁻¹)).mem_nhds
      (by simp : x ∈ _)] with x' hx'
    exact ⟨y, hy, p, hp, e, κ, hκ, k * (x⁻¹ * x'), mul_mem hk hx', by
      rw [← mul_assoc _ k, ← mul_assoc y, ← ex]; simp⟩
  have S1 : (1 : Sp n (Fv F v)) ∈ S :=
    ⟨1, one_mem _, 1, one_mem _, by simp, 1, one_mem _, 1, one_mem _, by simp⟩
  have hpk : ∀ p ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀), ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l,
      p * κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀) := fun p hp κ hκ => mul_mem hp (principalCongruenceSubgroupGL_anti (by omega) hκ)
  have hS : ∀ μ, ∀ k ∈ Kv n v, mS (tμ n v μ) * k ∈ S → μ = 0 := by
    rintro μ k hk ⟨y, hy, p, hp, -, κ, hκ, k', hk', e⟩
    obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hy
    have := levi_rel (a := tμ n v μ) (b := 0) hk
      (mul_mem (siegelLevi_mem_Kv_iff.2 (principalCongruenceSubgroupGL_le₄ _ (hpk p hp κ hκ))) (Kvc_le _ hk')) (by simpa using e)
    exact iwasawa_unique UniT.one hu (one_mem _) this (by simp)
  refine ⟨W, hWm, Φ, _, (normalizedHaar (Kv n v) Set.univ).real (Subtype.val ⁻¹' S) • W 1, flatSec_fext iw M hv,
    smul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨((So.preimage continuous_subtype_val).measure_pos _
      ⟨1, S1⟩).ne', measure_ne_top _ _⟩) hW1, fun s => ?_⟩
  set z : 𝔣.Z := fun i => z₀ i + s with hz
  have hvz := (flatSec_fext iw M hv).1 z
  set g := wh M 𝔣 Λ du z (flatExtension iw M du z₀ f₀ z) with hg
  obtain ⟨-, -, s3, s4⟩ := sectionIntegrandEquivariance_holds M ⊤ 0 g Φ (isSec_wh_of_vSec M Λ hvz)
  replace s4 := s4 fun x u a hu => functional_rt_twd_uniT_mul hΛ du (hvz.1 x) hu a
  have IN : ∀ y ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ x, W (y * x) * wPhi M Φ g (y * x) = W x * wPhi M Φ g x := by
    intro y hy x
    rw [hW.2 W hWm y hy, s4 y hy]
    have := Circle.coe_ne_zero (ψ (genericCharacterArg 2⁻¹ y))
    field_simp
  have IA : ∀ a, ∀ k ∈ Kvc n v (max m₁ l), W (mS a * k) * wPhi M Φ g (mS a * k) = W (mS a) *
      ((‖a.val.det‖ : ℂ) ^ (0 + 1 + (n : ℂ) / 2) * Φ.1 (eA n _ ᵥ* a.val) *
        ((‖(signedDualTwist du a).val.det‖ : ℂ) ^ s * Λ z₀ (rt (signedDualTwist du a) ξ))) := by
    intro a k hk
    obtain ⟨hk', e1, e2⟩ := hm₁ k (Kvc_anti (le_max_left _ _) hk)
    have e3 := h3 ⟨k, hk'⟩ hk e2 1
    rw [one_mul, h5] at e3
    have e4 := s3 a (M.s ⟨k, hk'⟩)
    rw [M.projSection, e1] at e4
    rw [← rightTranslate_apply₂ k W, hm₀ k (Kvc_anti (by omega) hk), e4]
    congr 2
    rw [← hΛ.2.2 z₀ s _ (𝔣.isRightInvariantSpace_inducedFamilySpace _ (signedDualTwist du a) _ hξ), ← smul_eq_mul, ← map_smul]
    simp only [hg, wh]
    congr 1
    ext1 x
    have : z - z₀ = fun _ => s := by ext; simp [hz]
    simp only [rightTranslate_apply₂, flatExtension, M.projSection, iwasawaBlockExponent_of_mem_maximalCompact iw _ du (Kvc_le _ hk), e3, this, monomial_blockExponent_const, cpow_det_mul,
      Pi.smul_apply, smul_smul, mul_comm]
  rw [VectorSectionZeta, Zeta]
  refine iwasawaIntegral_ind (I := fun x => W x * wPhi M Φ g x) So hS ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, p, hp, e, κ, hκ, k, hk', rfl⟩
    have hK := hpk p hp κ hκ
    have e1 := congrFun (hm₀ _ (siegelLevi_mem_congruenceSubgroup (principalCongruenceSubgroupGL_anti (le_max_left _ _) hK))) 1
    rw [rightTranslate_apply₂, one_mul] at e1
    rw [IN y hy, IA _ k hk', e1, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ hK), norm_det_integralGLSubgroup (twd_mem_integralGL₂ du (principalCongruenceSubgroupGL_le₄ _ hK)),
      signedDualTwist_mul₂, rightTranslate_mul₂, hfix _ (tw_c du hκ), (hk p e).1 hp, Units.val_mul, ← vecMul_vecMul, e, closedBallIndicator_apply,
      if_pos (row_c hκ)]
    simp
  · obtain ⟨a, b, k, hk', e⟩ := h6 (M.lift x) fun h => hx (by
      have : flatExtension iw M du z₀ f₀ z (M.lift x) = 0 := funext fun g => by simp [flatExtension, h]
      simp [wPhi, hg, wh, this])
    rw [M.proj_lift₂, siegelLevi_mul_siegelUnipotent, mul_assoc] at e
    rw [e, IN _ (siegelUnipotent_mem_unipotentRadical_wtB _), IA a k hk'] at hx
    simp only [ne_eq, mul_eq_zero, not_or] at hx
    obtain ⟨-, ⟨-, hΦ⟩, -, hL⟩ := hx
    obtain ⟨κ, hκ, eκ⟩ := exists_row hn (by omega : 0 < l) (r := eA n _ ᵥ* a.val) (by
      by_contra h; exact hΦ (if_neg h))
    have ep : eA n _ ᵥ* (a * κ⁻¹).val = eA n _ := by
      rw [Units.val_mul, ← vecMul_vecMul, ← eκ, vecMul_vecMul]; simp
    obtain ⟨u, hu, hp⟩ := (hk _ ep).2 (by
      rwa [← hfix _ (tw_c du hκ), ← rightTranslate_mul₂, ← signedDualTwist_mul₂, inv_mul_cancel_right])
    refine ⟨_, mul_mem (siegelUnipotent_mem_unipotentRadical_wtB (symCongruence a.val b)) (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu), _, hp, ?_, κ, hκ, k, hk', ?_⟩
    · rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul hu.inv, ep]
    · rw [e, mul_assoc, ← mul_assoc (mS u), ← siegelLevi_mul]; simp [mul_assoc]
end LA
end SymplecticTransfer
