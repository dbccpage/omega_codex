import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {𝔣 : Fam n v}
theorem mono_add' {r : ℕ} (e : Fin r → ℤ) (w w' : Fin r → ℂ) :
    mono v e (w + w') = mono v e w * mono v e w' := by
  simp [mono, LocalFactorsTheory.powerPoint, Complex.cpow_add _ _ ofReal_residueCard_ne_zero, mul_zpow, Finset.prod_mul_distrib]
variable (𝔣) in
def Tm (z z' : 𝔣.Z) : 𝔣.InducedFamilySpace z →ₗ[ℂ] 𝔣.InducedFamilySpace z' where
  toFun ξ := ⟨fun g => mono v (ee 𝔣.β g) (z' - z) • ξ.1 g, by simpa using tw_mem_Pi (z' := z') ξ.2 1⟩
  map_add' _ _ := Subtype.ext (funext fun g => smul_add _ _ _)
  map_smul' c _ := Subtype.ext (funext fun g => smul_comm (mono v (ee 𝔣.β g) (z' - z)) c _)
theorem parameterTransfer_parameterTransfer (z z') (ξ : 𝔣.InducedFamilySpace z) : Tm 𝔣 z' z (Tm 𝔣 z z' ξ) = ξ := Subtype.ext (funext fun g => by
  simp [Tm, smul_smul, ← mono_add'])
variable (𝔣) in
def piZ (z : 𝔣.Z) : Representation ℂ (GL (Fin n) (Fv F v)) (𝔣.InducedFamilySpace 0) where
  toFun g := Tm 𝔣 z 0 ∘ₗ (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g ∘ₗ Tm 𝔣 0 z
  map_one' := LinearMap.ext fun x => by simp [parameterTransfer_parameterTransfer]
  map_mul' g h := LinearMap.ext fun x => by simp [parameterTransfer_parameterTransfer]
variable (𝔣) in
def TT (z : 𝔣.Z) : 𝔣.InducedFamilySpace 0 →ₗ[ℂ] 𝔣.Fn := (𝔣.InducedFamilySpace z).subtype ∘ₗ Tm 𝔣 0 z
theorem TT_mem (z x) : TT 𝔣 z x ∈ 𝔣.InducedFamilySpace z := (Tm 𝔣 0 z x).2
theorem TT_inj (z) : Function.Injective (TT 𝔣 z) := fun x y h => by
  rw [← parameterTransfer_parameterTransfer 0 z x, ← parameterTransfer_parameterTransfer 0 z y]; exact congrArg _ (Subtype.ext h)
theorem TT_range (z f) : f ∈ 𝔣.InducedFamilySpace z ↔ ∃ x, TT 𝔣 z x = f :=
  ⟨fun h => ⟨Tm 𝔣 z 0 ⟨f, h⟩, congrArg Subtype.val (parameterTransfer_parameterTransfer z 0 _)⟩, fun ⟨x, h⟩ => h ▸ TT_mem z x⟩
theorem TT_pi (z g x) : TT 𝔣 z (piZ 𝔣 z g x) = rt g (TT 𝔣 z x) := congrArg Subtype.val (parameterTransfer_parameterTransfer z 0 _)
theorem TT_flat (x) : 𝔣.Flat fun z => TT 𝔣 z x :=
  ⟨fun z => TT_mem z x, fun z z' k hk => by simp [TT, Tm, ee_eq_zero_of_mem_integralGL hk]⟩
theorem TT_eq {ξ} (h : 𝔣.Flat ξ) (z) : TT 𝔣 z ⟨ξ 0, h.1 0⟩ = ξ z := funext fun g => (flat_eq h 0 z g).symm
theorem piZ_eq_of_mem_integralGL (z) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : piZ 𝔣 z k = (𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep k :=
  LinearMap.ext fun x => TT_inj z (by rw [TT_pi]; funext g; simp [TT, Tm, ee_mul_of_mem_integralGL g hk])
theorem smooth_piZ (z) : Smooth (piZ 𝔣 z) := fun x => by
  simp only [← (TT_inj z).eq_iff, TT_pi]
  exact Fam.smooth_of_mem_inducedFamilySpace (TT_mem z x)
theorem laurent_matrixCoefficient_piZ (g x) (φ : 𝔣.InducedFamilySpace 0 →ₗ[ℂ] ℂ) : LocalFactorsTheory.Laurent (qv v) fun z => φ (piZ 𝔣 z g x) := by
  obtain ⟨m, ρ, η, h, e⟩ := flat_tr (TT_flat x) g
  have : ∀ z, piZ 𝔣 z g x = ∑ l, ρ l z • ⟨η l 0, (h l).2.1 0⟩ := fun z => TT_inj z (by
    simp only [TT_pi, e, map_sum, map_smul, TT_eq (h _).2])
  simp only [this, map_sum, map_smul, smul_eq_mul]
  exact LC.lsum _ fun l _ => (h l).1.mul (.const _)
def ww (du : Bool) (μ : Fin n → ℤ) : Fin n → ℤ := if du then fun i => -μ i.rev else μ
theorem tw_t (du μ) : tw du (tμ n v μ) = tμ n v (ww du μ) := by cases du <;> simp [tw, ww, starGL_tμ]
theorem tw_tw (du) (a : GL (Fin n) (Fv F v)) : tw du (tw du a) = a := by cases du <;> simp [tw]
def twH (du : Bool) : GL (Fin n) (Fv F v) →* GL (Fin n) (Fv F v) := ⟨⟨tw du, tw_one du⟩, tw_mul du⟩
theorem ww_true_om {i : ℕ} (hi : i ≤ n) : ww true (om n i) = om n (n - i) + fun _ => -1 := by
  funext a
  simp only [ww, om, if_true, Pi.add_apply, Fin.val_rev]
  split_ifs <;> omega
def rh (μ : Fin n → ℤ) : ℝ := ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - i) * μ i
theorem rh_ww_true (μ : Fin n → ℤ) : rh (ww true μ) = rh μ := by
  rw [rh, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ww, if_true, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [Nat.cast_sub i.2]; push_cast; ring
theorem rh_add_const (μ : Fin n → ℤ) (s : ℤ) : rh (μ + fun _ => s) = rh μ := by
  have := rh_ww_true (n := n) fun _ => s
  simp only [rh, ww, if_true, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Pi.add_apply, Int.cast_add,
    mul_add, Finset.sum_add_distrib] at this ⊢
  linarith
theorem generalLinear_exponent_bound (hA : InAdm 𝔣) (hE : InExpGL 𝔣) (du z) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) {e}
    (h : JacEig (𝔣.InducedFamilySpace z) (unipotentRadicalGL (ww du (om n i)) _) (tμ n v (ww du (om n i))) e) :
    ∃ I : Finset (Fin n), I.card = i ∧ ‖e‖ ≤ δnh v (om n i) * qv v ^ (-∑ a ∈ I, (sgn 𝔣 du z (𝔣.β.blk a)).re) := by
  cases du
  · exact hE z i e h1 hi h
  have hp := residueCard_pos₃ v
  obtain ⟨κ, k1, k2⟩ := exists_central_scalar_induced hA z
  have hr : unipotentRadicalGL (ww true (om n i)) (Fv F v) = unipotentRadicalGL (om n (n - i)) _ := by
    ext u; simp [mem_unipotentRadicalGL, Rad, ww_true_om hi]
  have h2 : JacEig (𝔣.InducedFamilySpace z) (unipotentRadicalGL (om n (n - i)) _) (tμ n v (om n (n - i))) (κ * e) := by
    rw [hr] at h
    obtain ⟨ξ, a, b, c⟩ := h
    refine ⟨ξ, a, b, ?_⟩
    have : tμ n v (om n (n - i)) = tμ n v (ww true (om n i)) * tμ n v fun _ => 1 := by
      rw [← tμ_add, ww_true_om hi]; congr 1; funext; simp
    rw [this, rightTranslate_mul₂, k2 ξ a, rightTranslate_smul, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ c
  obtain ⟨I, hI, h3⟩ : ∃ I : Finset (Fin n), I.card = n - i ∧
      ‖κ * e‖ ≤ δnh v (om n (n - i)) * qv v ^ (-∑ a ∈ I, (z (𝔣.β.blk a)).re) := by
    by_cases h0 : n - i = 0
    · rw [h0, show om n 0 = 0 from funext fun _ => by simp [om]] at h2 ⊢
      obtain ⟨ξ, -, b, c⟩ := h2
      have : κ * e = 1 := by
        by_contra ne
        have := Submodule.smul_mem _ (1 - κ * e)⁻¹ c
        rw [tμ_zero, rightTranslate_one₃, show ξ - (κ * e) • ξ = (1 - κ * e) • ξ by rw [sub_smul, one_smul], smul_smul,
          inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm ne)), one_smul] at this
        exact b this
      exact ⟨∅, rfl, by simp [this, δnh]⟩
    · exact hE z _ _ (by omega) (by omega) h2
  refine ⟨Iᶜ, by simp [Finset.card_compl, hI]; omega, ?_⟩
  have e1 : δnh v (om n (n - i)) = δnh v (om n i) := by
    rw [LC.δnh_eq, LC.δnh_eq]
    exact congrArg _ ((rh_add_const _ (-1)).symm.trans (ww_true_om hi ▸ rh_ww_true _))
  rw [norm_mul, k1, e1, ← Finset.sum_add_sum_compl I, neg_add, Real.rpow_add hp, mul_assoc, mul_comm] at h3
  have h4 := le_of_mul_le_mul_right h3 (by positivity)
  rw [Real.rpow_neg hp.le, inv_mul_le_iff₀ (by positivity), mul_comm] at h4
  simpa [sgn] using h4
theorem exists_whittakerFamily_support_bound (hψ : ψ ≠ 1) {Λ} (hΛ : 𝔣.Jac ψ Λ) (du) {ξ} (hξ : 𝔣.Flat ξ) : ∃ c : ℕ, ∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n),
    ∀ μ, Λ z (rt (signedDualTwist du (tμ n v μ * k)) (ξ z)) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i := by
  obtain ⟨x₀, hx⟩ := psi_ne hψ
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL ((flat_open hξ).mem_nhds fun z => rightTranslate_one₃ _)
  obtain ⟨c, hc⟩ := suppGL (n := n) x₀ m.succ_pos
  refine ⟨c, fun z k hk => hc (fun x => ψ x) (fun g => Λ z (rt (signedDualTwist du (g * k)) (ξ z))) hx
    (fun u a hu => by rw [mul_assoc, functional_rt_twd_uniT_mul hΛ du (hξ.1 z) hu]) fun g j hj => ?_⟩
  rw [show g * j * k = g * k * (k⁻¹ * j * k⁻¹⁻¹) by group, SymplecticTransfer.signedDualTwist_mul, rightTranslate_mul₂,
    hm _ (tw_c du (principalCongruenceSubgroupGL_conj (inv_mem hk) (principalCongruenceSubgroupGL_anti m.le_succ hj))) z]
theorem stMatGL (hc : Continuous ψ) (hψ : ψ ≠ 1) : StMatGL 𝔣 ψ := by
  intro hA hE Λ hΛ du ξ hξ
  obtain ⟨c0, h0⟩ := exists_whittakerFamily_support_bound hψ hΛ du hξ
  refine ⟨c0, fun c hcc => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_principalCongruenceSubgroupGL ((flat_open hξ).mem_nhds fun z => rightTranslate_one₃ _)
  obtain ⟨m₁, -, hm₁⟩ := exists_level_cong_torusConj (v := v) (-ww du (cumulativeExponent (n := n) c 0)) (m₀ + 1)
  obtain ⟨m₂, hm₂⟩ := exists_principalCongruenceSubgroupGL (ι := Fin n) ((continuous_superdiagonalSum.comp Units.continuous_val).continuousAt.preimage_mem_nhds
    (x := 1) (by simpa using psi_nhds hc hψ))
  let m := m₁ + m₂ + 1
  have hs : Smooth (𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep := fun x => by
    simp only [Subtype.ext_iff]
    exact Fam.smooth_of_mem_inducedFamilySpace x.2
  have e1 : ∀ a : GL (Fin n) (Fv F v), signedDualTwist du a = signedDualTwist du 1 * tw du a := fun a => by rw [← SymplecticTransfer.signedDualTwist_mul, one_mul]
  obtain ⟨D, U, l, u, q1, q2, q3, h1, h2⟩ := abs_mat (piZ 𝔣) _ smooth_piZ hs (principalCongruenceSubgroupGL_compact m)
    (fun z j hj => piZ_eq_of_mem_integralGL z (principalCongruenceSubgroupGL_le₄ m hj)) (Pi_adm hA 0 (by omega))
    (fun i : Fin n => tμ n v (ww du (om n (i + 1)))) _
    (fun i => iwahori_factorization_generalLinear (by omega) (fun a b h => by
      cases du
      · exact fundamentalCoweight_antitone₃ _ h
      · exact neg_le_neg (fundamentalCoweight_antitone₃ _ (Fin.rev_le_rev.2 h))) fun a b => by
      cases du
      · exact fundamentalCoweight_le_add_one _ a b
      · have := fundamentalCoweight_le_add_one (i + 1) b.rev a.rev; simp only [ww, if_true]; omega)
    (fun z => Λ z ∘ₗ rtL (signedDualTwist du 1) ∘ₗ TT 𝔣 z) (fun z a ha x => by
      have e : ψ (supA (tw du a).val) = 1 := hm₂ _ (tw_c du (principalCongruenceSubgroupGL_anti (by omega) ha.1))
      have := functional_rt_twd_uniT_mul hΛ du (TT_mem z x) (u := tw du a) (by
        cases du
        · exact ha.2
        · exact UniT.star ha.2) 1
      rw [mul_one, e1, tw_tw, e] at this
      simpa [TT_pi, rightTranslate_rightTranslate] using this) (LocalFactorsTheory.Laurent (qv v)) laurent_matrixCoefficient_piZ
    (fun x => hΛ.2.1 _ (TT_flat x) _) (tμ n v (ww du (cumulativeExponent c 0)))
  refine ⟨D, U, l, fun k => u ((𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep (tw du k) ⟨ξ 0, hξ.1 0⟩),
    ((orb_lc hs _).comp_continuous (f := fun k : IntegralGLSubgroup v (Fin n) => tw du k.1) ?_).comp u, q1, q2,
    fun k => q3 _, fun i z e he => ?_, fun z k => ⟨fun a => ?_, fun μ hμ i j e => ?_⟩⟩
  · cases du
    · exact continuous_subtype_val
    · exact continuous_starGL.comp continuous_subtype_val
  · by_cases e0 : e = 0
    · obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := i + 1)
        (by simpa using i.2)
      have := residueCard_pos₃ v
      exact ⟨I, hI, by rw [e0, norm_zero, LC.δnh_eq]; positivity⟩
    · exact generalLinear_exponent_bound hA hE du z (by omega) i.2 (jacEig_of _ (TT 𝔣 z) (TT_inj z) (TT_range z) (TT_pi z)
        (h1 i z e he e0))
  · have hk := tw_K du k.2
    rw [← h2 z _ ?_ a]
    · have : (List.ofFn fun i : Fin n => tμ n v (ww du (om n (i + 1))) ^ a i).prod =
          twH du (tμ n v (∑ i, a i • om n (i + 1))) := by
        rw [← t_prod, map_list_prod, List.map_ofFn]
        simp only [Function.comp_def, map_pow, ← tw_t]; rfl
      rw [this, ← piZ_eq_of_mem_integralGL z hk, ← tw_t, e1, cumulativeExponent_eq_sum c a, tμ_add]
      simp [TT_pi, TT_eq hξ, rightTranslate_rightTranslate, tw_mul, twH, mul_assoc]
    · intro j hj
      have := t_conj (-ww du (cumulativeExponent c 0)) j
      rw [tμ_neg, inv_inv] at this
      have h3 := (mem_principalCongruenceSubgroupGL_pos m₀.succ_pos).2 (this ▸ hm₁ _ (principalCongruenceSubgroupGL_anti (show m₁ ≤ m by omega) hj).1)
      have h4 := hm₀ _ (principalCongruenceSubgroupGL_conj (inv_mem hk) (principalCongruenceSubgroupGL_anti m₀.le_succ h3)) z
      refine TT_inj z ?_
      simp only [← piZ_eq_of_mem_integralGL z hk, TT_pi, TT_eq hξ]
      conv_rhs => rw [← h4]
      simp only [rightTranslate_rightTranslate]; congr 1; group
  · have := h0 z k k.2 μ hμ i j e; omega
end SymplecticTransfer.LB
