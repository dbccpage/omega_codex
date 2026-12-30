import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.ThetaKernel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem teich_sep {x y : PadicComplexIntegers₃ p} {n : ℕ} (ex : x ^ p ^ n = x) (ey : y ^ p ^ n = y) (h : residueDatum x = residueDatum y)
    (hn : 0 < n) : x = y := by
  by_contra hne
  have hS : (∑ i ∈ Finset.range (p ^ n), x ^ i * y ^ (p ^ n - 1 - i)) * (x - y) = x - y := by
    rw [geom_sum₂_mul, ex, ey]
  have h1 : ∑ i ∈ Finset.range (p ^ n), x ^ i * y ^ (p ^ n - 1 - i) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (by rw [hS, one_mul])
  have h2 : residueDatum (∑ i ∈ Finset.range (p ^ n), x ^ i * y ^ (p ^ n - 1 - i)) = 0 := by
    rw [map_sum]
    simp only [map_mul, map_pow, h]
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.1 hi; omega)])]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow hn.ne', zero_mul]
  rw [h1, map_one] at h2
  exact one_ne_zero h2

theorem exists_mem_eq_untilt_of_galois_fixed {𝒦 : PadicCoeffField p} {ζ : Fl p} (h : BreuilKisin.FreenessAndGeneration.kk 𝒦 ζ) :
    ∃ c : Qp p, c ∈ 𝒦 ∧ (c : ℂ_[p]) = ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) := by
  obtain ⟨⟨n, hn, e⟩, hfix⟩ := h
  obtain ⟨c, hc⟩ := untilt_alg hn e
  refine ⟨c, BreuilKisin.FreenessAndGeneration.mem_K fun g hg => ?_, hc⟩
  apply coe_inj
  rw [← σC_coe, hc]
  have := congrArg (fun z : PadicComplexIntegers₃ p => (z : ℂ_[p])) (untilt_σF g ζ)
  rw [hfix g hg] at this
  exact this.symm

theorem teich_digit (B : Base p) {c : Qp p} (hcK : c ∈ B.𝒦) (hc : ‖c‖ ≤ 1) :
    ∃ c0 : Qp p, c0 ∈ B.𝒦 ∧ ‖c0‖ ≤ 1 ∧ (∃ m, 0 < m ∧ c0 ^ p ^ m = c0) ∧ ‖c - c0‖ ≤ ‖B.π‖ := by
  have hU : IsUnif B.𝒦 B.π := ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩
  obtain ⟨ζ, hζ, hd⟩ := BreuilKisin.FreenessAndGeneration.res_k hU ⟨c, hcK⟩ hc
  obtain ⟨c0, hc0K, hc0⟩ := exists_mem_eq_untilt_of_galois_fixed hζ
  obtain ⟨⟨m, hm, e⟩, -⟩ := hζ
  refine ⟨c0, hc0K, ?_, ⟨m, hm, coe_inj ?_⟩, ?_⟩
  · rw [← PadicComplex.norm_extends, hc0]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (PreTilt.untilt ζ).2
  · rw [BreuilKisin.FreenessAndGeneration.c_pow, hc0]
    have := congrArg (fun z : Fl p => ((PreTilt.untilt z : PadicComplexIntegers₃ p) : ℂ_[p])) e
    simpa [map_pow] using this
  · rw [← PadicComplex.norm_extends, BreuilKisin.FreenessAndGeneration.c_sub, hc0]; exact hd

theorem ex_tau (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (σ : Sg E) : ∃ τ : SgK B.𝒦 E, Lies σ τ := by
  obtain ⟨g, hg⟩ := ext_gal σ
  let f : B.𝒦 →ₐ[ℚ_[p]] Qp p := (g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp B.𝒦.val
  refine ⟨f.codRestrict E.toSubalgebra (fun b => hE.split f b), fun b => ?_⟩
  have e1 : ((f.codRestrict E.toSubalgebra (fun b => hE.split f b) b : E) : Qp p) = g.symm b := rfl
  rw [← hg, e1]
  exact g.apply_symm_apply _

theorem tau_eq (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {i j : SgK B.𝒦 E}
    (h : thS (σOf i) (componentXiElement B j) = 0) : i = j := by
  have hKE := le_of_split hE.split
  have hj : jS (σOf i) = jK j := by
    by_contra hne
    rw [componentXiElement, map_add, map_mul, map_sub, map_sub, thetaEmbedding_idempotent, if_neg hne] at h
    simp at h
  have hπ : (σOf i) (j ⟨B.π, B.unif.1⟩) = B.π := by
    rw [componentXiElement, map_add, map_mul, map_sub, map_sub, thetaEmbedding_idempotent, if_pos hj, thetaEmbedding_ainfInclusion, thetaEmbedding_algebraMap, theta_teichmuller_eq_untilt₂, map_one] at h
    have h' : sO (σOf i) (πE B j) = ((PreTilt.untilt B.x : PadicComplexIntegers₃ p) : ℂ_[p]) := by linear_combination h
    rw [B.h5.untilt] at h'
    exact coe_inj h'
  let ρ : B.𝒦 →ₐ[ℚ_[p]] Qp p := (σOf i).comp j
  obtain ⟨g, hg⟩ := ext_gal ρ
  have nρ : ∀ b : B.𝒦, ‖ρ b‖ = ‖(b : Qp p)‖ := fun b => by rw [← hg, norm_gal]
  have teich : ∀ c0 : Qp p, ∀ hc0K : c0 ∈ B.𝒦, ‖c0‖ ≤ 1 → (∃ m, 0 < m ∧ c0 ^ p ^ m = c0) →
      ρ ⟨c0, hc0K⟩ = c0 := fun c0 hc0K hc01 ⟨m, hm, e⟩ => by
    have h1 : ‖ρ ⟨c0, hc0K⟩‖ ≤ 1 := by rw [nρ]; exact hc01
    have ht1 : ‖((j ⟨c0, hc0K⟩ : E) : Qp p)‖ ≤ 1 := by rw [norm_τ]; exact hc01
    let t : OE E := ⟨_, (j ⟨c0, hc0K⟩).2, ht1⟩
    have ex : (⟨(ρ ⟨c0, hc0K⟩ : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p) ^ p ^ m =
        ⟨(ρ ⟨c0, hc0K⟩ : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      rw [← BreuilKisin.FreenessAndGeneration.c_pow, ← map_pow, show (⟨c0, hc0K⟩ : B.𝒦) ^ p ^ m = ⟨c0, hc0K⟩ from Subtype.ext e]
    have ey : (⟨(c0 : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p) ^ p ^ m =
        ⟨(c0 : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      rw [← BreuilKisin.FreenessAndGeneration.c_pow, e]
    have er : residueDatum ⟨(ρ ⟨c0, hc0K⟩ : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ =
        residueDatum ⟨(c0 : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ := by
      have a1 : jS (σOf i) t = residueDatum ⟨(ρ ⟨c0, hc0K⟩ : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ := by
        show residueDatum (thO (σOf i) (algebraMap _ (IntegersTensorAinf E) t)) = _
        congr 1; apply Subtype.ext
        show thS (σOf i) (algebraMap _ (IntegersTensorAinf E) t) = _
        rw [thetaEmbedding_algebraMap]; rfl
      have a2 : jS (σOf j) t = residueDatum ⟨(c0 : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ := by
        show residueDatum (thO (σOf j) (algebraMap _ (IntegersTensorAinf E) t)) = _
        congr 1; apply Subtype.ext
        show thS (σOf j) (algebraMap _ (IntegersTensorAinf E) t) = _
        rw [thetaEmbedding_algebraMap]
        show (((σOf j) (j ⟨c0, hc0K⟩) : Qp p) : ℂ_[p]) = _
        rw [σOf_lies j]
      rw [← a1, ← a2, hj]; rfl
    exact coe_inj (congrArg Subtype.val (teich_sep ex ey er hm))
  have hρπ : ρ ⟨B.π, B.unif.1⟩ = B.π := hπ
  have key : ∀ N : ℕ, ∀ c : B.𝒦, ‖(c : Qp p)‖ ≤ 1 → ‖ρ c - c‖ ≤ ‖B.π‖ ^ N := by
    intro N
    induction N with
    | zero =>
      intro c hc
      rw [pow_zero]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [nρ]; exact hc) (by rw [norm_neg]; exact hc))
    | succ N ih =>
      intro c hc
      obtain ⟨c0, hc0K, hc01, ht, hd⟩ := teich_digit B c.2 hc
      have hπ0 : B.π ≠ 0 := norm_pos_iff.1 B.unif.2.1
      let c1 : B.𝒦 := ⟨((c : Qp p) - c0) / B.π, div_mem (sub_mem c.2 hc0K) B.unif.1⟩
      have hc1 : ‖(c1 : Qp p)‖ ≤ 1 := by
        show ‖((c : Qp p) - c0) / B.π‖ ≤ 1
        rw [norm_div, div_le_one B.unif.2.1]; exact hd
      have ec : c = ⟨c0, hc0K⟩ + ⟨B.π, B.unif.1⟩ * c1 := Subtype.ext (by
        show (c : Qp p) = c0 + B.π * (((c : Qp p) - c0) / B.π)
        field_simp; ring)
      have e2 : ρ c - c = B.π * (ρ c1 - c1) := by
        conv_lhs => rw [ec]
        rw [map_add, map_mul, teich c0 hc0K hc01 ht, hρπ]
        push_cast; ring
      rw [e2, norm_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih c1 hc1) (norm_nonneg _)
  have hint : ∀ c : B.𝒦, ‖(c : Qp p)‖ ≤ 1 → ρ c = c := fun c hc => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) B.unif.2.2.1) fun N => key N c hc))
  have hall : ∀ b : B.𝒦, ρ b = b := fun b => by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖B.π ^ k * (b : Qp p)‖ ≤ 1 := by
      by_cases hb : (b : Qp p) = 0
      · exact ⟨0, by simp [hb]⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hb)) B.unif.2.2.1
      refine ⟨k, ?_⟩
      rw [norm_mul, norm_pow]
      calc ‖B.π‖ ^ k * ‖(b : Qp p)‖ ≤ ‖(b : Qp p)‖⁻¹ * ‖(b : Qp p)‖ :=
            mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)
    have := hint (⟨B.π, B.unif.1⟩ ^ k * b) (by simpa using hk)
    rw [map_mul, map_pow, hρπ] at this
    have hπk : (B.π ^ k : Qp p) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 B.unif.2.1)
    exact mul_left_cancel₀ hπk (by simpa using this)
  refine AlgHom.ext fun b => ?_
  apply (σOf i).injective
  show (σOf i) (i b) = (σOf i) (j b)
  rw [σOf_lies i b]
  exact (hall b).symm

theorem prod_componentXiElement_associated_one_tmul_xi (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) :
    Associated (∏ τ, componentXiElement B τ) ((1 : OE E) ⊗ₜ xi p) := by
  have h2 : iT E (xi p) ∣ ∏ τ, componentXiElement B τ := xi_dvd_T (bas p).C (bdRPlusProperties_holds p) drs _ fun σ => by
    obtain ⟨τ, hτ⟩ := ex_tau B hE σ
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ τ) (theta_componentXiElement B hE hτ)
  obtain ⟨Eis, hEis, hass⟩ := PowerSeriesFiltrations.eis (hWB B) (base_x_isTiltUniformiser B)
  have hθ : θ p Eis = 0 := by
    obtain ⟨v, hv⟩ := hass
    have := congrArg (θ p) hv
    rw [map_mul, θ_xi] at this
    exact (mul_eq_zero.1 this).resolve_right (fun h0 => by
      have := congrArg (θ p) (v.mul_inv); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this)
  let R := BreuilKisin.E.SO E (BreuilKisinRingClosure (WittSubringOfBase B) B.x)
  have hxR : ∀ τ, componentXiElement B τ ∈ R := fun τ => (mem_SO B).1 (xiK_breuilKisinCoeffSubmodule B hE τ)
  have h1 : ∏ τ, (⟨componentXiElement B τ, hxR τ⟩ : R) ∣ ⟨iT E Eis, BreuilKisin.E.SO_i hEis⟩ :=
    prod_dvd (C := ℂ_[p]) (fun τ => (⟨componentXiElement B τ, hxR τ⟩ : R)) (fun τ => (thS (σOf τ)).comp R.val.toRingHom)
      (fun τ r => ⟨fun h0 => by
        obtain ⟨s, hs, e⟩ := ker_b B hE (σOf_lies τ) ((mem_SO B).2 r.2) h0
        exact ⟨⟨s, (mem_SO B).1 hs⟩, Subtype.ext e⟩, fun ⟨c, hc⟩ => by
        rw [hc, map_mul]
        show thS (σOf τ) (componentXiElement B τ) * _ = 0
        rw [theta_componentXiElement B hE (σOf_lies τ), zero_mul]⟩)
      (fun i j h => tau_eq B hE h) Finset.univ _ (fun τ _ => by
        obtain ⟨s, hs, e⟩ := ker_b B hE (σOf_lies τ) (iT_mem_breuilKisinCoeffSubmodule B hEis) (by rw [thetaEmbedding_ainfInclusion, hθ]; rfl)
        exact ⟨⟨s, (mem_SO B).1 hs⟩, Subtype.ext e⟩)
  have h3 : ∏ τ, componentXiElement B τ ∣ iT E Eis := by
    obtain ⟨c, hc⟩ := h1
    refine ⟨c.1, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this
  exact (associated_of_dvd_dvd_of_mul_eq_zero_imp h2 (h3.trans (map_dvd _ hass.dvd)) (coeffAinf_eq_zero_of_mul_eq_zero c0_xi_ne)).symm

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
