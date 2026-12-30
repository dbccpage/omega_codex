import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamDensity.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BdRPlusDensity
open Ideal Polynomial PadicHodge PadicHodge.G ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem galois_fixes_untilt_root {x : Fl p} {g : Γ p} (hg : σF g x = x) (n : ℕ) :
    σC g (((rt n x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = (((rt n x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) := by
  have h1 : σF g (rt n x) = rt n x := by rw [← rt_galois_comm, hg]
  have h2 := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g (rt n x))
  rw [h1] at h2
  exact h2.symm

theorem exists_approx_teichmuller_mem {M : IntermediateField ℚ_[p] (Qp p)} {x : Fl p} (hfix : ∀ s ∈ M.fixingSubgroup, σF s x = x) (hE : ExInt M)
    (κ m : ℕ) : ∃ a ∈ M, ∃ (r : Ainf p) (d : BdRPlus p),
      aD p (tm x) - fD p a = (p : BdRPlus p) ^ m * aD p r + xiBdRPlus p ^ κ * d := by
  have hp0 : (0 : ℝ) < ‖(p : ℂ_[p])‖ / (2 * (p : ℝ) ^ p) := by
    have := norm_p_padicComplex_pos (p := p)
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  obtain ⟨α, hαfix, hα0⟩ := axC M.fixingSubgroup (((rt (m + κ) x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) _ hp0
    (fun g hg => by rw [galois_fixes_untilt_root (hfix g hg), sub_self, norm_zero]; exact hp0.le)
  have hαM : α ∈ M := mem_of_fix hαfix
  have hα : ‖(((rt (m + κ) x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) - α‖ < ‖(p : ℂ_[p])‖ := by
    refine hα0.trans_lt ?_
    have h2p : (0 : ℝ) < (p : ℝ) ^ p := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    have := norm_p_padicComplex_pos (p := p)
    rw [mul_div_assoc', mul_comm (2 : ℝ), ← div_div, mul_div_cancel_left₀ _ h2p.ne']
    linarith
  obtain ⟨β, hβ, r, d, h1, e⟩ := hE (κ + 1) α hαM (by
    rw [← PadicComplex.norm_extends, ← sub_sub_cancel (((rt (m + κ) x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) α,
      sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nOC _)
      (by rw [norm_neg]; exact hα.le.trans norm_p_lt.le)))
  have npQ : ‖(p : Qp p)‖ = ‖(p : ℂ_[p])‖ := by rw [← PadicComplex.norm_extends]; simp
  have h2 := congrArg (thD p) e
  rw [thetaBdR_algClosureToBdRPlus, map_add, pow_succ', mul_assoc, map_mul, thetaBdR_xi, zero_mul, add_zero, thetaBdR_ainfToBdRPlus] at h2
  have h3 : θ p (tm (rt (m + κ) x) - r) ∈ span {(p : PadicComplexIntegers₃ p)} ^ 1 := by
    rw [mem_span_p_pow_iff_norm_le, map_sub, theta_teichmuller_eq_untilt₂, pow_one]
    push_cast
    rw [← h2, ← sub_add_sub_cancel _ (α : ℂ_[p])]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα.le ?_)
    rwa [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, norm_sub_rev, ← npQ]
  obtain ⟨o, ho⟩ := mem_span_singleton_pow_iff_pow_dvd.1 h3
  obtain ⟨o, rfl⟩ := θ_surj o
  have h4 : tm (rt (m + κ) x) - r ∈ J0 p := by
    have : tm (rt (m + κ) x) - r - p * o ∈ J0 p := mem_sup_right (show θ p _ = 0 by
      rw [map_sub, ho]; simp)
    simpa using add_mem this (mul_mem_right o _ p_mem_J)
  have h5 := SModEq.pow_pow_add_one (p_mem_J (p := p)) (m := m + κ) (SModEq.sub_mem.2 h4)
  rw [SModEq.sub_mem, ← map_pow, tiltRoot_pow₂] at h5
  obtain ⟨y, z, e'⟩ := J_pow_xi (k := m) (m := κ + 1) h5
  obtain ⟨t, ht⟩ : xiBdRPlus p ^ (κ + 1) ∣ fD p β ^ p ^ (m + κ) - aD p r ^ p ^ (m + κ) :=
    Dvd.dvd.trans ⟨d, by linear_combination e⟩ (sub_dvd_pow_sub_pow _ _ _)
  have := congrArg (aD p) e'
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at this
  exact ⟨β ^ p ^ (m + κ), pow_mem hβ _, y, xiBdRPlus p * (aD p z - t), by
    rw [map_pow]; linear_combination this - ht⟩

theorem coe_pow (y : Qp p) (n : ℕ) : ((y ^ n : Qp p) : ℂ_[p]) = (y : ℂ_[p]) ^ n :=
  map_pow (UniformSpace.Completion.coeRingHom (α := Qp p)) y n
theorem coe_mul (y z : Qp p) : ((y * z : Qp p) : ℂ_[p]) = (y : ℂ_[p]) * (z : ℂ_[p]) :=
  map_mul (UniformSpace.Completion.coeRingHom (α := Qp p)) y z

theorem root_mem {π : Qp p} (hπ : π ≠ 0) {a : ℂ_[p]} (ha : a ^ p = (π : ℂ_[p])) :
    ∃ β : Qp p, (β : ℂ_[p]) = a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨β0, hβ0⟩ := IsAlgClosed.exists_pow_nat_eq π hp.pos
  obtain ⟨ω, hω⟩ := exists_prim (p := p) 1
  rw [pow_one] at hω
  have hω' : IsPrimitiveRoot ((ω : Qp p) : ℂ_[p]) p :=
    hω.map_of_injective (f := UniformSpace.Completion.coeRingHom) (UniformSpace.Completion.coe_injective (Qp p))
  have hβ0C : ((β0 : Qp p) : ℂ_[p]) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [PadicComplex.norm_extends, norm_zero, norm_eq_zero] at this
    exact hπ (by rw [← hβ0, this, zero_pow hp.ne_zero])
  have h1 : (a / (β0 : ℂ_[p])) ^ p = 1 := by
    rw [div_pow, ha, ← hβ0, coe_pow]; exact div_self (pow_ne_zero _ hβ0C)
  obtain ⟨i, -, hi⟩ := hω'.eq_pow_of_pow_eq_one h1
  refine ⟨β0 * ω ^ i, ?_⟩
  rw [coe_mul, coe_pow, hi]
  field_simp

theorem geom_untilt {e : Fl p} (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) :
    ∑ i ∈ Finset.range p, (e.untilt : PadicComplexIntegers₃ p) ^ i = 0 := by
  have h3 := geom_sum_mul (e.untilt : PadicComplexIntegers₃ p) p
  rw [show (e.untilt : PadicComplexIntegers₃ p) ^ p = (e ^ p).untilt from (map_pow _ _ _).symm, h1, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)

theorem geom_sum_eq_sub_one_pow_tilt {e : Fl p} (h2 : e ≠ 1) : ∑ i ∈ Finset.range p, e ^ i = (e - 1) ^ (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have h3 := geom_sum_mul e p
  have h4 : (e - 1) ^ p = e ^ p - 1 := by rw [sub_pow_char, one_pow]
  have h5 : (e - 1) ^ (p - 1) * (e - 1) = (e - 1) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  exact mul_right_cancel₀ (sub_ne_zero.2 h2) (by rw [h3, h5, h4])

theorem unif_assoc {𝒦 : IntermediateField ℚ_[p] (Qp p)} {π : Qp p} {x : Fl p} (h : CompatibleRootsHypotheses 𝒦 π x) :
    Associated (aD p (tm x) - fD p π) (xiBdRPlus p) := by
  have hx : ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]) := h.untilt
  rcases h.unif with rfl | hu
  · have e1 : aD p (tm x) - fD p ((p : ℕ) : Qp p) = aD p (tm x - p) := by
      rw [map_natCast, map_sub, map_natCast]
    rw [e1]
    refine Associated.map (aD p) (xi_gen _ ?_ ?_)
    · rw [map_sub, theta_teichmuller_eq_untilt₂, map_natCast, sub_eq_zero]
      exact Subtype.ext (by rw [hx]; simp)
    · rw [map_sub, coeffZero_teichmuller, c0_p, sub_zero, nF, hx]; simp
  · obtain ⟨hπK, hπ0, hπ1, hπmax⟩ := hu
    have hπne : π ≠ 0 := norm_pos_iff.1 hπ0
    have hπC : (π : ℂ_[p]) ≠ 0 := fun h0 => by
      have := congrArg norm h0
      rw [PadicComplex.norm_extends, norm_zero] at this
      linarith
    have hp := (Fact.out : p.Prime)
    have hyp : rt 1 x ^ p = x := by simpa using tiltRoot_pow₂ 1 x
    have hxy : ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = (((rt 1 x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p := by
      conv_lhs => rw [← hyp]
      rw [map_pow]; norm_cast
    obtain ⟨β, hβ⟩ := root_mem hπne (a := (((rt 1 x).untilt : PadicComplexIntegers₃ p) : ℂ_[p])) (by
      rw [← hxy, hx])
    have hβp : β ^ p = π := by
      apply UniformSpace.Completion.coe_injective (Qp p)
      rw [coe_pow, hβ, ← hxy, hx]
    have hβ0 : 0 < ‖β‖ := norm_pos_iff.2 (fun h0 => hπne (by rw [← hβp, h0, zero_pow hp.ne_zero]))
    have hβ1 : ‖β‖ < 1 := by
      by_contra! h1
      have : 1 ≤ ‖β‖ ^ p := one_le_pow₀ h1
      rw [← norm_pow, hβp] at this
      linarith
    have hβK : β ∉ 𝒦 := fun hK => by
      have h1 := hπmax β hK hβ1
      rw [← hβp, norm_pow] at h1
      have := pow_lt_self_of_lt_one₀ hβ0 hβ1 hp.one_lt
      linarith
    obtain ⟨σ, hσK, hσβ⟩ : ∃ σ ∈ 𝒦.fixingSubgroup, σ β ≠ β := by
      by_contra! hc
      exact hβK (mem_of_fix hc)
    have hσπ : σ π = π := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσK π hπK
    obtain ⟨e, he⟩ : rt 1 x ∣ σF σ (rt 1 x) := (tilt_dvd_iff_nF_le _ _).2 (tiltNorm_galois₃ _ _).le
    have hyC : ((σF σ (rt 1 x)).untilt : ℂ_[p]) = ((σ β : Qp p) : ℂ_[p]) := by
      rw [untilt_σF]
      change σC σ (((rt 1 x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = _
      rw [← hβ, σC_coe]
    have he1 : e.untilt ≠ 1 := fun h1 => hσβ (by
      apply UniformSpace.Completion.coe_injective (Qp p)
      rw [← hyC, he, map_mul, h1, mul_one, hβ])
    have hσx : σF σ x = x * e ^ p := by rw [← hyp, map_pow, he, mul_pow]
    have he2 : (e ^ p).untilt = 1 := by
      have h1 : ((σF σ x).untilt : ℂ_[p]) = (π : ℂ_[p]) := by
        rw [untilt_σF]; change σC σ ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = _; rw [hx, σC_coe, hσπ]
      rw [hσx, map_mul] at h1
      push_cast at h1
      rw [hx] at h1
      apply Subtype.ext
      have := mul_left_cancel₀ hπC (h1.trans (mul_one _).symm)
      simpa using this
    have hene : e ≠ 1 := fun h1 => he1 (by rw [h1, map_one])
    have hS : Associated (∑ i ∈ Finset.range p, tm e ^ i) (xi p) := by
      refine xi_gen _ ?_ ?_
      · rw [map_sum]; simp only [map_pow, theta_teichmuller_eq_untilt₂]; exact geom_untilt he2 he1
      · rw [map_sum]; simp only [map_pow, coeffZero_teichmuller]
        rw [geom_sum_eq_sub_one_pow_tilt hene, tiltNorm_pow₃]
        exact (fl1 (p := p)).epsilonValuation e he2 he1
    have hxu : IsUnit (aD p (tm x)) := (PadicHodge.G.D_unit _).2 (by
      rw [thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, hx]; exact hπC)
    have heu : IsUnit (aD p (tm e - 1)) := (PadicHodge.G.D_unit _).2 (by
      rw [thetaBdR_ainfToBdRPlus, map_sub, theta_teichmuller_eq_untilt₂, map_one]
      intro h0
      exact he1 (Subtype.ext (by simpa [sub_eq_zero] using h0)))
    have hD : Associated (aD p (tm (σF σ x)) - aD p (tm x)) (xiBdRPlus p) := by
      have e2 : tm (σF σ x) - tm x = tm x * (tm e - 1) * ∑ i ∈ Finset.range p, tm e ^ i := by
        rw [hσx, tiltTeichmuller_mul, tiltTeichmuller_pow, mul_assoc, mul_comm (tm e - 1), geom_sum_mul]; ring
      rw [← map_sub, e2, map_mul, map_mul]
      exact (associated_unit_mul_left _ _ (hxu.mul heu)).trans (hS.map (aD p))
    have hσA : σA σ (tm x) = tm (σF σ x) := WittVector.map_teichmuller p (σF σ) x
    have hσu : σDp σ (aD p (tm x) - fD p π) - (aD p (tm x) - fD p π) =
        aD p (tm (σF σ x)) - aD p (tm x) := by
      rw [map_sub, galois_ainfToBdRPlus, galois_algClosureToBdRPlus, hσπ, hσA]; ring
    obtain ⟨w, hw⟩ := (thetaBdR_eq_zero_iff_xi_dvd (aD p (tm x) - fD p π)).1 (by
      rw [map_sub, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, thetaBdR_algClosureToBdRPlus, hx, sub_self])
    have hw0 : thD p w ≠ 0 := by
      intro h0
      obtain ⟨w2, hw2⟩ := (thetaBdR_eq_zero_iff_xi_dvd w).1 h0
      obtain ⟨v, hv⟩ := σDp_xi (p := p) σ
      have h1 : xiBdRPlus p ^ 2 ∣ aD p (tm (σF σ x)) - aD p (tm x) := by
        rw [← hσu, hw, hw2, map_mul, map_mul, hv]
        exact dvd_sub ⟨v * (v * σDp σ w2), by ring⟩ ⟨w2, by ring⟩
      obtain ⟨V0, hV0⟩ := hD
      have h2 : xiBdRPlus p ^ 2 ∣ xiBdRPlus p := by
        have := dvd_mul_of_dvd_left h1 (V0 : BdRPlus p)
        rwa [hV0] at this
      have h3 : xiBdRPlus p ∣ 1 := (mul_dvd_mul_iff_left (xB_ne_zero (p := p))).1 (by rwa [mul_one, ← pow_two])
      exact (PadicHodge.G.D_unit _).1 (isUnit_of_dvd_one h3) thetaBdR_xi
    have hwu : IsUnit w := (PadicHodge.G.D_unit w).2 hw0
    exact ⟨hwu.unit⁻¹, by rw [hw, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
