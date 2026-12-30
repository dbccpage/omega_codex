import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CyclotomicKernelAction
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent Finset
namespace ArtinGaloisProofs.CyclotomicDescentTrace
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma mem_chi {G' : Subgroup (Γ p)} {g : Γ p} (h : g ∈ Hof p G') : chi g = 1 := chi_of_mem h.2

lemma zetaRoot_succ_pow_prime_pow (z : Fl p) (k : ℕ) : zr z (k + 1) ^ p ^ k = zr z 1 := by
  unfold zr
  apply (iterateFrobeniusEquiv (Fl p) p 1).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_one, ← pow_mul, ← pow_succ]
  have := (iterateFrobeniusEquiv (Fl p) p (k + 1)).apply_symm_apply z
  rwa [iterateFrobeniusEquiv_def] at this

lemma alg_trace {z : Fl p} (hz : IsZeta z) (G' U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p)))
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ (S : Finset (Γ p)) (α ξ : Qp p), (ξ : ℂ_[p]) = (((zr z j).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ∧
      (∀ s ∈ S, s ∈ Hof p G') ∧
      (∀ (β : Type) [AddCommMonoid β] (f : Γ p → β), (∀ s ∈ Hof p G', ∀ u ∈ Hof p G', u ∈ U → f (s * u) = f s) →
        ∀ h ∈ Hof p G', ∑ s ∈ S, f (h * s) = ∑ s ∈ S, f s) ∧
      ‖α‖ ≤ 1 ∧ (∀ u ∈ Hof p G', u ∈ U → u α = α) ∧ ∑ s ∈ S, s α = (ξ - 1) ^ (p - 1) := by
  classical
  have hr : (((zr z j).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ j = 1 := (hz j).1
  obtain ⟨ξ, hξ, hξf⟩ := root_alg _ j hr
  have := PhiModuleTheory.T.CyclotomicFixedFieldTower.fidx U hU
  obtain ⟨S, h1, h2, h3⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.exists_transversal_sum_invariant (Hof p G') U
  obtain ⟨t, ⟨ht, -⟩, -⟩ := h2 1 (one_mem _)
  have hξ1 : ξ - 1 ≠ 0 := by
    intro h
    apply (hz j).2 0 hj
    rw [pow_zero, pow_one]
    change (((zr z j).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = 1
    rw [← hξ, sub_eq_zero.1 h, UniformSpace.Completion.coe_one]
  have hnξ : ‖ξ - 1‖ < 1 := by
    have := (tiltNorm_sub_lt_one_iff_untilt _ _).1 (norm_zetaRoot_sub_one_lt_one hz j)
    rw [map_one, OneMemClass.coe_one, ← hξ, ← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe] at this
    exact this
  have h2p : 2 ≤ p := hp.out.two_le
  set D := ‖(ξ - 1) ^ (p - 1)‖ with hD
  have D0 : 0 < D := by rw [hD, norm_pow]; exact pow_pos (norm_pos_iff.2 hξ1) _
  have D1 : D < 1 := by rw [hD, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnξ (by omega)
  set n := (S.erase t).card with hn
  set η : ℝ := D ^ (((n + 1 : ℕ) : ℝ)⁻¹) with hη
  have e0 : 0 ≤ η := Real.rpow_nonneg D0.le _
  have e1 : η < 1 := Real.rpow_lt_one D0.le D1 (by positivity)
  have e2 : η ^ (n + 1) = D := Real.rpow_inv_natCast_pow D0.le (Nat.succ_ne_zero _)
  obtain ⟨z0, ⟨z1, z2⟩, z3⟩ := PhiModuleTheory.T.AlmostSurjectiveTrace.dedekind_independence_norm
    (fun y : Qp p => ‖y‖ ≤ 1 ∧ ∀ g ∈ U, chi g = 1 → g y = y) (by simp)
    (fun a b ha hb => ⟨by rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1,
      fun g hg h => by rw [map_mul, ha.2 g hg h, hb.2 g hg h]⟩) (fun a ha => ha.1) S ht e0 (S.erase t)
    (fun r hr => by
      obtain ⟨r1, r2⟩ := mem_erase.1 hr
      obtain ⟨y, y1, y2⟩ := PhiModuleTheory.T.AlmostSurjectiveTrace.big U hU (s := r⁻¹ * t)
        (mem_chi (mul_mem (inv_mem (h1 r r2)) (h1 t ht)))
        (fun h => r1 ((h2 t (h1 t ht)).unique ⟨r2, h⟩ ⟨ht, by simp [one_mem]⟩)) e0 e1
      refine ⟨y, y1, y2.trans_eq ?_⟩
      rw [← norm_gal r, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left])
    (fun _ => 1) fun s hs a b => (b (mem_erase.2 ⟨a, hs⟩)).elim
  simp only [one_mul, norm_one, mul_one] at z3
  set β := ∑ s ∈ S, s z0 with hβ
  have hβD : D ≤ ‖β‖ := by
    rw [← e2, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg e0 _) e1.le).trans z3
  have hβ0 : β ≠ 0 := fun h => by rw [h, norm_zero] at hβD; linarith
  have hβf : ∀ h ∈ Hof p G', h β = β := fun h hh => by
    rw [hβ, map_sum]
    exact h3 (Qp p) (fun s => s z0) (fun s _ u hu hv => by
      rw [AlgEquiv.mul_apply, z2 u hv (mem_chi hu)]) h hh
  refine ⟨S, z0 * (ξ - 1) ^ (p - 1) / β, ξ, hξ, h1, h3, ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, div_le_one (norm_pos_iff.2 hβ0), ← hD]
    exact (mul_le_of_le_one_left D0.le z1).trans hβD
  · intro u hu hv
    rw [map_div₀, map_mul, map_pow, map_sub, map_one, z2 u hv (mem_chi hu), hξf u (mem_chi hu), hβf u hu]
  · rw [sum_congr rfl fun s hs => by
      rw [map_div₀, map_mul, map_pow, map_sub, map_one, hξf s (mem_chi (h1 s hs)), hβf s (h1 s hs)],
      ← sum_div, ← sum_mul, ← hβ]
    exact mul_div_cancel_left₀ _ hβ0

lemma exists_k {z : Fl p} (hz : IsZeta z) (L : ℕ) : ∃ k : ℕ, ‖(p : ℂ_[p])‖ ^ p ^ k ≤ nF (varpi z) ^ L := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_varpi_pos hz) L) (norm_p_lt (p := p))
  refine ⟨N, le_trans ?_ hN.le⟩
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt (p := p)).le (Nat.lt_pow_self hp.out.one_lt).le

lemma core {z : Fl p} (hz : IsZeta z) (G' U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (L : ℕ) :
    ∃ (S : Finset (Γ p)) (t : Fl p), (∀ s ∈ S, s ∈ Hof p G') ∧
      (∀ (β : Type) [AddCommMonoid β] (f : Γ p → β), (∀ s ∈ Hof p G', ∀ u ∈ Hof p G', u ∈ U → f (s * u) = f s) →
        ∀ h ∈ Hof p G', ∑ s ∈ S, f (h * s) = ∑ s ∈ S, f s) ∧
      (∀ u ∈ Hof p G', u ∈ U → varpi z ^ L ∣ σF u t - t) ∧
      varpi z ^ L ∣ ∑ s ∈ S, σF s t - varpi z := by
  classical
  obtain ⟨k, hk⟩ := exists_k hz L
  obtain ⟨S, α, ξ, hξ, h1, h3, hα1, hαf, hαs⟩ := alg_trace hz G' U hU (k + 1) (by omega)
  let a : PadicComplexIntegers₃ p := ⟨(α : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [UniformSpace.Completion.norm_coe]; exact hα1)⟩
  obtain ⟨x, hx⟩ := untilt_surj a
  have hσ : ∀ s : Γ p, ((σF s x).untilt : ℂ_[p]) = ((s α : Qp p) : ℂ_[p]) := fun s => by
    rw [untilt_σF, hx]; exact σC_coe s α
  refine ⟨S, x ^ p ^ k, h1, h3, ?_, ?_⟩
  · intro u hu hUu
    have e1 : (σF u x).untilt = x.untilt := by
      apply Subtype.ext; rw [hσ u, hαf u hu hUu, hx]
    have e2 : nF (σF u x - x) ≤ ‖(p : ℂ_[p])‖ :=
      (coeff0_iff' _ _).2 (by rw [e1, sub_self, norm_zero]; exact norm_nonneg _)
    rw [tilt_dvd_iff_nF_le, map_pow, ← sub_pow_char_pow, tiltNorm_pow₃, tiltNorm_pow₃]
    exact (pow_le_pow_left₀ (tiltNorm_nonneg₄ _) e2 _).trans hk
  · have hc : PreTilt.coeff 0 (∑ s ∈ S, σF s x) = PreTilt.coeff 0 ((zr z (k + 1) - 1) ^ (p - 1)) := by
      rw [map_sum, map_pow, map_sub, map_one]
      simp only [← PreTilt.mk_untilt_eq_coeff_zero]
      rw [← map_sum, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow]
      congr 1
      apply Subtype.ext
      have l1 : (((∑ s ∈ S, (σF s x).untilt : PadicComplexIntegers₃ p)) : ℂ_[p]) = ∑ s ∈ S, ((s α : Qp p) : ℂ_[p]) := by
        push_cast; exact sum_congr rfl fun s _ => hσ s
      have l2 : ∑ s ∈ S, ((s α : Qp p) : ℂ_[p]) = (((∑ s ∈ S, s α : Qp p)) : ℂ_[p]) :=
        (map_sum UniformSpace.Completion.coeRingHom (fun s => s α) S).symm
      have l3 : (((ξ - 1) ^ (p - 1) : Qp p) : ℂ_[p]) = ((ξ : ℂ_[p]) - 1) ^ (p - 1) := by
        show UniformSpace.Completion.coeRingHom ((ξ - 1) ^ (p - 1)) = _
        rw [map_pow, map_sub, map_one]; rfl
      rw [l1, l2, hαs, l3, hξ]
      push_cast; rfl
    have e2 : nF (∑ s ∈ S, σF s x - (zr z (k + 1) - 1) ^ (p - 1)) ≤ ‖(p : ℂ_[p])‖ := (coeff0_iff _ _).1 hc
    have e3 : ((zr z (k + 1) - 1) ^ (p - 1)) ^ p ^ k = varpi z := by
      rw [← pow_mul, mul_comm, pow_mul, sub_pow_char_pow, one_pow, zetaRoot_succ_pow_prime_pow, varpi_eq]
    have e4 : ∑ s ∈ S, σF s (x ^ p ^ k) - varpi z =
        (∑ s ∈ S, σF s x - (zr z (k + 1) - 1) ^ (p - 1)) ^ p ^ k := by
      rw [sub_pow_char_pow, sum_pow_char_pow, e3]
      exact congrArg (· - varpi z) (sum_congr rfl fun s _ => map_pow _ _ _)
    rw [e4, tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pow₃]
    exact (pow_le_pow_left₀ (tiltNorm_nonneg₄ _) e2 _).trans hk

end
end ArtinGaloisProofs.CyclotomicDescentTrace
