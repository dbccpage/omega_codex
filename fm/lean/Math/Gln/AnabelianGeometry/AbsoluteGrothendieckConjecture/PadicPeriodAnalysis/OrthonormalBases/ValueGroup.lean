import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

noncomputable section

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

def monomialValueGroup (K' : Subfield L) {r : ℕ} (y : Fin r → L) : Set ℝ :=
  {t | ∃ c ∈ K', c ≠ 0 ∧ ∃ n : Fin r → ℤ, t = ‖c‖ * ∏ i, ‖y i‖ ^ n i}

theorem div_mem_monomialValueGroup {K' : Subfield L} {r : ℕ} {y : Fin r → L} (hy : ∀ i, y i ≠ 0)
    {s t : ℝ} (hs : s ∈ monomialValueGroup K' y) (ht : t ∈ monomialValueGroup K' y) : s / t ∈ monomialValueGroup K' y := by
  obtain ⟨c1, hc1, hc1', n1, rfl⟩ := hs
  obtain ⟨c2, hc2, hc2', n2, rfl⟩ := ht
  refine ⟨c1 / c2, K'.div_mem hc1 hc2, div_ne_zero hc1' hc2', n1 - n2, ?_⟩
  have hyn : ∀ i, ‖y i‖ ≠ 0 := fun i => norm_ne_zero_iff.mpr (hy i)
  rw [norm_div]
  have : ∏ i, ‖y i‖ ^ (n1 - n2) i = (∏ i, ‖y i‖ ^ n1 i) / ∏ i, ‖y i‖ ^ n2 i := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [Pi.sub_apply, zpow_sub₀ (hyn i)])
  rw [this]
  field_simp

theorem norm_eval_mem_monomialValueGroup {K' : Subfield L} {r : ℕ} {y : Fin r → L}
    (hmono : ∀ P : MvPolynomial (Fin r) L, (∀ I, P.coeff I ∈ K') →
      ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i))
    (P : MvPolynomial (Fin r) L) (hP : ∀ I, P.coeff I ∈ K') (hx : MvPolynomial.eval y P ≠ 0) :
    ‖MvPolynomial.eval y P‖ ∈ monomialValueGroup K' y := by
  classical
  set g : (Fin r →₀ ℕ) → ℝ := fun I => ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i) with hg
  have hfin : (Set.range g).Finite := by
    apply (Set.Finite.insert 0 (P.support.finite_toSet.image g)).subset
    rintro _ ⟨I, rfl⟩
    by_cases hI : I ∈ P.support
    · exact Or.inr ⟨I, hI, rfl⟩
    · left
      rw [MvPolynomial.notMem_support_iff] at hI
      simp [hg, hI]
  have hmem := Set.Nonempty.csSup_mem (Set.range_nonempty g) hfin
  obtain ⟨I, hI⟩ := hmem
  have hnorm := hmono P hP
  have hI' : g I = ‖MvPolynomial.eval y P‖ := by rw [hnorm, hI]; rfl
  have hc : P.coeff I ≠ 0 := by
    intro h0
    apply hx
    rw [← norm_eq_zero, ← hI']
    simp [hg, h0]
  refine ⟨P.coeff I, hP I, hc, fun i => (I i : ℤ), ?_⟩
  rw [← hI']
  simp only [hg, zpow_natCast]

theorem val_closure {K' : Subfield L} {r : ℕ} {y : Fin r → L} (hy : ∀ i, y i ≠ 0)
    (hmono : ∀ P : MvPolynomial (Fin r) L, (∀ I, P.coeff I ∈ K') →
      ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i))
    (x : L) (hxm : x ∈ Subfield.closure ((K' : Set L) ∪ Set.range y)) (hx : x ≠ 0) :
    ‖x‖ ∈ monomialValueGroup K' y := by
  classical
  set R : Subring L := (MvPolynomial.aeval y : MvPolynomial (Fin r) K' →ₐ[K'] L).range.toSubring
  have hR : Subring.closure ((K' : Set L) ∪ Set.range y) ≤ R := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨z, hz⟩, by simp; rfl⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  have hvalR : ∀ z ∈ R, z ≠ 0 → ‖z‖ ∈ monomialValueGroup K' y := by
    rintro z ⟨Q, rfl⟩ hz
    have e1 : (MvPolynomial.aeval y : MvPolynomial (Fin r) K' →ₐ[K'] L) Q =
        MvPolynomial.eval y (MvPolynomial.map K'.subtype Q) := by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl
    change (MvPolynomial.aeval y : MvPolynomial (Fin r) K' →ₐ[K'] L) Q ≠ 0 at hz
    change ‖(MvPolynomial.aeval y : MvPolynomial (Fin r) K' →ₐ[K'] L) Q‖ ∈ _
    rw [e1] at hz ⊢
    exact norm_eval_mem_monomialValueGroup hmono _ (fun I => by rw [MvPolynomial.coeff_map]; exact (Q.coeff I).2) hz
  obtain ⟨a, ha, b, hb, rfl⟩ := (Subfield.mem_closure_iff).mp hxm
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  rw [norm_div]
  exact div_mem_monomialValueGroup hy (hvalR a (hR ha) ha0) (hvalR b (hR hb) hb0)

theorem norm_eq_of_norm_sub_lt_norm {x z : L} (h : ‖x - z‖ < ‖x‖) : ‖z‖ = ‖x‖ := by
  have hne : ‖x‖ ≠ ‖-(x - z)‖ := by rw [norm_neg]; exact h.ne'
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [norm_neg, max_eq_left h.le] at this
  rw [← this]; congr 1; ring

theorem val_ph0 {K' Ph0 : Subfield L} {r : ℕ} {y : Fin r → L} (hy : ∀ i, y i ≠ 0)
    (hmono : ∀ P : MvPolynomial (Fin r) L, (∀ I, P.coeff I ∈ K') →
      ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i))
    (hdense : ∀ x ∈ Ph0, ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ Subfield.closure ((K' : Set L) ∪ Set.range y), ‖x - z‖ < ε)
    (x : L) (hx : x ∈ Ph0) (hx0 : x ≠ 0) : ‖x‖ ∈ monomialValueGroup K' y := by
  obtain ⟨z, hz, hxz⟩ := hdense x hx ‖x‖ (norm_pos_iff.mpr hx0)
  have hzx := norm_eq_of_norm_sub_lt_norm hxz
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hzx; exact hx0 (norm_eq_zero.mp hzx.symm)
  rw [← hzx]
  exact val_closure hy hmono z hz hz0

theorem normsDistinctModValueGroup_pow [CharZero L] {K' Ph0 : Subfield L} {r : ℕ} {y : Fin r → L} (p : ℕ)
    (hp : p.Prime) (hnp : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hyi : ∀ n : Fin r → ℤ, (∀ i, ‖y i‖ = 1 → n i = 0) →
      (∃ q : ℚ, ∏ i, ‖y i‖ ^ n i = (p : ℝ) ^ (q : ℝ)) → n = 0)
    (hval : ∀ x ∈ Ph0, x ≠ 0 → ‖x‖ ∈ monomialValueGroup K' y)
    (e : ℕ) (vp : L) (hvp0 : 0 < ‖vp‖) (hvp1 : ‖vp‖ < 1)
    (hK : ∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((e : ℤ) * k)) :
    normsDistinctModValueGroup Ph0 (fun i : Fin e => vp ^ (i : ℕ)) := by
  classical
  intro i j hij a ha heq
  simp only [norm_pow] at heq
  set t := ‖vp‖ with ht
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_mul] at heq
    exact (pow_pos hvp0 _).ne' heq
  obtain ⟨c, hc, hc0, n, hcn⟩ := hval a ha ha0
  obtain ⟨k, hk⟩ := hK c hc hc0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpK : (p : L) ∈ K' := natCast_mem K' p
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨k0, hk0⟩ := hK _ hpK hp0
  rw [hnp] at hk0
  have ht1 : t ≠ 1 := hvp1.ne
  have hlog : Real.log t * ((e : ℝ) * k0) = -Real.log p := by
    have := congrArg Real.log hk0
    rw [Real.log_inv, Real.log_zpow] at this
    push_cast at this
    linarith
  have hek0 : ((e : ℝ) * k0) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlog
    have : Real.log p > 0 := Real.log_pos hp1
    linarith
  set m : ℤ := (i : ℤ) - j - e * k with hm
  have hprod : ∏ i, ‖y i‖ ^ n i = t ^ m := by
    have h1 : t ^ (i : ℕ) = t ^ ((e : ℤ) * k) * (∏ i, ‖y i‖ ^ n i) * t ^ (j : ℕ) := by
      rw [heq, hcn, hk]
    have htz : t ≠ 0 := hvp0.ne'
    rw [hm, zpow_sub₀ htz, zpow_sub₀ htz, zpow_natCast, zpow_natCast, h1]
    field_simp
  have hrat : ∃ q : ℚ, ∏ i, ‖y i‖ ^ n i = (p : ℝ) ^ (q : ℝ) := by
    refine ⟨-(m : ℚ) / ((e : ℚ) * k0), ?_⟩
    rw [hprod, Real.rpow_def_of_pos (by linarith), ← Real.exp_log (zpow_pos hvp0 m),
      Real.log_zpow]
    congr 1
    have hlt : Real.log t = -Real.log p / ((e : ℝ) * k0) := by
      rw [eq_div_iff hek0]; linarith
    rw [hlt]
    push_cast
    field_simp
  set n' : Fin r → ℤ := fun i => if ‖y i‖ = 1 then 0 else n i with hn'
  have hprod' : ∏ i, ‖y i‖ ^ n' i = ∏ i, ‖y i‖ ^ n i := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases h1 : ‖y i‖ = 1
    · simp [hn', h1]
    · simp [hn', h1]
  have hn'0 := hyi n' (fun i h1 => by simp [hn', h1]) (by rw [hprod']; exact hrat)
  have hone : ∏ i, ‖y i‖ ^ n i = 1 := by
    rw [← hprod', hn'0]; simp
  rw [hprod] at hone
  have hm0 : m = 0 := by
    have := (zpow_right_inj₀ hvp0 ht1).mp (hone.trans (zpow_zero t).symm)
    exact this
  have hi := i.2
  have hj := j.2
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rw [hm] at hm0
  rcases lt_trichotomy k 0 with hk' | hk' | hk'
  · have : (e : ℤ) * k ≤ -(e : ℤ) := by nlinarith
    omega
  · subst hk'; simp at hm0; omega
  · have : (e : ℤ) ≤ (e : ℤ) * k := by nlinarith
    omega

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
