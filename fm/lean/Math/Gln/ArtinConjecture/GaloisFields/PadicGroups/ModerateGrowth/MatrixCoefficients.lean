import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.CocharacterBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
noncomputable section
namespace ArtinGaloisProofs.WhittakerGrowthBound
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

theorem matrixCoefficient_moderate_growth_GL {V W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W'] [Module ℂ W']
    (σ : Representation ℂ (GL (Fin n) (Fv F v)) V) (τ : Representation ℂ (GL (Fin n) (Fv F v)) W')
    (hs : Smooth σ) (ha : Admis σ) (ht : Smooth τ) (B : V →ₗ[ℂ] W' →ₗ[ℂ] ℂ)
    (hB : ∀ g a b, B (σ g a) (τ g b) = B a b) (hn : 0 < n) (a : V) (b : W') :
    ∃ (C : ℝ) (N : ℕ), ∀ (g : GL (Fin n) (Fv F v)) (R : ℝ), (∀ i j, ‖g.val i j‖ ≤ R) →
      (∀ i j, ‖(g⁻¹).val i j‖ ≤ R) → ‖B (σ g a) b‖ ≤ C * R ^ N := by
  obtain ⟨m1, hm1, ha1⟩ := (glD v (Fin n)).exists_mem_fixedVectors_congruence hs a
  obtain ⟨m2, hm2, hb2⟩ := (glD v (Fin n)).exists_mem_fixedVectors_congruence ht b
  have hm : 0 < m1 + m2 := by omega
  have ham : a ∈ fx σ (PrincipalCongruenceSubgroupGL v (Fin n) (m1 + m2)) := (glD v (Fin n)).fixedVectors_congruence_mono (Nat.le_add_right m1 m2) ha1
  have hbm : b ∈ fx τ (PrincipalCongruenceSubgroupGL v (Fin n) (m1 + m2)) := (glD v (Fin n)).fixedVectors_congruence_mono (Nat.le_add_left m2 m1) hb2
  set FA := (fun k => σ k a) '' (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) with hFA
  set FB := (fun k => τ k b) '' (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) with hFB
  have fA : FA.Finite := orb_fin hs (glD v (Fin n)).K_cpt a
  have fB : FB.Finite := orb_fin ht (glD v (Fin n)).K_cpt b
  have hc : ∀ p : FA × FB, ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ ν, Antitone ν →
      ‖B (σ (tμ n v ν) p.1.1) p.2.1‖ ≤ C * M ^ hh hn ν := fun p => by
    obtain ⟨k, hk, ek⟩ := p.1.2
    obtain ⟨k', hk', ek'⟩ := p.2.2
    have hz : p.2.1 ∈ fx τ (PrincipalCongruenceSubgroupGL v (Fin n) (m1 + m2)) := by
      rw [← ek']; exact (glD v (Fin n)).compact_apply_mem_fixed (show k' ∈ (glD v (Fin n)).K from hk') hbm
    have hx : p.1.1 ∈ fx σ (PrincipalCongruenceSubgroupGL v (Fin n) (m1 + m2)) := by
      rw [← ek]; exact (glD v (Fin n)).compact_apply_mem_fixed (show k ∈ (glD v (Fin n)).K from hk) ham
    exact core σ hs ha hn hm (B.flip p.2.1) (fun u hu _ ξ => by
      simp only [LinearMap.flip_apply]
      conv_lhs => rw [← hz u hu]
      exact hB u ξ p.2.1) p.1.1 hx
  have := fA.to_subtype
  have := fB.to_subtype
  have : Fintype FA := Fintype.ofFinite _
  have : Fintype FB := Fintype.ofFinite _
  choose C M C0 M1 hCM using hc
  set C' := ∑ p, C p with hC'd
  set M' := 1 + ∑ p, M p with hM'd
  have C'0 : 0 ≤ C' := Finset.sum_nonneg fun p _ => C0 p
  have hC' : ∀ p, C p ≤ C' := fun p => Finset.single_le_sum (fun q _ => C0 q) (Finset.mem_univ p)
  have hMs : 0 ≤ ∑ p, M p := Finset.sum_nonneg fun p _ => zero_le_one.trans (M1 p)
  have hM' : ∀ p, M p ≤ M' := fun p => by
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => zero_le_one.trans (M1 q)) (Finset.mem_univ p)
    linarith
  have M'1 : 1 ≤ M' := by linarith
  refine ⟨C', ⌈Real.logb (qv v) M'⌉₊ + ⌈Real.logb (qv v) (M' ^ 3)⌉₊, fun g R hg hg' => ?_⟩
  have R0 : 0 ≤ R := le_trans (norm_nonneg _) (hg ⟨0, hn⟩ ⟨0, hn⟩)
  obtain ⟨k, hk, t, k', hk', eg⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  obtain ⟨ν, k0, hk0, et⟩ := exists_diagonal_eq_uniformizerPow_mul_integral t
  set s := Tuple.sort (fun i => -ν i)
  have hanti : Antitone (ν ∘ s) := fun x y h => by
    have := Tuple.monotone_sort (fun i => -ν i) h
    simp only [Function.comp] at this ⊢; linarith
  have hP : permGL (Fv F v) s ∈ IntegralGLSubgroup v (Fin n) := permGL_mem s
  have ec := perm_conj (v := v) s ν
  set κ := k * permGL (Fv F v) s with hκd
  set κ' := (permGL (Fv F v) s)⁻¹ * k0 * k' with hκ'd
  have hκ : κ ∈ IntegralGLSubgroup v (Fin n) := mul_mem hk hP
  have hκ' : κ' ∈ IntegralGLSubgroup v (Fin n) := mul_mem (mul_mem (inv_mem hP) hk0) hk'
  have eg' : g = κ * tμ n v (ν ∘ s) * κ' := by
    rw [← ec, eg, et, hκd, hκ'd]; group
  have e2 : σ κ⁻¹ (σ g a) = σ (tμ n v (ν ∘ s)) (σ κ' a) := by
    rw [eg']; simp only [map_mul, Module.End.mul_apply, pi_inv]
  have e1 : B (σ g a) b = B (σ (tμ n v (ν ∘ s)) (σ κ' a)) (τ κ⁻¹ b) := by
    rw [← e2, hB]
  have ht1 : ∀ i, ‖(tμ n v (ν ∘ s)).val i i‖ ≤ R := fun i => by
    have e3 : tμ n v (ν ∘ s) = κ⁻¹ * g * κ'⁻¹ := by rw [eg']; group
    rw [e3]; exact ent_le (inv_mem hκ) (inv_mem hκ') R0 hg i i
  have ht2 : ∀ i, ‖((tμ n v (ν ∘ s))⁻¹).val i i‖ ≤ R := fun i => by
    have e3 : (tμ n v (ν ∘ s))⁻¹ = κ' * g⁻¹ * κ := by rw [eg']; group
    rw [e3]; exact ent_le hκ' hκ R0 hg' i i
  let p : FA × FB := (⟨σ κ' a, κ', hκ', rfl⟩, ⟨τ κ⁻¹ b, κ⁻¹, inv_mem hκ, rfl⟩)
  have hp := hCM p (ν ∘ s) hanti
  rw [e1]
  calc ‖B (σ (tμ n v (ν ∘ s)) (σ κ' a)) (τ κ⁻¹ b)‖ ≤ C p * M p ^ hh hn (ν ∘ s) := hp
    _ ≤ C' * M' ^ hh hn (ν ∘ s) :=
      mul_le_mul (hC' p) (pow_le_pow_left₀ (by linarith [M1 p]) (hM' p) _)
        (pow_nonneg (by linarith [M1 p]) _) C'0
    _ ≤ _ := mul_pow_hh_le hn (one_lt_residueCard₇ v) M'1 C'0 _ (nu_le ht1 ht2 _) (nu_le ht1 ht2 _)

end ArtinGaloisProofs.WhittakerGrowthBound
