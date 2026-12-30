import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.SumOfSquares
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.CosetRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem arith (m : ℕ) (c A Q1 Q2 : ℝ) (hc : 0 < c) (hA : 0 < A) (hQ : A ^ 2 * Q1 = Q2)
    (hsum : (m : ℝ) * (c * A) ^ 2 ≤ Q2) : (m : ℝ) ≤ 1 / c ^ 2 * Q1 := by
  have h1 : ((m : ℝ) * c ^ 2) * A ^ 2 ≤ Q1 * A ^ 2 := by rw [← hQ] at hsum; nlinarith
  have h2 : (m : ℝ) * c ^ 2 ≤ Q1 := le_of_mul_le_mul_right h1 (by positivity)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; exact h2

theorem q_pos (x : LocalCorrespondence.LF) : (0 : ℝ) < x.q := by
  have : x.q ≠ 0 := fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem main (hc : EllipticIsCompactInduction) (hd : CliffordInducingTypeDimensionBound) : CompactInductionCount := by
  intro x n hn
  obtain ⟨c, C, hc0, hC0, hdb⟩ := hd x n hn
  refine ⟨1 / c ^ 2, by positivity, ?_⟩
  intro e ϖ z m τ ω hϖ hτ hiso
  have hL : ∀ i, ∃ L : Lam x n, ∃ ϖ' : x.Kˣ, ∃ ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ, ∃ β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x),
      RamanujanSelberg.Unif x.v ϖ' ∧ ψ₀ ≠ 1 ∧ Irreducible β.charpoly ∧ L.Has e ϖ' ψ₀ β ∧ IsCInd (τ i) L ∧
      ∃ a : (τ i).V, a ≠ 0 := by
    intro i
    obtain ⟨⟨he, ϖ', ψ₀, β, a, hϖ', hψ, hβ, ha, hiv⟩, -, -⟩ := hτ i
    obtain ⟨L, hLh, hLc⟩ := hc x n e ϖ' ψ₀ β (τ i) a hn he hϖ' hψ hβ ha hiv
    exact ⟨L, ϖ', ψ₀, β, hϖ', hψ, hβ, hLh, hLc, a, ha⟩
  choose L ϖ' ψ₀ β hϖ' hψ hβ hLh hLc a ha using hL
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp only [Nat.cast_zero]; have := q_pos x; positivity
  have he : 2 ≤ e := (hτ ⟨0, hm⟩).1.1
  have hfix : ∀ i (X : IntegralLocalMatrix x n) (u : x.G n), u ∈ IntegralPointsGL x n → InCongruenceSubgroup₂ ϖ e X u → (L i).ρ u = LinearMap.id :=
    fun i => has_fix he hϖ (hϖ' i) (hLh i)
  have descentField1 : ∀ i, (L i).ρ (RamanujanSelberg.blockScalarDiagonal n ϖ) = (z : ℂ) • LinearMap.id := fun i => by
    rw [rho_dia_eq_centralCharacter_smul_id (hLc i) (hτ i).2.1 ϖ (ha i), (hτ i).2.2]
  have hzp : ∀ i (j : ℤ), (L i).ρ (RamanujanSelberg.blockScalarDiagonal n (ϖ ^ j)) = ((z : ℂ) ^ j) • LinearMap.id :=
    fun i j => lam_zpow ϖ z (descentField1 i) j
  obtain ⟨S0, hS0c, hS0k, hcov⟩ := exists_coset_representatives_card_le (n := n) ϖ hϖ e
  let S : Finset {g : x.G n // g ∈ CenterMulIntegralPoints x n} := S0.subtype (· ∈ CenterMulIntegralPoints x n)
  have hsum := sum_sq_le (ι := Fin m) (Γ := {g : x.G n // g ∈ CenterMulIntegralPoints x n}) (V := fun i => (L i).V)
    (fun i g => (L i).ρ g.1) (fun i => (L i).nontriv)
    (fun g h => ⟨⟨g.1 * h.1, mul_mem_centreCompact_of_mem g.2 h.2⟩, fun i => by
      show (L i).ρ (g.1 * h.1) = _; rw [(L i).mul g.1 g.2 h.1 h.2]; rfl⟩)
    ⟨⟨1, one_mem_centreCompact⟩, fun i => (L i).one⟩
    (fun i S hS => (L i).irr S (fun g hg a ha => hS ⟨g, hg⟩ a ha))
    (fun i j hij T hT => by
      by_contra hT0
      have hb := schur_bij (fun g : {g : x.G n // g ∈ CenterMulIntegralPoints x n} => (L i).ρ g.1)
        (fun g : {g : x.G n // g ∈ CenterMulIntegralPoints x n} => (L j).ρ g.1)
        (fun S hS => (L i).irr S (fun g hg a ha => hS ⟨g, hg⟩ a ha))
        (fun S hS => (L j).irr S (fun g hg a ha => hS ⟨g, hg⟩ a ha)) T hT hT0
      exact hij (hiso i j (iso_of_lam (hLc i) (hLc j) (LinearEquiv.ofBijective T hb)
        (fun g hg a => hT ⟨g, hg⟩ a))))
    S (fun g => by
      obtain ⟨z', k, hk, hg⟩ := g.2
      obtain ⟨j, w, hw, hz'⟩ := val_decomp ϖ hϖ z'
      have hk' : RamanujanSelberg.blockScalarDiagonal n w * k ∈ IntegralPointsGL x n := mul_mem_maximalCompact (scalarMatrix_mem_maximalCompact w hw) hk
      obtain ⟨s, hsS, X, hX⟩ := hcov _ hk'
      have hs : s ∈ IntegralPointsGL x n := hS0k s hsS
      have hu : s⁻¹ * (RamanujanSelberg.blockScalarDiagonal n w * k) ∈ IntegralPointsGL x n := mul_mem_maximalCompact (inv_mem_maximalCompact hs) hk'
      have hge : g.1 = RamanujanSelberg.blockScalarDiagonal n (ϖ ^ j) * (s * (s⁻¹ * (RamanujanSelberg.blockScalarDiagonal n w * k))) := by
        rw [hg, hz', centralElement_mul₂, mul_inv_cancel_left, mul_assoc]
      refine ⟨⟨s, mem_centreCompact_of_mem_maximalCompact hs⟩, by simp [S, hsS], (z : ℂ) ^ j, fun i => ?_⟩
      show (L i).ρ g.1 = _
      rw [hge, (L i).mul _ (scalarMatrix_mem_centreCompact _) _ (mul_mem_centreCompact_of_mem (mem_centreCompact_of_mem_maximalCompact hs) (mem_centreCompact_of_mem_maximalCompact hu)), (L i).mul _ (mem_centreCompact_of_mem_maximalCompact hs) _ (mem_centreCompact_of_mem_maximalCompact hu),
        hfix i X _ hu hX, hzp]
      ext v; simp)
  have hScard : S.card ≤ x.q ^ (e * (n * n)) := by
    rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans hS0c
  have hqp := q_pos x
  set A : ℝ := (x.q : ℝ) ^ ((e * n * (n - 1) / 2 : ℝ)) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos hqp _
  have hdim : ∀ i, c * A ≤ (Module.finrank ℂ (L i).V : ℝ) := fun i =>
    (hdb e (ϖ' i) (ψ₀ i) (β i) (L i) he (hϖ' i) (hψ i) (hβ i) (hLh i)).1
  apply arith m c A _ ((x.q ^ (e * (n * n)) : ℕ) : ℝ) hc0 hA
  · rw [hAdef, ← Real.rpow_natCast (x.q : ℝ) (e * n), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hqp.le,
      ← Real.rpow_add hqp, Nat.cast_pow, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  · have h1 : ∑ _i : Fin m, (c * A) ^ 2 ≤ ∑ i : Fin m, (Module.finrank ℂ (L i).V : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hdim i) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : ((∑ i : Fin m, Module.finrank ℂ (L i).V ^ 2 : ℕ) : ℝ) ≤ ((x.q ^ (e * (n * n)) : ℕ) : ℝ) := by
      exact_mod_cast hsum.trans hScard
    push_cast at h2 ⊢
    exact h2

end ArtinGaloisProofs.a5_e1f
