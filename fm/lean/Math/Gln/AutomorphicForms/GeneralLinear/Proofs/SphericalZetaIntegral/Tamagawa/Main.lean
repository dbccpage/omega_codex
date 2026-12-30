import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.Tamagawa.CosetSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.TamagawaSumProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sph_tr {ϖ : (kv v)ˣ} {a : Multiset ℂ} {W : GL (Fin n) (kv v) → ℂ} (h : Sph ϖ a W) (g : GL (Fin n) (kv v)) : Sph ϖ a fun x => W (g * x) :=
  ⟨fun x hx y => by beta_reduce; rw [← mul_assoc]; exact h.1 x hx _, fun i hi y => by beta_reduce; simp_rw [← mul_assoc]; exact h.2 i hi _⟩

theorem sph_sc (hcos : SymmetricFunctions.St_cos) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) {a : Multiset ℂ} {W : GL (Fin n) (kv v) → ℂ} (h : Sph ϖ a W) (r : ℂ) : Sph ϖ a fun x => r * W x :=
  ⟨fun x hx y => by beta_reduce; rw [h.1 x hx], fun i hi y => by
    beta_reduce
    have := mul_finsum_mem (f := fun h : GL (Fin n) (kv v) ⧸ KO v n => W (y * h.out)) r (s := MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (kv v)) : GL (Fin n) (kv v) ⧸ KO v n))
    rw [← this, h.2 i hi y]; ring⟩

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → LocalSphericalIntegrals.SphericalFunctionUniqueness → MatrixZetaIntegrals.TamagawaUnramifiedZeta → CompleteSymmetricPowerSeries → TamagawaSumSpherical := by
  intro kit _ htam hhsn k _ _ v N ϖ a W hU hcard hprod hS j g
  have hm := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.main kit.q1 kit.bas
  have hherm := GeneralLinearForms.Proofs₂.HermiteNormalFormCosets.main kit.q1 kit.bas kit.cmp kit.mat hm
  have hzon := GeneralLinearForms.Proofs₂.ZonalSphericalFunction.main kit.cmp kit.cos hm
  have hf := fin (n := N) kit.q1 kit.cmp kit.iwasawaStatement hm hherm hU (j : ℤ)
  have e0 : ∀ f : GL (Fin N) (kv v) → ℂ, ∑ᶠ x ∈ {x : GL (Fin N) (v.adicCompletion k) ⧸ KO v N | MatrixZetaIntegrals.Inv x.out ∧ SpinorDefinitions.od (GeneralLinearGroup.det x.out).val = j}, f x.out =
      ∑ x ∈ hf.toFinset, f x.out := fun f => finsum_mem_eq_finite_toFinset_sum _ hf
  have e1 := e0 fun x => W (g * x)
  refine e1.trans ?_
  set L : ℂ := hs (fun i => a.esymm i) N j * ((√(q v) : ℂ) ^ ((N : ℤ) - 1)) ^ j with hL
  have hLe : (√(q v) : ℂ) ^ (j * (N - 1)) * hZ a j = L := by
    have h2 : hZ a (j : ℤ) = hs (fun i => a.esymm i) N j := by simp [hZ, hcard]
    rw [h2, hL, mul_comm]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rcases j with _ | j
      · simp
      · rw [hs_zero]; simp
    · congr 1
      have : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast, ← pow_mul, mul_comm]
  rw [hLe]
  have A2 : ∀ g₀, W g₀ ≠ 0 → ∑ x ∈ hf.toFinset, W (g₀ * x.out) = L * W g₀ := by
    intro g₀ h0
    have := norm1 kit.q1 kit.cmp kit.iwasawaStatement hm hherm hzon htam hhsn hU a hcard hprod _ (sph_sc kit.cos hU (sph_tr hS g₀) (W g₀)⁻¹)
      (by rw [mul_one]; exact inv_mul_cancel₀ h0) j
    rw [← Finset.mul_sum] at this
    rw [← hL] at this
    field_simp at this
    rw [this, mul_comm]
  by_cases h0 : W g = 0
  · by_cases hW : ∃ g₀, W g₀ ≠ 0
    · obtain ⟨g₀, hg₀⟩ := hW
      have s1 := A2 g₀ hg₀
      have := norm1 kit.q1 kit.cmp kit.iwasawaStatement hm hherm hzon htam hhsn hU a hcard hprod _
        (sph_sc kit.cos hU (sph_sub kit.cos hU (sph_tr hS g₀) (sph_tr hS g)) (W g₀)⁻¹)
        (by simp only [Pi.sub_apply, mul_one, h0, sub_zero]; exact inv_mul_cancel₀ hg₀) j
      rw [← Finset.mul_sum, ← hL] at this
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, s1] at this
      rw [h0, mul_zero]
      field_simp at this
      linear_combination -this
    · push Not at hW
      simp [hW]
  · exact A2 g h0

end GeneralLinearForms.Proofs₂.TamagawaSumProof
