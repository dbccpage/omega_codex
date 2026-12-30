import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_mul₄ blockDiag_one₃ exists_blockDiag_mul_unipotent_eq)

section
variable {R : Type} [CommRing R] {i l : ℕ}
theorem par_of (γ : GL (Fin (i + l)) R) (h0 : ∀ r s, γ.val (Fin.natAdd i r) (Fin.castAdd l s) = 0) :
    ∃ (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R), γ = uni u * bl a d := by
  set N := reindex finSumFinEquiv.symm finSumFinEquiv.symm γ.val with hN
  have e0 : N = fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ 0 N.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks N]
    congr 1
    ext r s
    simpa [hN, toBlocks₂₁] using h0 r s
  have hd : IsUnit N.det := by
    rw [hN, det_reindex_self]; exact (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit
  rw [e0, det_fromBlocks_zero₂₁] at hd
  have hA := isUnit_of_mul_isUnit_left hd
  have hD := isUnit_of_mul_isUnit_right hd
  obtain ⟨a, ha⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hA
  obtain ⟨d, hd'⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hD
  refine ⟨mu (N.toBlocks₁₂ * d.inv), a, d, ?_⟩
  apply Units.ext
  rw [parabolic_val_eq_fromBlocks, um_mu_cancel, Matrix.mul_assoc, d.inv_val, Matrix.mul_one, ha, hd', ← e0, hN]
  ext r s; simp

theorem par_tri (y : GL (Fin (i + l)) R) (hy : Uni y) (t : Fin (i + l) → Rˣ) :
    ∃ (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R), y * dg t = uni u * bl a d := by
  apply par_of
  intro r s
  have : (y * dg t).val = y.val * diagonal fun j => (t j : R) := rfl
  rw [this, mul_diagonal, hy _ _ (by simp [Fin.le_def]; omega), if_neg (by simp [Fin.ext_iff]; omega), zero_mul]
end

section
variable {H : Type} [Group H] (K : Subgroup H)
theorem orb_perm (t c : H) (hc : c ∈ K) (F : H ⧸ K → ℂ) :
    ∑ᶠ h ∈ MulAction.orbit K (t : H ⧸ K), F (c • h) = ∑ᶠ h ∈ MulAction.orbit K (t : H ⧸ K), F h := by
  refine finsum_mem_eq_of_bijOn (c • ·) ⟨?_, (MulAction.injective c).injOn, ?_⟩ fun _ _ => rfl
  · rintro _ ⟨κ, rfl⟩
    exact ⟨⟨c, hc⟩ * κ, mul_smul _ _ _⟩
  · rintro _ ⟨κ, rfl⟩
    refine ⟨c⁻¹ • (κ • (t : H ⧸ K)), ⟨⟨c⁻¹, inv_mem hc⟩ * κ, mul_smul _ _ _⟩, ?_⟩
    simp
theorem out_smul (c : H) (h : H ⧸ K) : ∃ κ ∈ K, (c • h).out = c * h.out * κ := by
  refine ⟨(c * h.out)⁻¹ * (c • h).out, ?_, by group⟩
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  conv_rhs => rw [← QuotientGroup.out_eq' h]
  rfl
theorem orb_rep (t : H) (h : H ⧸ K) (hh : h ∈ MulAction.orbit K (t : H ⧸ K)) :
    ∃ κ ∈ K, ∃ κ' ∈ K, h.out = κ * t * κ' := by
  obtain ⟨⟨κ, hκ⟩, rfl⟩ := hh
  refine ⟨κ, hκ, (κ * t)⁻¹ * ((⟨κ, hκ⟩ : K) • (t : H ⧸ K)).out, ?_, by group⟩
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  exact (MulAction.Quotient.smul_mk K κ t).symm
end

theorem esymm_cons (z : ℂ) (b : Multiset ℂ) (q : ℕ) : (z ::ₘ b).esymm (q + 1) = b.esymm (q + 1) + z * b.esymm q := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]
theorem esymm_big (b : Multiset ℂ) {q : ℕ} (h : b.card < q) : b.esymm q = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty q h]
theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]
theorem esymm_add (a b : Multiset ℂ) : ∀ j, (a + b).esymm j = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, a.esymm p.1 * b.esymm p.2 := by
  induction a using Multiset.induction_on with
  | empty =>
    intro j
    rw [zero_add, Finset.sum_eq_single (0, j)]
    · simp [esymm_zero']
    · rintro ⟨p1, p2⟩ hp hne
      have : 0 < p1 := by
        rcases Nat.eq_zero_or_pos p1 with h | h
        · subst h; simp at hp; subst hp; exact absurd rfl hne
        · exact h
      rw [esymm_big _ (by simpa using this), zero_mul]
    · intro h; simp at h
  | cons z a ih =>
    intro j
    cases j with
    | zero => simp [esymm_zero']
    | succ j =>
      rw [Multiset.cons_add, esymm_cons, ih, ih, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      simp only [esymm_zero', esymm_cons]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
theorem esymm_ad (a b : Multiset ℂ) (i l j : ℕ) (ha : a.card = i) (hb : b.card = l) :
    (a + b).esymm j = ∑ p ∈ ad i l j, a.esymm p.1 * b.esymm p.2 := by
  rw [esymm_add]
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [ad, Finset.mem_filter] at hp
    simpa using hp.2
  · intro p hp hn
    simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 < i + 1
    · by_cases h2 : p.2 < l + 1
      · exact absurd hp (hn ⟨h1, h2⟩)
      · rw [esymm_big b (by omega), mul_zero]
    · rw [esymm_big a (by omega), zero_mul]
theorem esymm_sc (b : Multiset ℂ) (c : ℂ) (j : ℕ) : (b.map (· * c)).esymm j = c ^ j * b.esymm j := by
  have := Multiset.pow_smul_esymm c j b
  simp only [smul_eq_mul] at this
  rw [this]
  congr 1
  exact Multiset.map_congr rfl fun x _ => mul_comm _ _

end GeneralLinearForms.Proofs₂.SectionSatakeParameters
