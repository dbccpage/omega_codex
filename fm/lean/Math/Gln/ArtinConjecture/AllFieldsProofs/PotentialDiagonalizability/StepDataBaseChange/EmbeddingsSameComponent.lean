import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.ComponentMap
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.ProductXi
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_exists_pow_eq_one_not_dvd_of_pow_p_pow_eq {K : PadicCoeffField p} (ζ : K) (h0 : (ζ : Qp p) ≠ 0) {m : ℕ} (hm : 0 < m)
    (hpow : (ζ : Qp p) ^ p ^ m = ζ) : ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1 := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp.one_lt
  refine ⟨p ^ m - 1, by omega, ?_, ?_⟩
  · intro hd
    have h2 : p ∣ p ^ m := dvd_pow_self p hm.ne'
    have h3 : p ∣ p ^ m - (p ^ m - 1) := Nat.dvd_sub h2 hd
    have h4 : p ^ m - (p ^ m - 1) = 1 := by omega
    rw [h4] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  · apply Subtype.ext
    have e1 : (ζ : Qp p) ^ (p ^ m - 1) * (ζ : Qp p) = 1 * (ζ : Qp p) := by
      rw [← pow_succ, Nat.sub_add_cancel h1.le, one_mul]; exact hpow
    have e2 := mul_right_cancel₀ h0 e1
    exact_mod_cast e2

theorem j_back (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (τ τ' : SgK B.𝒦 E)
    (h : ∀ ζ : B.𝒦, (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → τ ζ = τ' ζ) : X.j τ = X.j τ' := by
  obtain ⟨σ, hσ⟩ := lies_ex τ
  obtain ⟨σ', hσ'⟩ := lies_ex τ'
  rw [j_eq_K X σ τ hσ, j_eq_K X σ' τ' hσ']
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, hbK, hb1, hab⟩ := hE.res a
  obtain ⟨c, hc1, hbc⟩ := ArtinAllFieldsProofs.SpecialFibreStepConstruction.surj_τ B hE τ hbK hb1
  obtain ⟨c0, hc0K, hc01, ⟨m, hm, hpow⟩, hcc0⟩ := ArtinAllFieldsProofs.SpecialFibreStepConstruction.teich_digit B c.2 hc1
  let ζ : B.𝒦 := ⟨c0, hc0K⟩
  have hζ : τ ζ = τ' ζ := by
    by_cases h0 : c0 = 0
    · have e0 : ζ = 0 := Subtype.ext h0
      rw [e0, map_zero, map_zero]
    · exact h ζ (teichmuller_exists_pow_eq_one_not_dvd_of_pow_p_pow_eq ζ h0 hm hpow)
  have hsmall : ‖(a : Qp p) - ((τ ζ : E) : Qp p)‖ < 1 := by
    have e : (a : Qp p) - ((τ ζ : E) : Qp p) = ((a : Qp p) - b) +
        ((b - ((τ c : E) : Qp p)) + (((τ c : E) : Qp p) - ((τ ζ : E) : Qp p))) := by ring
    have h3 : ‖((τ c : E) : Qp p) - ((τ ζ : E) : Qp p)‖ < 1 := by
      rw [ArtinAllFieldsProofs.SpecialFibreStepConstruction.norm_τ_sub]; exact lt_of_le_of_lt hcc0 B.unif.2.2.1
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hab ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hbc h3)))
  let a' : OE E := ⟨((τ ζ : E) : Qp p), (τ ζ).2, by rw [ArtinAllFieldsProofs.SpecialFibreStepConstruction.norm_τ]; exact hc01⟩
  let a'' : OE E := ⟨((τ' ζ : E) : Qp p), (τ' ζ).2, by rw [ArtinAllFieldsProofs.SpecialFibreStepConstruction.norm_τ]; exact hc01⟩
  have haa : a' = a'' := Subtype.ext (by simp only [a', a'', hζ])
  have j1 : ∀ s : Sg E, jS s a = jS s a' := fun s => by
    rw [← sub_eq_zero, ← map_sub]; exact J_small _ (by simpa [a'] using hsmall)
  have j2 : jS σ a' = jS σ' a'' := by
    have e1 : thS σ (algebraMap _ (IntegersTensorAinf E) a') = ((ζ : Qp p) : ℂ_[p]) := by
      rw [thetaEmbedding_algebraMap]; exact congrArg (fun y : Qp p => (y : ℂ_[p])) (hσ ζ)
    have e2 : thS σ' (algebraMap _ (IntegersTensorAinf E) a'') = ((ζ : Qp p) : ℂ_[p]) := by
      rw [thetaEmbedding_algebraMap]; exact congrArg (fun y : Qp p => (y : ℂ_[p])) (hσ' ζ)
    show residueDatum (thO σ (algebraMap _ _ a')) = residueDatum (thO σ' (algebraMap _ _ a''))
    exact congrArg residueDatum (Subtype.ext (e1.trans e2.symm))
  rw [j1 σ, j2, ← haa]
  exact (j1 σ').symm

end ArtinAllFieldsProofs.EmbeddingComponentSubfield
