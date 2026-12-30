import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.RayLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerGrowthAlongRay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem main : AdelicBasicFactsHold → WhittakerRays.RayIndependentOfCharacter → RecurrencesAndSeparation.St_ext → ShintaniRecursionMirabolic → PieriSequenceVanishes → St_gH → St_gNz → St_gRay := by
  intro K hrc hext hW hZ hH hNz k _ _ _ _ u J c ϖ M' φ₀ h ψ t hUn hϖ hM hCl hK1 hT b hb hroot
  obtain ⟨hψ, -, -⟩ := id hCl
  obtain ⟨Cψ, hψb⟩ := hψ.bdd
  have hinv : IsInvariantRationalUnipotentFromRow (J + 1) ψ := fun γ g _ => hψ.inv γ g
  have hSw : ∀ (τ : ℂ) y l, NormalizedWhittakerSequence u c ϖ (τ • ψ) y l = τ * NormalizedWhittakerSequence u c ϖ ψ y l := fun τ y l => by
    unfold NormalizedWhittakerSequence
    rw [co_smul (K.co1 k (J + 1) c) ψ hψ.cont Cψ hψb τ 0, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hz : ∀ y, gv u y = 1 → ∀ l, ¬ (Antitone l ∧ 0 ≤ l) → NormalizedWhittakerSequence u c ϖ ψ y l = 0 := fun y hy =>
    (hW k u J c ϖ ψ y hUn hϖ hψ.cont hinv hK1.1 hy).1
  have hr : ∀ y, gv u y = 1 → ∀ l, Antitone l → 0 ≤ l → ∀ i ≤ J,
      ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), NormalizedWhittakerSequence u c ϖ ψ y (l + fun j => if j ∈ I then 1 else 0) =
        t i / nt u J i * NormalizedWhittakerSequence u c ϖ ψ y l := fun y hy l hl h0 i hi => by
    have := (hW k u J c ϖ ψ y hUn hϖ hψ.cont hinv hK1.1 hy).2 l hl h0 i hi
    rw [hT i hi, hSw] at this
    have hn := normalisingFactor_ne_zero_ray K u J i
    field_simp
    rw [this]; ring
  obtain ⟨y0, l0, hy0, hl0⟩ := hNz k u J c ϖ M' ψ hUn.1 hϖ hψ hK1
  have h00 : NormalizedWhittakerSequence u c ϖ ψ y0 0 ≠ 0 := fun h0 =>
    hl0 (hZ J (fun i => t i / nt u J i) (NormalizedWhittakerSequence u c ϖ ψ y0) (hz y0 hy0) (hr y0 hy0) h0 l0)
  have he0 : t 0 / nt u J 0 = 1 := by
    have := hr y0 hy0 0 (fun _ _ _ => le_rfl) le_rfl 0 (Nat.zero_le _)
    rw [Finset.powersetCard_zero, Finset.sum_singleton] at this
    have e : ((0 : Fin J → ℤ) + fun j => if j ∈ (∅ : Finset (Fin J)) then 1 else 0) = 0 := by
      funext j; simp
    rw [e] at this
    exact (mul_right_cancel₀ h00 (by rw [one_mul]; exact this)).symm
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp [he0] at hroot
    · exact hJ
  obtain ⟨P, hP⟩ := hH J (fun i => t i / nt u J i) b he0 hb hroot
  have hsq : ∀ y, RecurrencesAndSeparation.sq u c ϖ ψ y = fun i : ℕ => NormalizedWhittakerSequence u c ϖ ψ y (e1 J i) := fun y =>
    funext fun j => sq_eq K.mat hJ u c ϖ ψ y j
  refine (hrc k u c _ b hUn.1).mp (hext k u c _ ψ b ϖ P hb hϖ hCl (fixA K hJ u ψ hK1.1) (fun y hy j => ?_) ⟨y0, hy0, ?_⟩)
  · rw [hsq]; exact (hP _ (hz y hy) (hr y hy)).1 j
  · rw [hsq, (hP _ (hz y0 hy0) (hr y0 hy0)).2]
    exact mul_ne_zero (pow_ne_zero _ hb) h00

end GeneralLinearForms.Proofs₂.WhittakerGrowthAlongRay
