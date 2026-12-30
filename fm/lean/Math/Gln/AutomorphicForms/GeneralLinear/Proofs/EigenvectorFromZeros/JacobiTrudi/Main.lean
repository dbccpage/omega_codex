import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.JacobiTrudi.OperatorNorm

open Finset Matrix
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiExpansion

theorem core (hP : EigenvectorFromZeros.JacobiTrudiPieriRule) (hG : EigenvectorFromZeros.RecurrentVectorSequenceGrowth) (J : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Y : Type)
    (T : ℕ → Module.End ℂ V) (s : V →ₗ[ℂ] (Y → (Fin J → ℤ) → ℂ)) (ρ₀ ρ : ℝ) (h0 : 0 ≤ ρ₀) (hρ : ρ₀ < ρ) (hT0 : T 0 = 1)
    (hcom : ∀ i j, Commute (T i) (T j)) (hz' : ∀ ψ y μ, ¬ (Antitone μ ∧ 0 ≤ μ) → s ψ y μ = 0)
    (hr : ∀ ψ y μ i, Antitone μ → 0 ≤ μ → i ≤ J → s (T i ψ) y μ = ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), s ψ y (μ + fun j => if j ∈ I then 1 else 0))
    (hroot : ∀ ψ ≠ 0, ∀ τ : ℕ → ℂ, (∀ i ≤ J, T i ψ = τ i • ψ) → ∀ b : ℂ, ∑ i ∈ Finset.range (J + 1), (-1) ^ i * τ i * b ^ (J - i) = 0 → ‖b‖ ≤ ρ₀)
    {R : Type} [CommRing R] (ι : R →+* Module.End ℂ V) (t : ℕ → R) (ht : ∀ i, ι (t i) = T i) (ht0 : t 0 = 1) :
    ∃ (N : ℕ) (e : Fin N → V), ∀ φ : V, ∃ (cf : (Fin J → ℤ) → Fin N → ℂ) (C : ℝ), (∀ μ r, 0 ≤ μ → ‖cf μ r‖ ≤ C * ρ ^ (∑ i, μ i)) ∧
      ∀ y μ, Antitone μ → 0 ≤ μ → s φ y μ = ∑ r, cf μ r * s (e r) y 0 := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt h0 hρ
  obtain ⟨K, hK⟩ := exists_operatorNorm_hz_le_mul_zpow hG T ρ₀ ρ h0 hρ hT0 hcom hroot ι t ht ht0
  have hbd := Sd_bd (J := J) (fun r : R => EndomorphismMatrixNorm (ι r)) (by simp [endNorm_zero]) (fun _ => operatorNorm_nonneg _)
    (fun x y => by simp only [map_add]; exact endNorm_add_le _ _) (fun x => by simp only [map_neg]; exact endNorm_neg _)
    (fun x y => by simp only [map_mul]; exact endNorm_mul_le _ _) t K ρ hρ0 hK
  have hPP : ∀ μ i, 0 ≤ μ → i ≤ J → ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), ι (JacobiTrudiDet t (μ + ind I)) = ι (JacobiTrudiDet t μ) * T i := by
    intro μ i hμ hi
    have := hP J R t (hz t J) ht0 (fun n hn => hz_eq_zero_of_neg t n hn) (completeSymm_zero t) (alternating_sum_mul_hz_eq_zero t ht0) μ hμ i hi
    have h2 : ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), JacobiTrudiDet t (μ + ind I) = t i * JacobiTrudiDet t μ := this
    rw [← map_sum, h2, mul_comm, map_mul, ht]
  have hU := fun y => uniq T s (fun ν => ι (JacobiTrudiDet t ν)) hz' hr (by simp only [Sd_zero, map_one])
    (fun μ I ha hn => by simp only [Sd_van t μ I ha hn, map_zero]) hPP y
  refine ⟨_, Module.finBasis ℂ V, fun φ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := coord_bd φ
  refine ⟨fun μ r => (Module.finBasis ℂ V).repr (ι (JacobiTrudiDet t μ) φ) r, C * (J.factorial * (EndomorphismMatrixNorm (ι 1) * K ^ J)), fun μ r _ => ?_, fun y μ ha hμ => ?_⟩
  · calc _ ≤ C * EndomorphismMatrixNorm (ι (JacobiTrudiDet t μ)) := hC _ r
      _ ≤ C * ((J.factorial * (EndomorphismMatrixNorm (ι 1) * K ^ J)) * ρ ^ ∑ i, μ i) := mul_le_mul_of_nonneg_left (hbd μ) hC0
      _ = _ := by ring
  · rw [hU y ((ms μ).toNat + 1) μ ha hμ (by have := ms_nonneg_of_nonneg hμ; omega) φ]
    conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr (ι (JacobiTrudiDet t μ) φ)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem main : EigenvectorFromZeros.JacobiTrudiPieriRule → EigenvectorFromZeros.RecurrentVectorSequenceGrowth → EigenvectorFromZeros.CommutingOperatorsPieriGrowth := by
  intro hP hG J V _ _ _ Y T s ρ₀ ρ h0 hρ hT0 hcom hz' hr hroot
  letI : CommRing (Algebra.adjoin ℂ (Set.range T)) := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcom i j)
  exact core hP hG J V Y T s ρ₀ ρ h0 hρ hT0 hcom hz' hr hroot (R := Algebra.adjoin ℂ (Set.range T))
    (Algebra.adjoin ℂ (Set.range T)).val.toRingHom (fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) (fun i => rfl) (Subtype.ext hT0)

end GeneralLinearForms.Proofs₂.JacobiTrudiExpansion
