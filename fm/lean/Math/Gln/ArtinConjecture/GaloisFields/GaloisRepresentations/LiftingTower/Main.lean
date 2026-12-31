import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.InductionInvariant

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.DeformationLinkStatements ArtinGaloisProofs.LiftingTowerInduction

noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem n_b61_holds : N_b61 := by
  intro ha hb p hfp δ s T T' Fs F₀ V E r D x₀ x₁ ρl j h7 hpT hT hFs hk hok fd hP hl hu hfam hj
  intro 𝔞 J
  have hF₀ : FiniteDimensional ℚ F₀ := hok.tr.1
  have hjac : Ring.jacobson D.R = IsLocalRing.maximalIdeal D.R := IsLocalRing.ringJacobson_eq_maximalIdeal D.R
  have hloc : ∀ P ∈ V, IsHom (loc (kF δ F₀) P) (ρl P) ∧ LocalLiftingRing.Cont (loc (kF δ F₀) P) (Ring.jacobson D.R) (ρl P) :=
    hfam.hom
  let M : Ideal D.R := IsLocalRing.maximalIdeal D.R
  have main : ∀ i : ℕ, ∃ (m : ℕ) (t : ℕ → Fld) (r' : Rep p (D.R ⧸ (J ⊔ M ^ i * 𝔞))),
      Data.Tower p T T' Fs F₀ m t ∧ Ok δ s (t m) ∧ F₀ ≤ t m ∧
        Inv δ s F₀ (t m) V ρl x₀ x₁ r (J ⊔ M ^ i * 𝔞) r' := by
    intro i
    induction i with
    | zero =>
      obtain ⟨r', hr'⟩ := inv_base fd hl hu hfam (J ⊔ M ^ 0 * 𝔞) (by
        rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul, sup_eq_right.2 (inf_le_left : J ≤ 𝔞)])
      exact ⟨0, fun _ => F₀, r', ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, hok, le_rfl, hr'⟩
    | succ i ih =>
      obtain ⟨m, t, r', htow, hok', hle, hinv⟩ := ih
      obtain ⟨m₂, t₂, r₂, htow₂, hok₂, hle₂, hinv₂⟩ := inv_step ha hb (T' := T') h7 hpT hT hFs hk fd hF₀ hok' hle hP
        hloc _ (J ⊔ M ^ (i + 1) * 𝔞)
        (sup_le_sup_left (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ i))) J)
        (sup_le inf_le_left Ideal.mul_le_right)
        (by
          rw [hjac, Ideal.mul_sup, pow_succ', mul_assoc]
          exact sup_le_sup Ideal.mul_le_right le_rfl)
        r' hinv
      let u : ℕ → Fld := fun k => if k ≤ m then t k else t₂ (k - m)
      have hu2 : ∀ k, u (m + k) = t₂ k := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [u, htow₂.1]
        · simp [u, show ¬ m + k ≤ m by omega]
      refine ⟨m + m₂, u, r₂, ⟨by simp [u, htow.1], fun k hk2 => ?_⟩, ?_, ?_, ?_⟩
      · by_cases hkm : k < m
        · simpa [u, hkm.le, Nat.succ_le_iff.2 hkm] using htow.2 k hkm
        · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hkm)
          rw [hu2, Nat.add_assoc, hu2]
          exact htow₂.2 q (by omega)
      · rw [hu2]; exact hok₂
      · rw [hu2]; exact hle.trans hle₂
      · rw [hu2]; exact hinv₂
  have hJ : J ⊔ M ^ j * 𝔞 = J := sup_eq_left.2 (le_inf Ideal.mul_le_right Ideal.mul_le_left)
  have h := main j
  rw [hJ] at h
  obtain ⟨m, t, r', htow, hok', -, hi⟩ := h
  exact ⟨m, t, r', htow, hok', hi.lift, hi.a0, hi.a1, hi.unr, hi.std, hi.img⟩

end ArtinGalois.AutomorphyLiftingGlobalData
