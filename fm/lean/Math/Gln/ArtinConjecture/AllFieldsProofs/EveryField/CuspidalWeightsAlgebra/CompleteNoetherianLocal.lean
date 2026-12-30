import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightsCommutativeAlgebra

private theorem adicComplete_of_le {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I I' : Ideal R}
    [h : IsAdicComplete I M] (hle : I ≤ I') (k : ℕ) (hk : I' ^ (k + 1) ≤ I) : IsAdicComplete I' M := by
  have hsub : ∀ n, I' ^ ((k + 1) * n) • (⊤ : Submodule R M) ≤ I ^ n • ⊤ := fun n => by
    apply Submodule.smul_mono_left
    rw [pow_mul]
    exact Ideal.pow_right_mono hk n
  have hsub' : ∀ n, I ^ n • (⊤ : Submodule R M) ≤ I' ^ n • ⊤ := fun n =>
    Submodule.smul_mono_left (Ideal.pow_right_mono hle n)
  refine { toIsHausdorff := ⟨fun x hx => IsHausdorff.haus h.toIsHausdorff x (fun n => ?_)⟩,
           toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · exact SModEq.zero.mpr (hsub n (SModEq.zero.mp (hx _)))
  · have hg : ∀ {m n : ℕ}, m ≤ n → f ((k + 1) * m) ≡ f ((k + 1) * n) [SMOD I ^ m • (⊤ : Submodule R M)] := by
      intro m n hmn
      exact SModEq.sub_mem.mpr (hsub m (SModEq.sub_mem.mp (hf (Nat.mul_le_mul_left (k + 1) hmn))))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h.toIsPrecomplete hg
    refine ⟨L, fun n => ?_⟩
    have h1 : f n ≡ f ((k + 1) * n) [SMOD I' ^ n • (⊤ : Submodule R M)] :=
      hf (Nat.le_mul_of_pos_left n (Nat.succ_pos k))
    have h2 : f ((k + 1) * n) ≡ L [SMOD I' ^ n • (⊤ : Submodule R M)] :=
      SModEq.sub_mem.mpr (hsub' n (SModEq.sub_mem.mp (hL n)))
    exact h1.trans h2

theorem isCompleteNoetherianLocal_of_finite {A B : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [Module.Finite A B] : ArtinSoluble.CA.IsCNL B := by
  have : IsNoetherian A B := isNoetherian_of_isNoetherianRing_of_finite A B
  have : IsNoetherianRing B := isNoetherian_of_tower A inferInstance
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  set 𝔪 := IsLocalRing.maximalIdeal A with h𝔪
  set J : Ideal B := Ideal.map (algebraMap A B) 𝔪 with hJdef
  have hA : IsAdicComplete 𝔪 B := ArithmeticGroupCohomology.AdicCompletenessTelescope.finite_adic 𝔪
  have hmem : ∀ n (x : B), x ∈ 𝔪 ^ n • (⊤ : Submodule A B) ↔ x ∈ J ^ n := by
    intro n x
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
  have hmemB : ∀ n (x : B), x ∈ J ^ n • (⊤ : Submodule B B) ↔ x ∈ J ^ n := by
    intro n x
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hJ : IsAdicComplete J B := by
    refine { toIsHausdorff := ⟨fun x hx => IsHausdorff.haus hA.toIsHausdorff x (fun n => ?_)⟩,
             toIsPrecomplete := ⟨fun f hf => ?_⟩ }
    · have := SModEq.zero.mp (hx n)
      rw [hmemB] at this
      exact SModEq.zero.mpr ((hmem n x).mpr this)
    · obtain ⟨L, hL⟩ := IsPrecomplete.prec hA.toIsPrecomplete (f := f) (fun {m n} hmn => by
        have := SModEq.sub_mem.mp (hf hmn)
        rw [hmemB] at this
        exact SModEq.sub_mem.mpr ((hmem m _).mpr this))
      refine ⟨L, fun n => ?_⟩
      have := SModEq.sub_mem.mp (hL n)
      rw [hmem] at this
      exact SModEq.sub_mem.mpr ((hmemB n _).mpr this)
  have hcomap : (IsLocalRing.maximalIdeal B).comap (algebraMap A B) = 𝔪 :=
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have hJle : J ≤ IsLocalRing.maximalIdeal B := Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hrad : IsLocalRing.maximalIdeal B ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q hQ => ?_
    obtain ⟨hQ, hQp⟩ := hQ
    have hc : Q.comap (algebraMap A B) = 𝔪 := by
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ hQp.ne_top)
      · exact Ideal.map_le_iff_le_comap.mp hQ
    have hQm : Q.IsMaximal := by
      have := hQp
      apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) Q
      rw [hc]
      exact IsLocalRing.maximalIdeal.isMaximal A
    exact (IsLocalRing.eq_maximalIdeal hQm).ge
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hk' : (IsLocalRing.maximalIdeal B) ^ (k + 1) ≤ J := le_trans (Ideal.pow_le_pow_right (Nat.le_succ k)) hk
  have : IsAdicComplete (IsLocalRing.maximalIdeal B) B := adicComplete_of_le hJle k hk'
  exact ⟨⟩

end ArtinAllFieldsProofs.WeightsCommutativeAlgebra
