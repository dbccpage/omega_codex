import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.StageFromCharacter
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.DecodeCode

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem omega2_of_psiAll (hP : LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → PsiAll) : ArtinGalois.BNodes5.Omega2 :=
  omega2_of_psi hP localCharacterProblemEnumeration_holds

theorem frob_dec {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ : AbsGaloisRat} (h : IsFrob k P φ) : φ ∈ DecompositionGroupAt P := by
  obtain ⟨-, hf⟩ := h
  have hq : qN k P ≠ 0 := by
    intro h0
    have := hf 0
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr this)
  have hle : φ • P ≤ P := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have h1 := hf (φ⁻¹ • y)
    rw [smul_inv_smul] at h1
    have h2 : (φ⁻¹ • y) ^ qN k P ∈ P := Ideal.pow_mem_of_mem P hy _ (Nat.pos_of_ne_zero hq)
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  have hmax : (φ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv _ _ φ⁻¹).surjective
  exact hmax.eq_of_le hP.ne_top hle

theorem exists_character_restrict_eq_local (hB : LemmaB1_1) {F' : Fld} (hfd : FiniteDimensional ℚ F') {l : ℕ} (hl : l.Prime) (Z : Finset PlaceOfAlgebraicClosure)
    (cv : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l) (hZm : ∀ v ∈ Z, ∀ P, v = .inl P → P.IsMaximal)
    (hZd : ∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F' v v' → v = v')
    (hadd : ∀ v ∈ Z, ∀ a ∈ DecompositionGroupAt₂ F' v, ∀ b ∈ DecompositionGroupAt₂ F' v, cv v (a * b) = cv v a + cv v b)
    (hcont : ∀ v ∈ Z, ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt₂ F' v, ∀ h ∈ DecompositionGroupAt₂ F' v ⊓ Gal F1, cv v (a * h) = cv v a) :
    ∃ ψ : AbsGaloisRat → ZMod l, (∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b) ∧
      (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F', ∀ h ∈ Gal F' ⊓ Gal F1, ψ (a * h) = ψ a) ∧
      ∀ v ∈ Z, ∀ a ∈ DecompositionGroupAt₂ F' v, ψ a = cv v a := by
  let ρ : AbsGaloisRat → Matrix (Fin 1) (Fin 1) (ZMod l) := fun _ => 1
  have hρ : ∀ a ∈ Gal F', ∀ b ∈ Gal F', ρ (a * b) = ρ a * ρ b := fun _ _ _ _ => (mul_one 1).symm
  have hρc : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F', ρ h = 1 :=
    ⟨⊥, inferInstance, fun _ _ => rfl⟩
  have hcard : Nat.Coprime (Nat.card (ρ '' (Gal F' : Set AbsGaloisRat))) l := by
    have : ρ '' (Gal F' : Set AbsGaloisRat) = {1} := by
      ext M
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨1, one_mem _, h.symm⟩⟩
    rw [this, Nat.card_unique]
    exact Nat.coprime_one_left l
  obtain ⟨ha, -⟩ := hB F' hfd l hl 1 ρ hρ hρc hcard
  have hcoc : ∀ v ∈ Z, IsContinuousOneCocycle ρ (DecompositionGroupAt₂ F' v) (fun a _ => cv v a) := by
    intro v hv
    refine ⟨fun a hav b hbv => ?_, ?_⟩
    · ext i
      simp [ρ, hadd v hv a hav b hbv]
    · obtain ⟨F1, hfd1, hc⟩ := hcont v hv
      exact ⟨F1, hfd1, fun a hav h hh => by ext i; simp [hc a hav h hh]⟩
  obtain ⟨c, ⟨hc1, F1, hfd1, hc2⟩, hcoh⟩ := ha Z (fun v a _ => cv v a) hZm hZd hcoc
  refine ⟨fun a => c a 0, fun a haF b hbF => ?_, ⟨F1, hfd1, fun a haF h hh => ?_⟩, fun v hv a hav => ?_⟩
  · have := congrFun (hc1 a haF b hbF) 0
    simpa [ρ] using this
  · have := congrFun (hc2 a haF h hh) 0
    simpa using this
  · obtain ⟨m, hm⟩ := hcoh v hv
    have := congrFun (hm a hav) 0
    simp [ρ] at this
    exact sub_eq_zero.mp this

end ArtinGaloisProofs.b1_omega
