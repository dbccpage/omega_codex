import Gln.ForMathlib.Modular.Forms.Hecke
import Gln.ForMathlib.Valuation.Congruence
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

open arithmeticModularFunctions

variable {N : ℕ} [NeZero N] {σ ρ : ℂ ≃+* ℂ} {τ τ' τ'' τ₁ τ₂ τ₁' τ₂' : ℍ} {M M' : MatMod N}
  {X : MatInt}

structure IsGaloisMatrix (σ : ℂ ≃+* ℂ) (τ τ' : ℍ) (M : MatMod N) : Prop where
  map_apply {f} (hf : f ∈ arithmeticModularFunctions N) (Y) : σ (f Y τ) = f (M * Y) τ'

theorem exists_torsionValue_eq {L : ℕ} [NeZero L] (dvd : N ∣ L) (a : Fin 2 → ZMod N) :
    ∃ c, ∀ M : MatMod L,
    torsionValue L (M *ᵥ c) = torsionValue N ((ZMod.castHom dvd (ZMod N)).mapMatrix M *ᵥ a) := by
  obtain ⟨v, rfl⟩ := reduceVec_surjective a
  refine ⟨reduceVec L ((L / N) • v), fun M => funext fun τ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X, reduce L X = M := ⟨M.map (·.val), by simp⟩
  have same_point : latticePoint τ (X *ᵥ (L / N) • v) / L = latticePoint τ (X *ᵥ v) / N := by
    rw [mulVec_smul, map_nsmul, nsmul_eq_mul, Nat.cast_div_charZero dvd]
    field [NeZero.ne (L : ℂ)]
  have same_value : torsionValue L (reduceVec L (X *ᵥ (L / N) • v)) τ =
      torsionValue N (reduceVec N (X *ᵥ v)) τ := by
    simp only [torsionValue_reduceVec, same_point]
  simpa only [reduceVec_mulVec, mapMatrix_reduce] using same_value

namespace IsGaloisMatrix

theorem map_jInvariant (h : IsGaloisMatrix σ τ τ' M) : σ (jInvariant τ) = jInvariant τ' :=
  h.map_apply jInvariant_mem 1

theorem det_eq (h : IsGaloisMatrix σ τ τ' M) : M.det = cyclotomicExponent N σ :=
  ZMod.injective_stdAddChar <| by
    simpa [map_stdAddChar] using (h.map_apply stdAddChar_det_mem 1).symm

theorem isUnit_det (h : IsGaloisMatrix σ τ τ' M) : IsUnit M.det :=
  h.det_eq ▸ isUnit_cyclotomicExponent N σ

theorem trans (h : IsGaloisMatrix σ τ τ' M) (h' : IsGaloisMatrix ρ τ' τ'' M') :
    IsGaloisMatrix (σ.trans ρ) τ τ'' (M' * M) where
  map_apply hf Y := by rw [RingEquiv.trans_apply, h.map_apply hf, h'.map_apply hf, mul_assoc]

theorem symm (h : IsGaloisMatrix σ τ τ' M) : IsGaloisMatrix σ.symm τ' τ M⁻¹ where
  map_apply hf Y := by
    rw [σ.symm_apply_eq, h.map_apply hf, mul_nonsing_inv_cancel_left M Y h.isUnit_det]

theorem smul (h : IsGaloisMatrix σ τ τ' M) (g : SL(2, ℤ)) :
    IsGaloisMatrix σ τ (g • τ') (reduce N g * M) where
  map_apply hf Y := by rw [h.map_apply hf, mul_assoc, apply_smul hf]

end IsGaloisMatrix

variable (N τ) in
def galoisGraph : Subgroup ((ℂ ≃+* ℂ) × GL (Fin 2) (ZMod N)) where
  carrier := {x | IsGaloisMatrix x.1 τ τ x.2.1}
  one_mem' := ⟨by simp⟩
  mul_mem' h h' := h'.trans h
  inv_mem' h := by simpa using! h.symm

variable (N τ) in
abbrev galoisImage : Subgroup (GL (Fin 2) (ZMod N)) := (galoisGraph N τ).map (.snd ..)

theorem exists_isGaloisMatrix (hj : σ (jInvariant τ) = jInvariant τ') (N : ℕ) [NeZero N] :
    ∃ M : MatMod N, IsGaloisMatrix σ τ τ' M := by
  obtain ⟨W, hW⟩ := exists_sheet_map_apply_eq_of_isConjugate (N := N) hj (1 : MatMod N)
  refine ⟨!![cyclotomicExponent N σ, 0; 0, 1] * W, ⟨?_⟩⟩
  rintro _ ⟨f, hf, rfl⟩ Y
  simpa [-cons_mul] using hW _ (hf.comp_mul_right Y).mem_forms _
    ((hf.comp_mul_right Y).isConjugate σ)

theorem HasNoComplexMultiplication.eq_or_eq_neg_of_fricke_eq (hτ : HasNoComplexMultiplication τ) (zero_iff : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    (fricke_eq : ∀ a, fricke N (M *ᵥ a) τ = fricke N (M' *ᵥ a) τ) : M = M' ∨ M = -M' := by
  refine eq_or_eq_neg_of_separates zero_iff
    (fun a ha b hb => (torsionValue_eq_iff (τ := τ) ha hb).1) fun a => ?_
  simpa [fricke, ModularForm.discriminant_ne_zero, mul_ne_zero_iff.1 hτ.E₄_mul_E₆_ne_zero] using
    fricke_eq a

theorem HasNoComplexMultiplication.eq_or_eq_neg_of_forall_eq (hτ : HasNoComplexMultiplication τ)
    (eq : ∀ f ∈ arithmeticModularFunctions N, f M τ = f M' τ) : M = M' ∨ M = -M' := by
  refine hτ.eq_or_eq_neg_of_fricke_eq
    (fun a => ?_) fun a => by simpa [NeZero.ne N] using eq _ (fricke_mem a)
  grind [eq _ (indicator_mem (· *ᵥ a = 0) (mul_mulVec_eq_zero_iff a))]

namespace IsGaloisMatrix

theorem fricke_eq (h : IsGaloisMatrix σ τ τ' M) (a : Fin 2 → ZMod N) :
    σ (fricke N a τ) = fricke N (M *ᵥ a) τ' := by
  simpa [map_ofNat, NeZero.ne N, -mulVec_fin_two] using h.map_apply (fricke_mem a) 1

theorem of_fricke_eq (hτ' : HasNoComplexMultiplication τ') (hj : σ (jInvariant τ) = jInvariant τ') (hM : IsUnit M.det)
    (fricke_eq : ∀ a, σ (fricke N a τ) = fricke N (M *ᵥ a) τ') : IsGaloisMatrix σ τ τ' M := by
  obtain ⟨M', h⟩ := exists_isGaloisMatrix hj N
  have zero_iff {M : MatMod N} (hM : IsUnit M.det) (a) : M *ᵥ a = 0 ↔ a = 0 := by
    simpa using mul_mulVec_eq_zero_iff a M 1 ((isUnit_iff_isUnit_det M).2 hM)
  obtain rfl | rfl : M = M' ∨ M = -M' := hτ'.eq_or_eq_neg_of_fricke_eq
    (fun a => by rw [zero_iff hM, zero_iff h.isUnit_det]) fun a => by rw [← fricke_eq, h.fricke_eq]
  · exact h
  ·
    simpa [reduce, Matrix.map_neg] using h.smul (-1)

theorem of_dvd {L : ℕ} [NeZero L] {M : MatMod L} (h : IsGaloisMatrix σ τ τ' M) (hτ' : HasNoComplexMultiplication τ')
    (dvd : N ∣ L) : IsGaloisMatrix σ τ τ' ((ZMod.castHom dvd (ZMod N)).mapMatrix M) := by
  refine of_fricke_eq hτ' h.map_jInvariant
    (RingHom.map_det (ZMod.castHom _ (ZMod N)) M ▸ h.isUnit_det.map _) fun a => ?_
  obtain ⟨c, hc⟩ := exists_torsionValue_eq dvd a
  simpa only [fricke, mulVec_mulVec, hc, mul_one, map_one, one_mulVec a] using h.fricke_eq (1 *ᵥ c)

end IsGaloisMatrix

theorem IsGaloisMatrix.exists_isIsogeny_map_apply_reduce_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hX : IsIsogeny X τ₁ τ₂)
    (h₂ : σ (jInvariant τ₂) = jInvariant τ₂') : ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧
      ∀ f ∈ arithmeticModularFunctions N, σ (f (reduce N X) τ₂) = f (reduce N X' * M) τ₂' := by
  obtain ⟨m, det_eq⟩ := Int.eq_ofNat_of_zero_le hX.1.le
  have m_pos : 0 < m := by grind [hX.1]
  obtain ⟨Z, hZ, γ, rfl⟩ := exists_eq_mul_heckeReps m_pos det_eq
  let χ (ρ : ℂ ≃+* ℂ) (W τ Z) : arithmeticModularFunctions N →* ℂ :=
    ⟨⟨fun f => ρ (f.1 (reduce N Z * W) (moebiusAct Z τ)), map_one ρ⟩, fun _ _ => map_mul ρ _ _⟩
  have trace (f) : ∑ Z ∈ heckeReps m, χ σ 1 τ₁ Z f = ∑ Z ∈ heckeReps m, χ (.refl ℂ) M τ₁' Z f := by
    simpa [χ] using hM.map_apply (sum_moebiusAct_mem f.2 m_pos) 1
  obtain ⟨Z', hZ', eq⟩ := MonoidHom.exists_eq_of_sum_eq trace hZ
  have conj (f) (hf : f ∈ arithmeticModularFunctions N) :
      σ (f (reduce N Z) (moebiusAct Z τ₁)) = f (reduce N Z' * M) (moebiusAct Z' τ₁') := by
    simpa [χ] using congr($eq.symm ⟨f, hf⟩)
  obtain rfl : γ • moebiusAct Z τ₁ = τ₂ :=
    (moebiusAct_coe_mul γ (det_pos_of_mem_heckeReps hZ) τ₁).symm.trans hX.2
  obtain ⟨γ', rfl⟩ : ∃ γ' : SL(2, ℤ), γ' • moebiusAct Z' τ₁' = τ₂' := by
    rw [← jInvariant_eq_iff, ← h₂, jInvariant_smul, conj _ jInvariant_mem]
  refine ⟨γ' * Z', (isIsogeny_coe γ' _).mul (isIsogeny_moebiusAct hZ' _), ?_, fun f hf => ?_⟩
  · simp [det_eq, det_of_mem_heckeReps hZ']
  · simp only [reduce_mul, mul_assoc, apply_smul hf, conj f hf]

theorem IsGaloisMatrix.exists_isIsogeny_mul_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hM' : IsGaloisMatrix σ τ₂ τ₂' M') (hτ : HasNoComplexMultiplication τ₂') (hX : IsIsogeny X τ₁ τ₂) :
    ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧ M' * reduce N X = reduce N X' * M := by
  obtain ⟨Y, hY, det_Y, conj⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX hM'.map_jInvariant
  obtain comm | comm : M' * reduce N X = reduce N Y * M ∨ M' * reduce N X = -(reduce N Y * M) :=
    hτ.eq_or_eq_neg_of_forall_eq fun f hf => (hM'.map_apply hf _).symm.trans (conj f hf)
  · exact ⟨Y, hY, det_Y, comm⟩
  · exact ⟨(-1 : ℤ) • Y, (isIsogeny_smul_iff (by simp)).2 hY, by simp [det_Y, det_neg],
      by simp [comm, Matrix.map_neg]⟩

theorem HasNoComplexMultiplication.conj (hτ : HasNoComplexMultiplication τ) (hj : σ (jInvariant τ) = jInvariant τ') : HasNoComplexMultiplication τ' := by
  refine fun X hX => ⟨X 1 1, hX.eq_smul_one ?_⟩
  let N := (X 1 0).natAbs + 1
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ.symm_apply_eq.2 hj.symm) N
  obtain ⟨X', hX', -, comm⟩ := hM.exists_isIsogeny_mul_eq hM hτ hX
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, X' = k • 1 := hτ X' hX'
  have dvd : (N : ℤ) ∣ X 1 0 := by
    rw [reduce_smul] at comm
    simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_assoc, hM.isUnit_det] using
      congr((M⁻¹ * $comm) 1 0)
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (Nat.lt_succ_self _)]

end Modular
