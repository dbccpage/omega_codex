import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinSoluble ArtinSoluble.L
open IntermediateField
variable {p : ℕ} [Fact p.Prime]

private theorem twoPowerDegreeOfRoot_step (K : PField p) (t : PadicAlgCl p) [FiniteDimensional ℚ_[p] K] (ht : t ^ 2 ∈ K) :
    TwoPow K (K ⊔ IntermediateField.adjoin ℚ_[p] {t}) := by
  have he : (IntermediateField.adjoin K {t}).restrictScalars ℚ_[p] = K ⊔ IntermediateField.adjoin ℚ_[p] {t} := by
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_union, IntermediateField.adjoin_self]
  set q : Polynomial K := Polynomial.X ^ 2 - Polynomial.C ⟨t ^ 2, ht⟩ with hq
  have hm : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have h0 : Polynomial.aeval t q = 0 := by simp [hq]
  have hi : IsIntegral K t := ⟨q, hm, h0⟩
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) := IntermediateField.adjoin.finiteDimensional hi
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin K {t}) := Module.Finite.trans K _
  have hd : Module.finrank K (IntermediateField.adjoin K {t}) ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi]
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min K t hm h0)) ?_
    rw [hq, Polynomial.natDegree_X_pow_sub_C]
  have hd0 : 0 < Module.finrank K (IntermediateField.adjoin K {t}) := Module.finrank_pos
  have hf := Module.finrank_mul_finrank ℚ_[p] K (IntermediateField.adjoin K {t})
  refine ⟨le_sup_left, ?_, ?_⟩
  · rw [← he]
    exact inferInstanceAs (FiniteDimensional ℚ_[p] (IntermediateField.adjoin K {t}))
  · rw [← he]
    have hr : Module.finrank ℚ_[p] ((IntermediateField.adjoin K {t}).restrictScalars ℚ_[p]) =
        Module.finrank ℚ_[p] (IntermediateField.adjoin K {t}) := rfl
    rw [hr, ← hf]
    generalize Module.finrank K (IntermediateField.adjoin K {t}) = d at hd hd0
    interval_cases d
    · exact ⟨0, by ring⟩
    · exact ⟨1, by ring⟩

theorem twoPowerDegreeOfRoot : ST.twoPowerDegreeOfRoot (p := p) := by
  intro F t k hF
  induction k generalizing t with
  | zero =>
    intro ht
    have h : IntermediateField.adjoin ℚ_[p] {t} ≤ F :=
      IntermediateField.adjoin_simple_le_iff.2 (by simpa using ht)
    rw [sup_eq_left.2 h]
    exact ⟨le_rfl, hF, 0, by ring⟩
  | succ k ih =>
    intro ht
    obtain ⟨hle, hK, a, ha⟩ := ih (t ^ 2) (by rwa [← pow_mul, ← pow_succ'])
    have := hK
    have hmem : t ^ 2 ∈ F ⊔ IntermediateField.adjoin ℚ_[p] {t ^ 2} :=
      (le_sup_right : IntermediateField.adjoin ℚ_[p] {t ^ 2} ≤ _) (IntermediateField.mem_adjoin_simple_self _ _)
    obtain ⟨-, hL, b, hb⟩ := twoPowerDegreeOfRoot_step (F ⊔ IntermediateField.adjoin ℚ_[p] {t ^ 2}) t hmem
    have hs : IntermediateField.adjoin ℚ_[p] {t ^ 2} ≤ IntermediateField.adjoin ℚ_[p] {t} :=
      IntermediateField.adjoin_simple_le_iff.2 (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) 2)
    rw [sup_assoc, sup_eq_right.2 hs] at hL hb
    exact ⟨le_sup_left, hL, b + a, by rw [hb, ha, pow_add, mul_assoc]⟩

end ArtinAllFieldsProofs.CrystallinePath
