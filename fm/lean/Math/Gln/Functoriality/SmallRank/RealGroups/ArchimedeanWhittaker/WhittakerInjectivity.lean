import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.CuspWhittakerInjectivity
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {χ : AddChar (AdeleRingProduct F) ℂ}
theorem W_all {A : G F n → ℂ} (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (hA : RankinSelbergTheory.C2.IsMirabolicAutomorphic A) (h0 : IsMirabolicCuspidal χ A) (hn : 1 ≤ n)
    (hW : ∀ g, PartialWhittakerCoefficient χ 1 A g = 0) (g : G F n) : A g = 0 := by
  have key : ∀ k, k + 1 ≤ n → ∀ g, PartialWhittakerCoefficient χ (k + 1) A g = 0 := fun k => by
    induction k with
    | zero => exact fun _ => hW
    | succ k ih =>
      intro hk g
      let b : Fin n := ⟨k, by omega⟩
      let c : Fin n := ⟨k + 1, by omega⟩
      have hbc : (c : ℕ) = b + 1 := rfl
      refine (RankinSelbergTheory.C2.whittakerCoefficientTranslate_zero (b := b) (c := c) g).symm.trans
        (LocalHarmonicAnalysis.StrongMultiplicityOne₂.inj h (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV c) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isRationalAdditiveSurjection_columnCoord hbc) (RankinSelbergTheory.C2.periodic_whittakerCoefficientTranslate h hA hbc g) (fun ξ => ?_) 0)
      by_cases e : ξ = 0
      · exact e ▸ RankinSelbergTheory.C2.fourierCoeff_zero_of_isMirabolicCuspidal h hA h0 hbc g
      · obtain ⟨γ, a, rfl⟩ := LocalHarmonicAnalysis.Four.row_surj hbc e
        exact (RankinSelbergTheory.C2.fourierCoeff_row_eq_partialWhittakerCoefficient h hA hbc a g).trans (ih (by omega) _)
  have := key (n - 1) (by omega) g
  rwa [Nat.sub_add_cancel hn, RankinSelbergTheory.C2.W_top] at this
theorem last_row (hn : 0 < n) (ξ : {ξ : Fin n → F // ξ ≠ 0}) :
    ∃ γ : GL (Fin n) F, ∀ i, γ.val ⟨n - 1, by omega⟩ i = ξ.1 i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ξ.2
  let b : Fin n := ⟨n - 1, by omega⟩
  let M : Matrix (Fin n) (Fin n) F := ((1 : Matrix _ _ F).updateRow i ξ.1).submatrix (Equiv.swap i b) id
  have d : M.det ≠ 0 := by
    have : ((1 : Matrix _ _ F).updateRow i ξ.1).det = ξ.1 i := by
      rw [← cramer_transpose_apply]; simp
    rw [det_permute, this]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i b)) with h | h <;> simp [h]) hi
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M d, fun j => ?_⟩
  show M b j = _
  simp [M]
theorem em_split (l : n ≤ n + 1) (x : ArchimedeanGL₃ F n) (a : GF F n) :
    em l ((x, a) : G F n) = (archimedeanEmbedding l x, (em l ((1, a) : G F n)).2) := by
  have e : ((x, a) : G F n) = (x, 1) * (1, a) := by simp
  have e1 : (em l ((x, 1) : G F n)).2 = 1 := by
    refine Units.ext (Matrix.ext fun p q => ?_)
    show RingHom.snd _ _ ((emb l (jG ((x, 1) : G F n))).val p q) = (1 : Matrix _ _ (FiniteAdeles₄ F)) p q
    rw [emb_val, upperLeftEmbedMatrix_apply]
    split_ifs with c
    · show ((1 : GL (Fin n) (FiniteAdeles₄ F)).val _ _) = _
      simp [one_apply, Fin.ext_iff]
    · simp [one_apply, apply_ite (RingHom.snd _ _)]
  have e2 : (em l ((1, a) : G F n)).1 = 1 := by
    refine Prod.ext (funext fun w => Units.ext (Matrix.ext fun p q => ?_)) (funext fun w => Units.ext (Matrix.ext fun p q => ?_))
    · show LocalHarmonicAnalysis.FlathNumberField.eR w ((emb l (jG ((1, a) : G F n))).val p q) = (1 : Matrix _ _ ℝ) p q
      rw [emb_val, upperLeftEmbedMatrix_apply]
      split_ifs with c
      · show ((1 : GL (Fin n) ℝ).val _ _) = _
        simp [one_apply, Fin.ext_iff]
      · simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]
    · show LocalHarmonicAnalysis.FlathNumberField.eC w ((emb l (jG ((1, a) : G F n))).val p q) = (1 : Matrix _ _ ℂ) p q
      rw [emb_val, upperLeftEmbedMatrix_apply]
      split_ifs with c
      · show ((1 : GL (Fin n) ℂ).val _ _) = _
        simp [one_apply, Fin.ext_iff]
      · simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]
  rw [e, map_mul]
  exact Prod.ext (by simp [archimedeanEmbedding, e2]) (by simp [e1])
theorem inj_loc (n : ℕ) (b : Bool) {φ : G F (n + 1) → ℂ} (hφ : Cu φ)
    (hW : ∀ h α, PartialWhittakerCoefficient (χb F b) 1 φ (archimedeanEmbedding (Nat.le_succ n) h, α) = 0) (α : GF F (n + 1)) : φ (1, α) = 0 := by
  have ps := RankinSelbergTheory.L2.ps_χb (K := F) b
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hW 1 α
    rw [RankinSelbergTheory.C2.W_top] at this
    have e1 : archimedeanEmbedding (Nat.le_succ 0) (1 : ArchimedeanGL₃ F 0) = 1 := congrArg Prod.fst (map_one (em (K := F) (Nat.le_succ 0)))
    rwa [e1] at this
  have l : n < n + 1 := Nat.lt_succ_self n
  have hφ' := RankinSelbergTheory.A1.isBoundedCuspidal_rightTranslate hφ 1 ((1, α) : G F (n + 1))
  set φ' : G F (n + 1) → ℂ := fun g => 1 * φ (g * (1, α)) with dφ
  have p := RankinSelbergTheory.C2.pa_of_au hφ'.toAu
  have hA := RankinSelbergTheory.C2.mirabolicAutomorphic_whittaker_blockEmbedding ps p hn l
  have h0 := RankinSelbergTheory.C2.isMirabolicCuspidal_whittaker_blockEmbedding ps hφ' l
  have hz : ∀ x, PartialWhittakerCoefficient (χb F b) n φ' (em l.le x) = 0 := W_all (A := fun x => PartialWhittakerCoefficient (χb F b) n φ' (em l.le x)) ps hA h0 hn fun g => by
    have e := RankinSelbergTheory.C2.W_em ps p l (n - 1) 0 (by omega) g
    rw [zero_add] at e
    rw [e]
    obtain ⟨x, a⟩ := g
    have e2 : PartialWhittakerCoefficient (χb F b) 1 φ' (em l.le ((x, a) : G F n)) = PartialWhittakerCoefficient (χb F b) 1 φ (em l.le ((x, a) : G F n) * (1, α)) := by
      simp only [PartialWhittakerCoefficient, dφ, one_mul, mul_assoc]
    rw [e2, em_split]
    have := hW x ((em l.le ((1, a) : G F n)).2 * α)
    simpa using this
  choose γ hγ using last_row (F := F) hn
  have := RankinSelbergTheory.C2.expand ps hφ' hn l hγ 1 (by simp only [hz]; exact summable_zero)
  simp only [hz, tsum_zero] at this
  rw [RankinSelbergTheory.C2.W_top, map_one] at this
  simpa [dφ] using this.symm
theorem injC : CuspFunctionWhittakerInjectivity := fun K _ _ n b φ hφ hW => by
  funext ⟨x, α⟩
  have c : Continuous fun y : ArchimedeanGL₃ K (n + 1) => φ (y, α) := hφ.cont.comp (continuous_id.prodMk continuous_const)
  refine congrFun (c.ext_on AutomorphicRepresentationsGL.dense_GL (g := fun _ => 0) continuous_const ?_) x
  rintro _ ⟨γ, rfl⟩
  have e : (((rationalToAdelicGL₄ K (Fin (n + 1)) γ).1, α) : G K (n + 1)) = rationalToAdelicGL₄ K _ γ * (1, (rationalToAdelicGL₄ K _ γ).2⁻¹ * α) :=
    Prod.ext (mul_one _).symm (mul_inv_cancel_left _ _).symm
  show φ _ = 0
  rw [e, hφ.inv]
  exact inj_loc n b hφ hW _
end ArchimedeanWhittakerTheory.CuspWhittakerInjectivity
