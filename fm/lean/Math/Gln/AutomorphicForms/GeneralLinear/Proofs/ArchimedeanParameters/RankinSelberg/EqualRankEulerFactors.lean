import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankSupport
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.DeterminantPowerMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem coeff_right_translate {c : k} (C1 : CoefficientOperatorProperties k n c) (hrt : RightTranslationProperties k n) (p : ℕ) (y : G k n) (φ : AdelicBoundedContinuous k n) (g : G k n) : co c p (⇑(RightTranslationOperator₂ y φ)) g = co c p φ (g * y) := by
  have : (⇑(RightTranslationOperator₂ y φ) : G k n → ℂ) = fun x => φ (x * y) := funext fun x => hrt.app y x φ
  rw [this, C1.rt]

theorem base_of_different_of_unramified (D : (Ad k)ˣ) (hD : IsDif D) (S : Set (Pl k)) (hUn : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) : Base (n := n) 1 D S 1 := fun i =>
  ⟨by simp, fun v _ => by simp, fun _ v hv => by
    have : (rt (1 : Fin n → (Ad k)ˣ) i) = 1 := by unfold rt; split_ifs <;> simp
    rw [this, Units.val_one, mul_one]; exact hUn.2 D hD v hv⟩

theorem local_euler_factor_tensor (hLocP : PairIntegrandLocalFactors) (hsp : LevelEigenspaceClosed) (hrt : RightTranslationProperties k n) (hco1 : St_co1) (hc : AdelicGLComponentProperties k n) (hm : St_mat) (pos : 0 < n) (X : Dat k k)
    (hXι : X.ι = RingHom.id _) (hXc : X.c = 1) (η η' : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)) (sa sb : Sys k) (D : (Ad k)ˣ) (hD : IsDif D)
    (hUn : WhittakerRays.IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (a : G k n → ℂ) (v' : AdelicBoundedContinuous k n) (hWhi : Whi X le_rfl η S sa 1 1 a) (hIn' : In η' S sb v')
    (hca : ∀ u ∉ (S : Set (Pl k)), (sa u).card = n) (hprod : ∀ u ∉ S, (sa u).prod ≠ 0 ∧ (sb u).prod ≠ 0) (x₀ : GL (Fin n) (EE k))
    (ha : a (jE x₀) ≠ 0) (hb' : co (-1) 0 v' (jE x₀) ≠ 0) :
    Loc S 1 0 (fun g => a g * co (-1) 0 v' g) (fun w Y => eulerFactorPolynomial (ten (sa w) (sb w)) Y) := by
  have hAt : IsTrivialOff (S : Set (Pl k)) (jE x₀ : G k n) := fun w _ => (hc.jE x₀).2 w
  have hWhi' : Whi X le_rfl η S sa 1 1 (fun g => a (g * jE x₀)) := by
    intro w hw g hg
    obtain ⟨φ, hφ, h⟩ := hWhi w hw (g * jE x₀) (by rw [map_mul, (hc.jE x₀).2 w, mul_one]; exact hg)
    refine ⟨RightTranslationOperator₂ (jE x₀) φ, ?_, fun ϖ l hϖ => ?_⟩
    · rw [placesOver_self₂] at hφ ⊢
      exact ((hsp k n η S ∅ sa 1 hca).2 φ).1 _ hAt hφ
    · have h' := h ϖ l hϖ
      rw [← mul_assoc] at h'
      beta_reduce
      rw [h', coeff_right_translate (hco1 k n X.c) hrt, map_mul, j_id hm X.toExt hXι (jE x₀), ← mul_assoc]
  have hIn2 : In η' S sb (RightTranslationOperator₂ (jE x₀) v') := ((hsp k n η' S ∅ sb 1 fun u hu => (hIn'.2.2 u hu).1).2 v').1 _ hAt hIn'
  have hLoc := hLocP k n n le_rfl X η η' 1 S sa sb 1 1 D (fun _ => 1) _ (RightTranslationOperator₂ (jE x₀) v') pos hXι hD hWhi' hIn2
    (by rw [hXc]; exact base_of_different_of_unramified D hD _ hUn) (PairIntegralEqualRank.base_neg (base_of_different_of_unramified D hD _ hUn))
    (fun w hw => ⟨ForcedZerosRankinSelberg.characterAt_one w, (hprod w hw).1, (hprod w hw).2⟩)
    (by rw [LogDeterminantNearIdentity.dg1, one_mul]; exact ha) (by rw [LogDeterminantNearIdentity.dg1, coeff_right_translate (hco1 k n _) hrt, one_mul]; exact hb')
  rw [sub_self, zero_div] at hLoc
  simp only [MonoidHom.one_apply, mul_one, one_mul] at hLoc
  intro w hw
  obtain ⟨ϖ, c, hϖ, h1, h2⟩ := hLoc w hw
  refine ⟨ϖ, c, hϖ, fun g l hg => ?_, h2⟩
  have := h1 (g * (jE x₀)⁻¹) l (by rw [map_mul, map_inv, (hc.jE x₀).2 w, inv_one, mul_one]; exact hg)
  simp only [coeff_right_translate (hco1 k n _) hrt, mul_assoc, inv_mul_cancel, mul_one] at this
  simpa only [mul_assoc] using this

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
