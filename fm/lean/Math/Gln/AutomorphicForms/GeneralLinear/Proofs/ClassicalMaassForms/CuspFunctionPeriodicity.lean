import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.ConjugatedBlockUnipotents
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.BlockUnipotents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassicalCuspIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n i : ℕ}

theorem zQ_val_eq_algebraMap (σ : SpecialLinearGroup (Fin n) ℤ) (a b : Fin n) :
    (specialLinearIntToAdelic σ).val a b = algebraMap ℚ (Ad ℚ) ((σ.val a b : ℤ) : ℚ) := by
  simp [specialLinearIntToAdelic, rat, SpecialLinearGroup.mapGL]

theorem integral_entry_specialLinearGroup_int (hB : AdeleComponentProperties ℚ) (σ : SpecialLinearGroup (Fin n) ℤ) (a b : Fin n) : IsIntegralAdele₂ ((specialLinearIntToAdelic σ).val a b) := by
  rw [zQ_val_eq_algebraMap, (hB.alg _).2.2]
  exact ⟨((σ.val a b : ℤ) : 𝓞 ℚ), by simp⟩

theorem zQ_inv_eq (σ : SpecialLinearGroup (Fin n) ℤ) : (specialLinearIntToAdelic σ)⁻¹ = specialLinearIntToAdelic σ⁻¹ := by
  simp only [specialLinearIntToAdelic, map_inv]

theorem hb (hB : AdeleComponentProperties ℚ) (N : ℕ) (M : (Ad ℚ)ˣ) (hM : ∀ v, pv v M.val = N) (σ : SpecialLinearGroup (Fin n) ℤ)
    (z : Blk n i → Ad ℚ) (hz : ∀ j, IsIntegralAdele₂ (z j)) : ConjugatedBlockUnipotents.ConjugateEntryBound M (specialLinearIntToAdelic σ)⁻¹ (N • z) := by
  intro v a b c d
  have hN : ‖(N : v.adicCompletion ℚ)‖ ≤ 1 := by
    have := ConjugatedBlockUnipotents.itg_natCast hB N v
    simpa using this
  rw [inv_inv, hM, min_eq_right hN, map_mul, map_mul, norm_mul, norm_mul]
  have h1 := integral_entry_specialLinearGroup_int hB σ a c v
  have h2 : ‖pv v ((specialLinearIntToAdelic σ)⁻¹.val d b)‖ ≤ 1 := by rw [zQ_inv_eq]; exact integral_entry_specialLinearGroup_int hB _ d b v
  have h3 : ‖pv v (blk (N • z) c d)‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
    simp only [blk, of_apply]
    split_ifs with h
    · rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz _ v)
    · simp
  calc _ ≤ 1 * ‖(N : v.adicCompletion ℚ)‖ * 1 := by gcongr
    _ = _ := by ring

theorem near_conj_blockUnipotent_smul (hB : AdeleComponentProperties ℚ) (hC : AdelicGLComponentProperties ℚ n) (N : ℕ) (M : (Ad ℚ)ˣ) (hM : ∀ v, pv v M.val = N)
    (σ : SpecialLinearGroup (Fin n) ℤ) (z : Blk n i → Ad ℚ) (hz : ∀ j, pinf (z j) = 0 ∧ IsIntegralAdele₂ (z j)) :
    Near Set.univ 0 M (specialLinearIntToAdelic σ * uni (N • z) * (specialLinearIntToAdelic σ)⁻¹) := by
  have h := ConjugatedBlockUnipotents.near hB hC M (specialLinearIntToAdelic σ)⁻¹ (N • z) (fun j => by simp [(hz j).1])
    (hb hB N M hM σ z fun j => (hz j).2)
    (by rw [← smul_neg]; exact hb hB N M hM σ (-z) fun j v => by simpa using (hz j).2 v)
  rwa [inv_inv] at h

def ConjugatedUnipotentTranslate (Φ : G ℚ n → ℂ) (σ : SpecialLinearGroup (Fin n) ℤ) (y : G ℚ n) (x : Blk n i → Ad ℚ) : ℂ :=
  Φ (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * y)

theorem continuous_conjugatedUnipotentTranslate (Φ : G ℚ n → ℂ) (hc : Continuous Φ) (σ : SpecialLinearGroup (Fin n) ℤ) (y : G ℚ n) :
    Continuous (ConjugatedUnipotentTranslate (i := i) Φ σ y) :=
  hc.comp (((continuous_const.mul BlockUnipotentElements.cont_uni).mul continuous_const).mul continuous_const)

theorem periodic_conjugatedUnipotentTranslate (Φ : G ℚ n → ℂ) (hq : IsInvariantRationalUnipotentFromRow n Φ) (σ : SpecialLinearGroup (Fin n) ℤ) (y : G ℚ n) :
    Per (ConjugatedUnipotentTranslate (i := i) Φ σ y) := by
  intro ξ x
  have e : specialLinearIntToAdelic σ * uni (ra ξ + x) * (specialLinearIntToAdelic σ)⁻¹ * y =
      rat (SpecialLinearGroup.mapGL ℚ σ * uni ξ * (SpecialLinearGroup.mapGL ℚ σ)⁻¹) * (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * y) := by
    rw [BlockUnipotentElements.uni_add, show uni (ra ξ) = rat (uni ξ) from BlockUnipotentElements.uni_rat ξ, map_mul, map_mul, map_inv]
    group
  show Φ _ = Φ _
  rw [e]
  exact hq _ _ fun a b h => absurd a.2 (not_lt.2 h)

theorem conjugatedUnipotentTranslate_add_smul (hB : AdeleComponentProperties ℚ) (hC : AdelicGLComponentProperties ℚ n) (hy : St_y1) (hl : St_loc) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ)
    (φ : GL (Fin n) ℝ → ℂ) (Φ : G ℚ n → ℂ) (hX : IsAdelicExtensionByZero τ R N φ Φ) (M : (Ad ℚ)ˣ) (hM : ∀ v, pv v M.val = N)
    (σ : SpecialLinearGroup (Fin n) ℤ) (y : G ℚ n) (hY : MemAdelicCongruenceGroup τ R N y) (x z : Blk n i → Ad ℚ)
    (hz : ∀ j, pinf (z j) = 0 ∧ IsIntegralAdele₂ (z j)) : ConjugatedUnipotentTranslate Φ σ y (x + N • z) = ConjugatedUnipotentTranslate Φ σ y x := by
  obtain ⟨-, hm, hi, -, hn⟩ := hy n τ e R N
  obtain ⟨k1, k2⟩ := hn M _ hM (near_conj_blockUnipotent_smul hB hC N M hM σ z hz)
  have e1 : specialLinearIntToAdelic σ * uni (x + N • z) * (specialLinearIntToAdelic σ)⁻¹ * y =
      (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * y) * (y⁻¹ * (specialLinearIntToAdelic σ * uni (N • z) * (specialLinearIntToAdelic σ)⁻¹) * y) := by
    rw [BlockUnipotentElements.uni_add]; group
  show Φ _ = Φ _
  rw [e1]
  refine (hl n τ e R N φ Φ hX).1 _ _ (hm _ _ (hm _ _ (hi _ hY) k1) hY) ?_
  rw [map_mul, map_mul, k2, mul_one, map_inv, inv_mul_cancel]

end GeneralLinearForms.Proofs₂.ClassicalCuspIntegral
