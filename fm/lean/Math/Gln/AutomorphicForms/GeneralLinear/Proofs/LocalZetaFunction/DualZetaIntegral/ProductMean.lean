import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.TransposeSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem exM (hmodv : ModulusWithGivenComponent) (T : Finset (Pl k)) (t : ∀ l : Pl k, l.adicCompletion k) (h : ∀ l, t l ≠ 0 ∧ ‖t l‖ ≤ 1) :
    ∃ M' : (Ad k)ˣ, IsIntegralAdele₂ M'.val ∧ ∀ l ∈ T, ‖pv l M'.val‖ ≤ ‖t l‖ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun v => by simp, by simp⟩
  | insert l₀ T _ ih =>
    obtain ⟨M', h1, h2⟩ := ih
    obtain ⟨M₀, h3, h4⟩ := hmodv k l₀ (t l₀) (h l₀).1 (h l₀).2
    refine ⟨M₀ * M', fun v => ?_, fun l hl => ?_⟩
    · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h3.2.1 v) (norm_nonneg _) (h1 v)
    · rw [Units.val_mul, map_mul, norm_mul]
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · rw [h4]; exact mul_le_of_le_one_right (norm_nonneg _) (h1 _)
      · exact (mul_le_of_le_one_left (norm_nonneg _) (h3.2.1 l)).trans (h2 l hl')

def fT (T : Finset (Pl k)) (a : ∀ l : Pl k, (l.adicCompletion k)ˣ) (Ψ : ∀ l : Pl k, Mx n (l.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ) (y : G k n) : ℂ :=
  ∏ l ∈ T, fl l (a l) (Ψ l) χ (gv l y)

theorem integral_fT_mul_eq_mul_setIntegral [AdeleTopologyProperties k] (hbit : St_bit) (hmodv : ModulusWithGivenComponent) (heM : ClassAdmissibility.St_eM) (hunim : ReductionTheory.ReductionTheoryDef5) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M N : (Ad k)ˣ)
    (a : ∀ l : Pl k, (l.adicCompletion k)ˣ) (Ψ : ∀ l : Pl k, Mx n (l.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ)
    (hN : ∀ l ∈ T, ‖pv l N.val‖ ≤ 1) (hΨ : ∀ l ∈ T, Ψ l ∈ TsF (l.adicCompletion k) n) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), Ψ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (a l).val * κ.val i j) :
    ∃ c : ℂ, ∀ R : G k n → ℂ, Lev T M R → Integrable (fun y => fT T a Ψ χ y * R y) Measure.haar →
      ∫ y, fT T a Ψ χ y * R y ∂Measure.haar = c * ∫ y in CongruenceSetAtPlaces n T M, R y ∂Measure.haar := by
  have h1 : ∀ l : Pl k, ∃ t : l.adicCompletion k, (t ≠ 0 ∧ ‖t‖ ≤ 1) ∧ (l ∈ T → ∀ t' : l.adicCompletion k, ‖t'‖ ≤ ‖t‖ → IsCongruenceBiInvariant l t' (Ψ l) ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ l n t', cu χ l (GeneralLinearGroup.det κ) = 1) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨t₁, a1, a2, a3⟩ := hbit k l n _ (hΨ l hl)
      obtain ⟨t₂, b1, b2, b3⟩ := hbit k l n _ (hT l hl)
      have hn := hN l hl
      have e : ‖t₁ * t₂ * pv l N.val‖ = ‖t₁‖ * ‖t₂‖ * ‖pv l N.val‖ := by rw [norm_mul, norm_mul]
      have p1 := norm_nonneg t₁
      have p2 := norm_nonneg t₂
      have p3 := norm_nonneg (pv l N.val)
      have q1 : ‖t₁ * t₂ * pv l N.val‖ ≤ ‖t₁‖ := by
        rw [e, mul_assoc]; exact mul_le_of_le_one_right p1 (mul_le_one₀ b2.le p3 hn)
      have q2 : ‖t₁ * t₂ * pv l N.val‖ ≤ ‖t₂‖ := by
        rw [e, mul_comm ‖t₁‖, mul_assoc]; exact mul_le_of_le_one_right p2 (mul_le_one₀ a2.le p3 hn)
      have q3 : ‖t₁ * t₂ * pv l N.val‖ ≤ ‖pv l N.val‖ := by
        rw [e]; exact mul_le_of_le_one_left p3 (mul_le_one₀ a2.le p2 b2.le)
      refine ⟨t₁ * t₂ * pv l N.val, ⟨mul_ne_zero (mul_ne_zero a1 b1) (idele_component_ne_zero_congruence l N), q1.trans a2.le⟩, fun _ t' ht' => ⟨a3 t' (ht'.trans q1), fun κ hκ => ?_⟩⟩
      exact cond l χ (pv l N.val) t' (b3 t' (ht'.trans q2)) (ht'.trans q3) κ hκ
    · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun h => absurd h hl⟩
  choose t ht1 ht2 using h1
  obtain ⟨M', -, hM'⟩ := exM hmodv T t ht1
  refine mean heM hunim Bs C T M M' (fT T a Ψ χ) ?_ ?_ ?_
  · intro κ y hκ
    simp only [fT, map_mul]
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨c1, c2⟩ := ht2 l hl _ (hM' l hl)
    exact dualLocalFactor_mul_of_mem_congruenceSubgroup C l (a l) (Ψ l) χ _ c1 c2 _ _ (hκ.2.2 l)
  · intro y y' h
    simp only [fT]
    exact Finset.prod_congr rfl fun l hl => by rw [h l hl]
  · intro y hy l hl
    exact mem_congruenceSubgroup_of_dualLocalFactor_ne_zero C l (a l) (Ψ l) χ _ (hs l hl) _ (Finset.prod_ne_zero_iff.1 hy l hl)

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
