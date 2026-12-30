import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def CongruenceSetAtPlaces (n : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) : Set (G k n) := {y | ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val)}

theorem idele_component_ne_zero_congruence (u : Pl k) (M : (Ad k)ˣ) : pv u M.val ≠ 0 := (M.isUnit.map (pv u)).ne_zero

theorem isOpen_preimage_congruenceSubgroup (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (l : Pl k) (M : (Ad k)ˣ) : IsOpen {y : G k n | gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val)} :=
  (isOpen_congruenceSubgroup₄ Bs C l (idele_component_ne_zero_congruence l M)).preimage (C.cont.2.2 l)

theorem isOpen_DT (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) : IsOpen (CongruenceSetAtPlaces n T M) := by
  have : CongruenceSetAtPlaces n T M = ⋂ l ∈ T, {y : G k n | gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val)} := by ext y; simp [CongruenceSetAtPlaces]
  rw [this]
  exact isOpen_biInter_finset fun l _ => isOpen_preimage_congruenceSubgroup Bs C l M

theorem exists_components_eq_on_finset (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (y : G k n) : ∃ yT : G k n, glInfiniteComponent yT = 1 ∧ (∀ l ∈ T, gv l yT = gv l y) ∧ ∀ l ∉ T, gv l yT = 1 := by
  obtain ⟨g, h1, h2⟩ := C.ex 1 (fun u => if u ∈ T then gv u y else 1) (by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  exact ⟨g, h1, fun l hl => by rw [h2, if_pos hl], fun l hl => by rw [h2, if_neg hl]⟩

theorem act_val (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) (ε : G k n →₀ ℂ) (f : G k n → ℂ) (h1 : ∀ y ∈ ε.support, Near T 0 M y) (hl : Lev T M (act ε f))
    (h2 : ∀ y y', (∀ l ∈ T, gv l y = gv l y') → f y = f y') (h3 : ∀ y, f y ≠ 0 → y ∈ CongruenceSetAtPlaces n T M) (y : G k n) :
    act ε f y = if y ∈ CongruenceSetAtPlaces n T M then act ε f 1 else 0 := by
  split_ifs with hy
  · obtain ⟨yT, e1, e2, e3⟩ := exists_components_eq_on_finset C T y
    have hN : Near (T : Set (Pl k)) 0 M yT := by
      refine ⟨by rw [e1]; have := (GeneralLinearForms.Proofs₂.L_c69.near_one (k := k) (n := n) (T : Set (Pl k)) le_rfl M).1; rwa [map_one] at this, fun u hu => e3 u (by simpa using hu), fun u => ?_⟩
      by_cases hu : u ∈ T
      · rw [e2 u hu]; exact hy u hu
      · rw [e3 u hu]; exact ⟨one_mem _, fun a b => by simp⟩
    rw [← hl yT 1 hN, one_mul]
    simp only [WhittakerRays.act]
    refine Finsupp.sum_congr fun κ _ => ?_
    rw [h2 (y * κ) (yT * κ) fun l hl' => by rw [map_mul, map_mul, e2 l hl']]
  · simp only [WhittakerRays.act, Finsupp.sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    have : f (y * κ) = 0 := by
      by_contra h
      refine hy fun l hl' => ?_
      have a1 := h3 _ h l hl'
      rw [map_mul] at a1
      have a2 : gv l κ ∈ KlS Bs C l (pv l M.val) := (h1 κ hκ).2.2 l
      have := (KlS Bs C l (pv l M.val)).mul_mem a1 ((KlS Bs C l (pv l M.val)).inv_mem a2)
      rwa [mul_inv_cancel_right] at this
    rw [this, mul_zero]

theorem mean [AdeleTopologyProperties k] (heM : ClassAdmissibility.St_eM) (hunim : ReductionTheory.ReductionTheoryDef5) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M M' : (Ad k)ˣ) (f : G k n → ℂ) (hf : Lev T M' f)
    (h2 : ∀ y y', (∀ l ∈ T, gv l y = gv l y') → f y = f y') (h3 : ∀ y, f y ≠ 0 → y ∈ CongruenceSetAtPlaces n T M) :
    ∃ c : ℂ, ∀ R : G k n → ℂ, Lev T M R → Integrable (fun y => f y * R y) Measure.haar → ∫ y, f y * R y ∂Measure.haar = c * ∫ y in CongruenceSetAtPlaces n T M, R y ∂Measure.haar := by
  obtain ⟨ε, e1, e2, e3⟩ := heM k n T M M'
  have := (hunim k n).1
  refine ⟨act ε f 1, fun R hR hi => ?_⟩
  have hs : ε.support.sum (fun y => ε y) = 1 := by
    have := congrFun (e3 (fun _ => 1) (fun _ _ _ => rfl)) 1
    simpa [WhittakerRays.act, Finsupp.sum] using this
  have hk : ∀ κ ∈ ε.support, (fun y => f (y * κ) * R y) = fun y => (fun y => f y * R y) (y * κ) := fun κ hκ => by
    funext y; simp only [hR κ y (e1 κ hκ)]
  have hB : ∫ y, act ε f y * R y ∂Measure.haar = ∫ y, f y * R y ∂Measure.haar := by
    have : (fun y => act ε f y * R y) = fun y => ∑ κ ∈ ε.support, ε κ * (f (y * κ) * R y) := by
      funext y; simp only [WhittakerRays.act, Finsupp.sum, Finset.sum_mul, mul_assoc]
    rw [this, integral_finsetSum _ fun κ hκ => ?_]
    · have : ∀ κ ∈ ε.support, ∫ y, ε κ * (f (y * κ) * R y) ∂Measure.haar = ε κ * ∫ y, f y * R y ∂Measure.haar := fun κ hκ => by
        rw [integral_const_mul, hk κ hκ, integral_mul_right_eq_self (fun y => f y * R y) κ]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hs, one_mul]
    · refine Integrable.const_mul ?_ _
      rw [hk κ hκ]; exact hi.comp_mul_right κ
  rw [← hB, ← integral_const_mul, ← integral_indicator (isOpen_DT Bs C T M).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [act_val Bs C T M ε f e1 (e2 f hf).1 h2 h3 y, Set.indicator_apply]
  split_ifs <;> simp

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
