import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Equivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Units
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Whittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCoefficientScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Proofs₂.L_c69 (placesOver_self₂ isModulus_pow₂)
open GeneralLinearForms.Proofs₂.TestFunctionUnits (diagonalGL_const_one_eq_one)
open GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff (co_zero lastRow_infiniteComponent row_inf cut_whittaker)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (j_eq)

theorem co_smul {k : Type} [Field k] [NumberField k] {n : ℕ} [AdeleTopologyProperties k] {c : k} (C1 : CoefficientOperatorProperties k n c) (p : ℕ) (a : ℂ) (w : AdelicBoundedContinuous k n) (z : G k n) :
    co c p ((a • w : AdelicBoundedContinuous k n) : G k n → ℂ) z = a * co c p w z := by
  obtain ⟨L, -, hL⟩ := C1.clm p
  rw [← hL, ← hL, map_smul]; rfl

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → CutOffWhittakerFormula := by
  intro _ hB hC hM hCo _ hSp _ hT k _ _ _ m n h X S M₁ M e l T P η A v r st hIn _ u hu g hg
  have hm := st.pos
  have FT := hT k k n X.toExt S (M ^ e) T st.kf.1
  have hcard : ∀ u ∉ placesOver₉ k (S : Set (Pl k)), (A u).card = n := fun u hu => (hIn.2.2 u (by rwa [placesOver_self₂] at hu)).1
  have hInT : In η (placesOver₉ k (S : Set (Pl k))) A (T v) := FT.2.2.2.2.1 η A v hcard (by rw [placesOver_self₂]; exact hIn)
  obtain ⟨⟨V', _, hV'⟩, _⟩ := hSp k n η (placesOver₉ k (S : Set (Pl k))) ∅ A 1 hcard
  have hL0 : ∀ w : AdelicBoundedContinuous k n, Lev ∅ 1 w := fun w y g hy => by
    have : y = 1 := (hC k n).ext _ _ (by rw [infinite_component_eq_one_of_near_zero hy, map_one]) fun v => by rw [hy.2.1 v (Set.notMem_empty v), map_one]
    rw [this, mul_one]
  have hTV : T v ∈ V' := (hV' _).2 ⟨hInT, hL0 _⟩
  have hMd : IsModulus₂ (S : Set (Pl k)) (M ^ e) := isModulus_pow₂ st.md e
  have d1 : ∀ j : ℕ, dg (1 : Fin j → (Ad k)ˣ) = 1 := fun j => diagonalGL_const_one_eq_one
  refine ⟨if P (lastRow₄ g) then r (pinf ∘ lastRow₄ g) • T v else 0, ?_, fun ϖ l hϖ => ?_⟩
  · split_ifs
    · exact ((hV' _).1 (V'.smul_mem _ hTV)).1
    · exact ((hV' 0).1 V'.zero_mem).1
  · have hrow : pinf ∘ lastRow₄ (dg (1 : Fin m → (Ad k)ˣ) * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = pinf ∘ lastRow₄ g := by
      rw [← lastRow_infiniteComponent (hM _ _), ← lastRow_infiniteComponent (hM _ _)]
      exact row_inf (hC _ _) hM hm 1 (by simp) _ _ ((hC k m).jF u _).1
    have harg : up h (dg (1 : Fin m → (Ad k)ˣ) * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) =
        dg (1 : Fin n → (Ad k)ˣ) * X.j h (finitePlaceEmbedding u (dg fun j => ϖ ^ l j)) * X.j h g := by
      rw [j_eq st, j_eq st, map_mul, map_mul, d1, d1, map_one]
    unfold cutoffCoefficient
    rw [hrow, harg, st.c1]
    rcases st.cs with ⟨hmn, _, hP, _⟩ | ⟨hmn, _, hP⟩
    · have hc := cut_whittaker (hB k) (hC k m) hM hm hMd (by simpa using hu) hg 1 rfl hϖ l
      have hlt : ¬ m < n := by omega
      subst hP
      by_cases h0 : 0 ≤ lastEntry l <;> by_cases hc' : cut (M ^ e) (lastRow₄ g)
      · rw [if_pos (hc.2 ⟨h0, hc'⟩), if_pos (Or.inl h0), if_pos hc', co_smul (hCo k n 1)]
      · rw [if_neg (fun h' => hc' (hc.1 h').2), if_pos (Or.inl h0), if_neg hc', co_zero (hCo k n 1)]; rfl
      · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
      · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
    · subst hP
      rw [if_pos trivial, if_pos (Or.inr hmn), if_pos trivial, co_smul (hCo k n 1)]

end GeneralLinearForms.Proofs₂.WhittakerCoefficientScaling
