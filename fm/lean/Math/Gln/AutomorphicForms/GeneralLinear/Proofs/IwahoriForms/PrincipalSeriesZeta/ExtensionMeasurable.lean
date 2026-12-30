import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExtensionMeasurable
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

open Matrix GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet
open scoped Topology

theorem ljC (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ht : t ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t F) : IsLocallyConstant F := by
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hbas k).nrm v x).2.2 y).2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hε : 0 < min ‖t‖ 1 := lt_min hn one_pos
  have cv : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val
  have ci : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_coe_inv
  have c1 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (cv.matrix_elem a b).sub continuous_const
  have c2 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ⁻¹.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (ci.matrix_elem a b).sub continuous_const
  have hnb : ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have e1 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ.val - 1) a b‖ ≤ min ‖t‖ 1 := fun a b => by
      have := (c1 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) hε)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have e2 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ⁻¹.val - 1) a b‖ ≤ 1 := fun a b => by
      have := (c2 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) one_pos)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have E1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e1 a)
    have E2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e2 a)
    filter_upwards [E1, E2] with κ h1 h2
    have int : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(A - 1) a b‖ ≤ 1) → ∀ a b, ‖A a b‖ ≤ 1 := fun A hA a b => by
      have e : A a b = (A - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
      rw [e]
      refine le_trans (um _ _) (max_le (hA a b) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨((hcmp k n).ko v κ).2 fun a b => ⟨int _ (fun a b => le_trans (h1 a b) (min_le_right _ _)) a b, int κ⁻¹.val h2 a b⟩,
      fun a b => le_trans (h1 a b) (min_le_left _ _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y := continuous_const.mul continuous_id
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have h1 : Filter.Tendsto (fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have := hc.tendsto x
      rwa [inv_mul_cancel] at this
    exact h1.eventually hnb
  filter_upwards [this] with y hy
  have := hF _ hy x
  simpa using this

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → LevelFunctionExtensionMeasurable := by
  intro _ _ _ hbas hcmp _ _ _ _ _ _ _ _ _ _ hlc _ _ _ _ _ _ k _ _ v n t f ht hf
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hloc := ljC hbas hcmp v n t f ht hf
  refine ⟨hloc.continuous, fun S _ => ?_⟩
  have hdet : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det := Continuous.matrix_det continuous_id
  have hU : IsOpen {x : Mx n (v.adicCompletion k) | IsUnit (of x)} := by
    have : {x : Mx n (v.adicCompletion k) | IsUnit (of x)} = (fun x : Mx n (v.adicCompletion k) => (of x).det) ⁻¹' {0}ᶜ := by
      ext x; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage hdet
  let σ : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} → GL (Fin n) (v.adicCompletion k) := fun x => x.2.unit
  have hσ : Continuous σ := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val) = fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val
    rw [e]
    refine Continuous.smul ((hdet.comp continuous_subtype_val).inv₀ fun x => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.2)
  have hV : IsOpen (Subtype.val '' (σ ⁻¹' (f ⁻¹' S))) := hU.isOpenMap_subtype_val _ ((hloc S).preimage hσ)
  have hsplit : ex0 f ⁻¹' S = Subtype.val '' (σ ⁻¹' (f ⁻¹' S)) ∪ (if (0 : ℂ) ∈ S then {x : Mx n (v.adicCompletion k) | IsUnit (of x)}ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases h : IsUnit (of x)
    · have e : ex0 f x = f h.unit := by simp only [ex0, dif_pos h]
      rw [e]
      constructor
      · intro hx; exact Or.inl ⟨h, hx⟩
      · rintro (⟨_, hx⟩ | hx)
        · exact hx
        · split_ifs at hx
          · exact absurd h hx
          · exact absurd hx (Set.notMem_empty _)
    · have e : ex0 f x = 0 := by simp only [ex0, dif_neg h]
      rw [e]
      constructor
      · intro hx; right; rw [if_pos hx]; exact h
      · rintro (⟨h', _⟩ | hx)
        · exact absurd h' h
        · by_contra h0; rw [if_neg h0] at hx; exact hx
  rw [hsplit]
  refine hV.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

end GeneralLinearForms.Proofs₂.ExtensionMeasurable
