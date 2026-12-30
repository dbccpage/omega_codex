import Gln.Functoriality.TensorProducts.JacquetIntegral.ArchimedeanLeadingTerms
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.B
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open UnitaryWhittaker.SectionKernelFamily (LL)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem leadingTerm_central_character {lN : Measure (ArchUnipotent K m)} {ν : Measure (ArchimedeanGL₃ K m)} {e l k} {c : Par K m} {W : ArchimedeanGL₃ K m → ℂ}
    (h : Lead lN ν e l k c W) (z : IdeleGroup₃ K) (g : ArchimedeanGL₃ K m) : W ((scA (ι := Fin m) z).1 * g) = cZ e l (bp k c) z * W g := by
  obtain ⟨Vv, r, t, V, O, cs, hV, rfl, ht, hWF, hdiv, -⟩ := h
  have cA : Continuous fun τ => Vv τ ((scA (ι := Fin m) z).1 * g) := (hV.hol _).continuous
  have cB : Continuous fun τ : ℂ => cZ e l (bp k (c + τ • (cs - c))) z * Vv τ g :=
    ((UnitaryWhittaker.ArchimedeanZetaAssembly.continuous_cZ e l z).comp (UnitaryWhittaker.ArchimedeanZetaAssembly.differentiable_blockParameter k (L := fun τ : ℂ => c + τ • (cs - c)) (by fun_prop)).continuous).mul
      (hV.hol _).continuous
  have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) cA cB fun τ hτ => by
    have t0 : τ ^ r * t ≠ 0 := mul_ne_zero (pow_ne_zero _ hτ) ht
    have a := hWF.cen (bp k (c + τ • (cs - c))) z g
    rw [hdiv, hdiv] at a
    refine mul_left_cancel₀ t0 ?_
    rw [a]; ring
  simpa using congrFun this 0

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem jacquetStandardMapOfLeadingTerm_proof : JacquetStandardMapOfLeadingTerm := by
  intro hA hJ hS hSp K _ _ n e l k c ω hn uω bk par hO hω
  obtain ⟨lN, hlN⟩ := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.exists_haarMeasure_archimedeanUnipotent K (n + 1)
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (ArchimedeanGL₃ K (n + 1)), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨J₀, ⟨f₀, hf₀, hJf₀⟩, hJ⟩ := hJ K (n + 1) e l k c lN ν hlN hν bk par n.succ_pos
  have hP : ∀ w, ∃ P : Submodule ℂ (GL (Fin (n + 1)) ℝ → ℂ), P.carrier = RealLocalBlockModule (e w) (k w) ((bp k c).1 w) ∧
      ArchimedeanWeilGroup.IsStandardRealParameter (fun M => M = P.carrier) (blockRealParameter (e w) (k w) (c.1 w)) := fun w => by
    obtain ⟨β, a, ε, h1, h2, h3, h4⟩ := hS (n + 1) (e w) (k w) (c.1 w) (bk w) (par w) (hO.1 w)
    exact ⟨realStandardModule β a ε, h4, β, a, ε, h1, h2, h3, rfl⟩
  choose P hP1 hP2 using hP
  let Q : CP K → Submodule ℂ (GL (Fin (n + 1)) ℂ → ℂ) := fun w => Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) (c.2 w i))
  have hQ1 : ∀ w, (Q w).carrier = principalSeriesKFinite fun i => chC (l w i) (c.2 w i) := fun w => (ArchimedeanWeilGroup.wAll.l1.1 ℂ (n + 1) _).2.1
  have hQ2 : ∀ w, ArchimedeanWeilGroup.IsStandardComplexParameter (fun M => M = (Q w).carrier) (prC (l w) (c.2 w)) := fun w =>
    ⟨fun i => (l w i, c.2 w i), hO.2 w, rfl, rfl⟩
  have hMi := hSp K (n + 1) e l k c lN ν hlN hν bk par P Q hP1 hQ1
  let 𝒲 : Set (ArchimedeanGL₃ K (n + 1) → ℂ) := {W | ∃ f x, IsKFiniteBlockSection e l k c f ∧ W = fun g => J₀ f (eI K (n + 1) * g * x)}
  let J : (ArchimedeanGL₃ K (n + 1) → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K (n + 1) → ℂ) := (LinearMap.funLeft ℂ ℂ (fun g => eI K (n + 1) * g)).comp J₀
  have hJa : ∀ F g, J F g = J₀ F (eI K (n + 1) * g) := fun F g => rfl
  refine ⟨P, Q, 𝒲, J, hP2, hQ2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, x, hf, rfl⟩ g
    exact ⟨f, g * x, hf, funext fun y => by simp only [SymplecticTransfer.rt, mul_assoc]⟩
  · rintro _ ⟨f, x, hf, rfl⟩
    obtain ⟨Vv, r, t, V, O, cs, hV, hV0, -⟩ := (hJ f hf).1
    rw [← hV0]
    exact (hV.cont 0).comp ((continuous_const.mul continuous_id).mul continuous_const)
  · rintro _ ⟨f, x, hf, rfl⟩ u hu g
    obtain ⟨Vv, r, t, V, O, cs, hV, hV0, -⟩ := (hJ f hf).1
    show J₀ f (eI K (n + 1) * (u * g) * x) = cb true u * J₀ f (eI K (n + 1) * g * x)
    rw [← hV0, UnitaryWhittaker.WhittakerTranslateFamily.eI_mul_mul_eq_conj_mul_eI_mul, hV.ne 0 _ (UnitaryWhittaker.ArchimedeanZetaAssembly.unipotent_conj_alternatingSign hu), UnitaryWhittaker.ArchimedeanZetaAssembly.cb_false_conj_eI_eq_cb_true hu]
  · rintro _ ⟨f, x, hf, rfl⟩ z g
    show J₀ f (eI K (n + 1) * ((scA (ι := Fin (n + 1)) z).1 * g) * x) = _ * J₀ f (eI K (n + 1) * g * x)
    rw [UnitaryWhittaker.WhittakerTranslateFamily.eI_mul_scalar_mul, leadingTerm_central_character (hJ f hf).1, hω]
  · obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 hJf₀
    exact ⟨_, ⟨f₀, (eI K (n + 1))⁻¹ * g₀, hf₀, rfl⟩, by simpa using h₀⟩
  · rintro _ ⟨f, x, hf, rfl⟩
    by_cases h0 : J₀ f = 0
    · refine ⟨0, fun M => ⟨0, 0, fun t g _ => ?_⟩⟩
      simp [h0]
    · obtain ⟨Vv, r, t, V, O, cs, hV, hV0, -⟩ := (hJ f hf).1
      have cen : ∀ (z : IdeleGroup₃ K) g, Vv 0 ((scA (ι := Fin (n + 1)) z).1 * g) = ω.χ (z.1, 1) * Vv 0 g := fun z g => by
        rw [hV0, leadingTerm_central_character (hJ f hf).1, hω]
      obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 h0
      have F := UnitaryWhittaker.ArchimedeanZetaAssembly.whittakerRightTranslates_holds K n Vv ω hV uω cen ⟨g₀, by rw [hV0]; exact h₀⟩
      have := F.bd _ ⟨x, rfl⟩
      rwa [hV0] at this
  · exact fun F hF => ⟨F, 1, (hMi F).1 hF, funext fun g => by rw [hJa, mul_one]⟩
  · intro F hF κ hκ
    funext g
    rw [hJa, (hJ F ((hMi F).1 hF)).2.1 κ hκ]
    simp only [SymplecticTransfer.rt, hJa, mul_assoc]
  · have key : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin (n + 1)) 𝕜 →* RamanujanSelberg.GK K (n + 1)) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
        (Y : ArchimedeanMatrixAlgebra₂ K (n + 1)), (∀ t, j (matrixExpGL X t) = ((RankinSelbergTheory.S1.eX Y t, 1) : RamanujanSelberg.GK K (n + 1))) → ∀ F ∈ ArchimedeanTensorSubmodule P Q,
        Der j X (J F) (J (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F)) := by
      intro 𝕜 _ j X Y hY F hF
      obtain ⟨f', h1, h2⟩ := (hJ F ((hMi F).1 hF)).2.2 ⟨Y, Submodule.mem_top⟩
      have e : lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F = f' := funext fun g => by
        have : (fun t : ℝ => F (g * ((MonoidHom.fst _ _).comp j) (matrixExpGL X t))) =
            fun t => F (g * (LL K (n + 1)).ex ⟨Y, Submodule.mem_top⟩ t) := funext fun t => by
          rw [MonoidHom.comp_apply, hY]; rfl
        rw [lieDerivativeAlong, this]
        exact (h1 g).deriv
      intro g
      rw [e]
      have := h2 (eI K (n + 1) * g)
      rw [hJa]
      convert this using 1
      funext t
      rw [hJa, hY, mul_assoc]; rfl
    have fl := AutomorphicRepComparison.DeterminantTwist₂.flow (K := K) (n := n + 1)
    exact ⟨fun w X => let ⟨Y, hY⟩ := fl.1 w X; key _ X Y hY,
      fun w => ⟨fun X => let ⟨Y, hY⟩ := (fl.2 w).1 X; key _ X Y hY, fun X => let ⟨Y, hY⟩ := (fl.2 w).2 X; key _ X Y hY⟩⟩
  · refine ⟨f₀, (hMi f₀).2 hf₀, fun h => hJf₀ (funext fun g => ?_)⟩
    have := congrFun h ((eI K (n + 1))⁻¹ * g)
    rw [hJa] at this
    simpa using this
  · refine hA K n e l k c lN ν 𝒲 hn hlN hν bk par fun W hW => ?_
    obtain ⟨f, x, hf, rfl⟩ := hW
    exact ⟨J₀ f, x, (hJ f hf).1, rfl⟩
end FontaineMazurTheory.J.B
namespace FontaineMazurTheory
theorem J.jacquetStandardMapOfLeadingTerm_holds : J.JacquetStandardMapOfLeadingTerm := J.B.jacquetStandardMapOfLeadingTerm_proof
end FontaineMazurTheory
