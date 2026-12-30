import Mathlib
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.JacobsonDensity
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ModelComparison
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.UnitaryIrreducible
import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ComplexMaximalSubmodule
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ImagesFinitelyGenerated
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.Statements.RealGroups.StandardModules.Radical
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.Slices
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.OperatorFamilies
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.TensorProducts
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.FiniteAverage
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Hypotheses
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.Casimir
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.TranslationTuples
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.Multipliers
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.PolynomialDensity
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.ProductSlices
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.RegularCase
import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.TwoBlockReduction
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.Pairing
import Gln.Functoriality.Statements.RealGroups.StandardModules.EqualExponents
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.DualCoefficients
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.GraphLimits
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.BlockExchange
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.GeneralCase
section
open scoped Classical
noncomputable section
namespace InducedModule.JacobsonDensityTensor
variable {A L Y : Type} [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L] [Module A L] [IsScalarTower ℂ A L]
  [AddCommGroup Y] [Module ℂ Y] [Module A Y] [IsScalarTower ℂ A Y]

theorem spanRange [IsSimpleModule A L] (hS : ∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) (F : Finset (L →ₗ[A] Y)) :
    ∀ α : L →ₗ[A] Y, LinearMap.range α ≤ ⨆ β ∈ F, LinearMap.range β →
      α ∈ Submodule.span ℂ (F : Set (L →ₗ[A] Y)) := by
  induction F using Finset.induction_on with
  | empty =>
    intro α h
    have : α = 0 := by
      have h0 : LinearMap.range α = ⊥ := by simpa using h
      exact LinearMap.range_eq_bot.1 h0
    simp [this]
  | insert β F hβ ih =>
    intro α h
    set W := ⨆ γ ∈ F, LinearMap.range γ with hW
    have h' : LinearMap.range α ≤ LinearMap.range β ⊔ W := by
      rw [Finset.iSup_insert] at h; exact h
    let q : L →ₗ[A] Y ⧸ W := W.mkQ ∘ₗ β
    rcases LinearMap.injective_or_eq_zero q with hinj | hq
    · have hr : ∀ x, W.mkQ (α x) ∈ LinearMap.range q := fun x => by
        have hx : α x ∈ LinearMap.range β ⊔ W := h' ⟨x, rfl⟩
        obtain ⟨y, ⟨z, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 hx
        refine ⟨z, ?_⟩
        change W.mkQ (β z) = _
        rw [← e, map_add, (Submodule.Quotient.mk_eq_zero W).2 hw |> fun t => show W.mkQ w = 0 from t, add_zero]
      let e := LinearEquiv.ofInjective q hinj
      let t : L →ₗ[A] L := e.symm.toLinearMap ∘ₗ (W.mkQ ∘ₗ α).codRestrict (LinearMap.range q) hr
      have ht : ∀ x, q (t x) = W.mkQ (α x) := fun x => by
        have := e.apply_symm_apply ((W.mkQ ∘ₗ α).codRestrict (LinearMap.range q) hr x)
        exact congrArg Subtype.val this
      obtain ⟨c, hc⟩ := hS t
      let δ : L →ₗ[A] Y := α - c • β
      have hδ : LinearMap.range δ ≤ ⨆ γ ∈ F, LinearMap.range γ := by
        rintro _ ⟨x, rfl⟩
        have h1 := ht x
        rw [hc x] at h1
        have h2 : W.mkQ (α x - c • β x) = 0 := by
          rw [map_sub, ← h1]
          change W.mkQ (β (c • x)) - _ = 0
          rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, sub_self]
        exact (Submodule.Quotient.mk_eq_zero W).1 h2
      have e2 : α = δ + c • β := by simp [δ]
      rw [e2]
      refine Submodule.add_mem _ (Submodule.span_mono ?_ (ih δ hδ)) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · simp
      · simp
    · have hb : LinearMap.range β ≤ W := by
        rintro _ ⟨x, rfl⟩
        have : q x = 0 := by rw [hq]; rfl
        exact (Submodule.Quotient.mk_eq_zero W).1 this
      exact Submodule.span_mono (by simp) (ih α (h'.trans (sup_le hb le_rfl)))

theorem memSpan [IsSimpleModule A L] (hS : ∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) (𝓗 : Set (L →ₗ[A] Y))
    (hT : (⨆ α ∈ 𝓗, LinearMap.range α) = ⊤) (α : L →ₗ[A] Y) : α ∈ Submodule.span ℂ 𝓗 := by
  have := IsSimpleModule.nontrivial A L
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have h1 : α x ∈ ⨆ i : 𝓗, LinearMap.range i.1 := by
    rw [← iSup_subtype' (f := fun a _ => LinearMap.range a) , hT]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 h1
  have h2 : α x ∈ ⨆ β ∈ s.image Subtype.val, LinearMap.range β := by
    have hle : (⨆ i ∈ s, LinearMap.range i.1) ≤ ⨆ β ∈ s.image Subtype.val, LinearMap.range β :=
      iSup₂_le fun i hi => le_iSup₂_of_le i.1 (Finset.mem_image_of_mem _ hi) le_rfl
    exact hle hs
  have h3 : LinearMap.range α ≤ ⨆ β ∈ s.image Subtype.val, LinearMap.range β := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hx z
    simpa using Submodule.smul_mem _ a h2
  refine Submodule.span_mono ?_ (spanRange hS _ α h3)
  intro β hβ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hβ
  exact i.2

theorem allZ [IsSimpleModule A L] (hS : ∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) (𝓗 : Set (L →ₗ[A] Y))
    (hT : (⨆ α ∈ 𝓗, LinearMap.range α) = ⊤) (ZL : Submodule ℂ L) (Z : Submodule ℂ Y)
    (h3 : ∀ α ∈ 𝓗, ∀ x ∈ ZL, α x ∈ Z) (α : L →ₗ[A] Y) : ∀ x ∈ ZL, α x ∈ Z := by
  intro x hx
  induction memSpan hS 𝓗 hT α using Submodule.span_induction with
  | mem a ha => exact h3 a ha x hx
  | zero => simp
  | add a b _ _ ha hb => simpa using Z.add_mem ha hb
  | smul c a _ ha => simpa using Z.smul_mem c ha

theorem key {ι : Type} (ZL : Submodule ℂ L) (Z : Submodule ℂ Y) (B : Set A)
    (aZ : ∀ α : L →ₗ[A] Y, ∀ x ∈ ZL, α x ∈ Z)
    (hB : ∀ b ∈ B, (∀ x ∈ ZL, b • x ∈ ZL) ∧ ∀ y ∈ Z, b • y ∈ Z)
    (hU : ∀ U : Submodule ℂ L, ZL ≤ U → (∀ b ∈ B, ∀ x ∈ U, b • x ∈ U) → U = ZL ∨ U = ⊤)
    (hSc : ∀ T : L →ₗ[ℂ] L, (∀ x ∈ ZL, T x ∈ ZL) → (∀ b ∈ B, ∀ x, T (b • x) - b • T x ∈ ZL) →
      ∃ c : ℂ, ∀ x, T x - c • x ∈ ZL)
    (hW : ∀ W : Submodule A Y, (∀ y ∈ W, y ∈ Z) → W = ⊥)
    (b : ι → (L →ₗ[A] Y)) (hb : LinearIndependent ℂ b) (T : Finset ι) :
    ∀ c : ι → L, ∑ i ∈ T, b i (c i) ∈ Z → ∀ i ∈ T, c i ∈ ZL := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    intro c hc
    rw [Finset.sum_insert ha] at hc
    let Ψ : (L × (ι → L)) →ₗ[ℂ] Y := ((b a).restrictScalars ℂ).coprod
      (∑ i ∈ T, ((b i).restrictScalars ℂ) ∘ₗ LinearMap.proj i)
    have hΨ : ∀ x t, Ψ (x, t) = b a x + ∑ i ∈ T, b i (t i) := fun x t => by
      simp [Ψ, LinearMap.sum_apply]
    let G := Z.comap Ψ
    let U : Submodule ℂ L := G.map (LinearMap.fst ℂ L (ι → L))
    have hz : ZL ≤ U := fun x hx => ⟨(x, 0), by
      change Ψ (x, 0) ∈ Z
      rw [hΨ]; simpa using aZ _ x hx, rfl⟩
    have hs : ∀ b0 ∈ B, ∀ x ∈ U, b0 • x ∈ U := by
      rintro b0 h0 _ ⟨⟨x, t⟩, h, rfl⟩
      refine ⟨(b0 • x, fun i => b0 • t i), ?_, rfl⟩
      change Ψ _ ∈ Z
      have h' : Ψ (x, t) ∈ Z := h
      have := (hB b0 h0).2 _ h'
      rw [hΨ] at this ⊢
      simpa [smul_add, Finset.smul_sum] using this
    rcases hU U hz hs with e | e
    · have h1 : c a ∈ ZL := by
        rw [← e]
        exact ⟨(c a, c), by change Ψ _ ∈ Z; rw [hΨ]; exact hc, rfl⟩
      have h2 : ∑ i ∈ T, b i (c i) ∈ Z := by
        simpa using Z.sub_mem hc (aZ (b a) _ h1)
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact ih c h2 i hi
    · exfalso
      have surj : LinearMap.range ((LinearMap.fst ℂ L (ι → L)) ∘ₗ G.subtype) = ⊤ := by
        rw [LinearMap.range_comp, Submodule.range_subtype]; exact e
      obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ surj
      let Ti : ι → L →ₗ[ℂ] L := fun i => LinearMap.proj i ∘ₗ LinearMap.snd ℂ L (ι → L) ∘ₗ G.subtype ∘ₗ σ
      have hTi : ∀ x, b a x + ∑ i ∈ T, b i (Ti i x) ∈ Z := fun x => by
        have h1 : (σ x).1.1 = x := LinearMap.congr_fun hσ x
        have h2 : Ψ (σ x).1 ∈ Z := (σ x).2
        have h3 : (σ x).1 = (x, (σ x).1.2) := Prod.ext h1 rfl
        rw [h3, hΨ] at h2
        exact h2
      have hc2 : ∀ i ∈ T, ∃ d : ℂ, ∀ x, Ti i x - d • x ∈ ZL := fun i hi => by
        refine hSc (Ti i) (fun x hx => ?_) (fun b0 h0 x => ?_)
        · refine ih (fun j => Ti j x) ?_ i hi
          simpa using Z.sub_mem (hTi x) (aZ (b a) x hx)
        · refine ih (fun j => Ti j (b0 • x) - b0 • Ti j x) ?_ i hi
          have := Z.sub_mem (hTi (b0 • x)) ((hB b0 h0).2 _ (hTi x))
          simpa [map_sub, Finset.sum_sub_distrib, smul_add, Finset.smul_sum] using this
      choose! d hd using hc2
      let δ : L →ₗ[A] Y := b a + ∑ i ∈ T, d i • b i
      have hδ : ∀ x, δ x ∈ Z := fun x => by
        have h1 : ∑ i ∈ T, b i (Ti i x - d i • x) ∈ Z := Z.sum_mem fun i hi => aZ _ _ (hd i hi x)
        have := Z.sub_mem (hTi x) h1
        have e : δ x = b a x + ∑ i ∈ T, b i (Ti i x) - ∑ i ∈ T, b i (Ti i x - d i • x) := by
          simp [δ, LinearMap.sum_apply, map_sub, Finset.sum_sub_distrib, LinearMap.map_smul_of_tower]
          abel
        rw [e]; exact this
      have h0 : δ = 0 := LinearMap.range_eq_bot.1 (hW _ (by rintro _ ⟨x, rfl⟩; exact hδ x))
      have h1 : b a = -∑ i ∈ T, d i • b i := eq_neg_of_add_eq_zero_left h0
      refine hb.notMem_span_image (s := (T : Set ι)) (x := a) (by simpa using ha) ?_
      rw [h1]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

theorem repr (𝓗 : Set (L →ₗ[A] Y))
    (hT : (⨆ α ∈ 𝓗, LinearMap.range α) = ⊤) {ι : Type} (b : Module.Basis ι ℂ (L →ₗ[A] Y)) (y : Y) :
    ∃ c : ι →₀ L, y = ∑ i ∈ c.support, b i (c i) := by
  let Ψ : (ι →₀ L) →ₗ[A] Y := Finsupp.lsum ℕ fun i => b i
  have hΨ : ∀ c, Ψ c = ∑ i ∈ c.support, b i (c i) := fun c => by
    simp [Ψ, Finsupp.sum]
  have h1 : ∀ i x, b i x ∈ LinearMap.range Ψ := fun i x => ⟨Finsupp.single i x, by simp [Ψ]⟩
  have h2 : ∀ (α : L →ₗ[A] Y) x, α x ∈ LinearMap.range Ψ := fun α => by
    have hα : α ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    induction hα using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact h1 i
    | zero => intro x; simp
    | add a c _ _ ha hc => intro x; simpa using Submodule.add_mem _ (ha x) (hc x)
    | smul d a _ ha =>
      intro x
      have : (d • a) x = a (d • x) := by simp [LinearMap.map_smul_of_tower]
      rw [this]; exact ha _
  have h3 : LinearMap.range Ψ = ⊤ := top_le_iff.1 (hT ▸ iSup₂_le fun α _ => by
    rintro _ ⟨x, rfl⟩; exact h2 α x)
  obtain ⟨c, rfl⟩ : y ∈ LinearMap.range Ψ := h3 ▸ Submodule.mem_top
  exact ⟨c, hΨ c⟩

theorem main [IsSimpleModule A L] (ZL : Submodule ℂ L) (Z : Submodule ℂ Y) (B 𝒦 : Set A) (𝓗 : Set (L →ₗ[A] Y))
    (hS : ∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) (hT : (⨆ α ∈ 𝓗, LinearMap.range α) = ⊤)
    (h3 : ∀ α ∈ 𝓗, ∀ x ∈ ZL, α x ∈ Z)
    (hB : ∀ b ∈ B, (∀ x ∈ ZL, b • x ∈ ZL) ∧ ∀ y ∈ Z, b • y ∈ Z)
    (hU : ∀ U : Submodule ℂ L, ZL ≤ U → (∀ b ∈ B, ∀ x ∈ U, b • x ∈ U) → U = ZL ∨ U = ⊤)
    (hSc : ∀ T : L →ₗ[ℂ] L, (∀ x ∈ ZL, T x ∈ ZL) → (∀ b ∈ B, ∀ x, T (b • x) - b • T x ∈ ZL) →
      ∃ c : ℂ, ∀ x, T x - c • x ∈ ZL)
    (hW : ∀ W : Submodule A Y, (∀ y ∈ W, y ∈ Z) → W = ⊥) (hK : ∀ x : L, (∀ k ∈ 𝒦, k • x ∈ ZL) → x = 0)
    (V : Submodule A Y) (f : Y) (hf : ∀ k ∈ 𝒦, k • f ∈ V.restrictScalars ℂ ⊔ Z) : f ∈ V := by
  have aZ := allZ hS 𝓗 hT ZL Z h3
  have : IsSemisimpleModule A Y := isSemisimpleModule_of_isSemisimpleModule_submodule (s := 𝓗)
    (p := fun α => LinearMap.range α) (fun α _ => IsSemisimpleModule.range α) hT
  obtain ⟨V', hV⟩ := exists_isCompl V
  let p : Y →ₗ[A] Y := V'.subtype ∘ₗ Submodule.projectionOnto V' V hV.symm
  have hp : ∀ y, p y = 0 ↔ y ∈ V := fun y => by
    have : p y = 0 ↔ Submodule.projectionOnto V' V hV.symm y = 0 := by simp [p]
    rw [this, ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  let b := Module.Basis.ofVectorSpace ℂ (L →ₗ[A] Y)
  have K := key ZL Z B aZ hB hU hSc hW b b.linearIndependent
  have pZ : ∀ z ∈ Z, p z ∈ Z := fun z hz => by
    obtain ⟨c, rfl⟩ := repr 𝓗 hT b z
    have := K c.support c hz
    rw [map_sum]
    exact Z.sum_mem fun i hi => aZ (p ∘ₗ b i) _ (this i hi)
  obtain ⟨c, hc⟩ := repr 𝓗 hT b (p f)
  have h0 : ∀ i ∈ c.support, c i = 0 := fun i hi => by
    refine hK _ fun k hk => ?_
    refine K c.support (fun j => k • c j) ?_ i hi
    have h1 : k • p f ∈ Z := by
      obtain ⟨v, hv, z, hz, e⟩ := Submodule.mem_sup.1 (hf k hk)
      rw [← map_smul, ← e, map_add, (hp v).2 hv, zero_add]
      exact pZ z hz
    rw [hc, Finset.smul_sum] at h1
    simpa using h1
  rw [← hp, hc]
  exact Finset.sum_eq_zero fun i hi => by rw [h0 i hi, map_zero]
end InducedModule.JacobsonDensityTensor
end
end
section
namespace InducedModule
theorem absY : AbstractSimpleModuleCriterion := by
  intro A L Y _ _ _ _ _ _ _ _ _ _ _ ZL Z B 𝒦 𝓗 h1 h2 h3 h4 h5 h6 h7 h8 V f hf
  exact JacobsonDensityTensor.main ZL Z B 𝒦 𝓗 h1 h2 h3 h4 h5 h6 h7 h8 V f hf
end InducedModule
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ModelComparison₃
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open AutomorphicRepComparison
open RamanujanSelberg (GK IsAdelicModelComparison)
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm)
variable {F : Type} [Field F] [NumberField F] {r : ℕ} {m : Fin r → ℕ} {σ : ∀ i, Rep F (m i)}
theorem exp_of (hK : AutomorphicRepComparison.AutomorphicHypotheses) {e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n} (he : ∀ n, IsAdelicModelComparison (e n)) {π : ∀ i, Cusp F (Fin (m i))}
    (hm : ∀ i, 0 < m i) (hOf : ∀ i, IsFiniteVectorModuleOf (e _) (σ i) (π i)) {x : ℝ} (hx : ∀ i, (σ i).HasCentralExponent₃ x) (i) : HasDeterminantExponent (π i) x :=
  ((hK.of F (m i) (e _) (he _) (hm i) (σ i) (π i) (hOf i)).2.2.2.1 x).1 (hx i)
theorem core (hK : AutomorphicRepComparison.AutomorphicHypotheses) (hI : UnitaryInducedIrreducible) {e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n} (he : ∀ n, IsAdelicModelComparison (e n)) {π : ∀ i, Cusp F (Fin (m i))}
    (hm : ∀ i, 0 < m i) (hOf : ∀ i, IsFiniteVectorModuleOf (e _) (σ i) (π i)) {x : ℝ} (hx : ∀ i, (σ i).HasCentralExponent₃ x)
    (hU : ∀ w, RealUniqueMaximalSubmodule (∑ i, m i) (∑ i, (π i).parR w)) : LanglandsQuotient.IndIrr σ := by
  have hind := hK.e3 hK.e0 hK.e1 F r m e he σ π fun i =>
    (hK.of F (m i) (e _) (he _) (hm i) (σ i) (π i) (hOf i)).2.1
  have hIrr : IsIrreducibleAdelicSubquotient ⊥ (globalInducedModule π) := hI hK.sch F r m hm π x (exp_of hK he hm hOf hx) hU
  have H2 := hK.e2 hK.e0 F (∑ i, m i) (e _) (he _)
  have h0 := (ind0 F r m hm π).1
  refine ⟨pl (e _) (globalInducedModule π), ?_, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · have := (H2.2 ⊥ (globalInducedModule π)).2.1.2 hIrr
    rwa [Up.pullbackSubmodule_bot_eq_bot] at this
  · obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 hf
    exact (hind φ).2 ((h0 φ).1 hφ)
  · have hf' : f = (f ∘ (e _).symm) ∘ e _ := by
      funext g
      simp
    rw [hf'] at hf ⊢
    exact Up.mem_pullbackSubmodule_iff.2 ⟨_, (h0 _).2 ((hind _).1 hf), rfl⟩
theorem ofs (hK : AutomorphicRepComparison.AutomorphicHypotheses) {x : ℝ} (hc : ∀ i, (σ i).Cuspidal ∧ (σ i).HasCentralExponent₃ x) :
    ∃ (e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n) (π : ∀ i, Cusp F (Fin (m i))), (∀ n, IsAdelicModelComparison (e n)) ∧ ∀ i, IsFiniteVectorModuleOf (e _) (σ i) (π i) := by
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  choose π hπ using fun i => hK.dn F (m i) (e _) (he _) (σ i) (hc i).1
  exact ⟨e, π, he, hπ⟩
theorem abs_realParameter_sub_exponent_lt_half {π : ∀ i, Cusp F (Fin (m i))} (hm : ∀ i, 0 < m i) {x : ℝ} (hE : ∀ i, HasDeterminantExponent (π i) x) (w)
    (a) (ha : a ∈ ∑ i, (π i).parR w) : |a.2 - x| < 1 / 2 := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
  exact PrincipalSeriesImageFinGen.abs_real_exponent_sub_lt_half (hm i) (π i) (hE i) w hi
theorem embeddingParameter_real_place (re : RP F → ArchimedeanWeilGroup.RealParameter₃) (co : CP F → ArchimedeanWeilGroup.ComplexParameter₄) (w : RP F) : atK re co w.1.embedding = restrictRealParameterToComplex (re w) := by
  have hm : (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]
    exact w.2
  have e : (⟨_, hm⟩ : RP F) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [atK, dif_pos hm, e]
theorem wt_res {rec : LocalCorrespondence.Rec} (hK : AutomorphicRepComparison.AutomorphicHypotheses) {ψ : Fam F (∑ i, m i)} {k : Fld} [NumberField k] {s : k ≃+* F}
    {e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n} {π' : ∀ i, Cusp k (Fin (m i))} {π : ∀ i, Cusp F (Fin (m i))}
    (C : Iso.Ctx rec σ ψ s e π' π) (w : RP F) : ComplexEmbedding.IsReal w.1.embedding ∧
    ∀ b l t, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := ∑ i, m i) (ψ.inf w.1.embedding) b l t →
      restrictRealParameterToComplex (∑ i, (π i).parR w) = Finset.univ.val.map fun i => (l i, t i) := by
  refine ⟨InfinitePlace.isReal_iff.1 w.2, fun b l t hw => ?_⟩
  have h1 := ((hK.di.ex k F w.1.embedding (w.1.embedding.comp s.toRingHom) _ (sumParameterFamily fun i => famC (π' i))
    (Iso.real_iff s _)).2 _ (C.par.2 _)).2.2 b l t hw
  rw [(Iso.matchI_famS_of_ctx hK C).2 _, embeddingParameter_real_place] at h1
  exact h1
end InducedModule.ModelComparison₃
open InducedModule.ModelComparison₃ AutomorphicRepComparison in
theorem InducedModule.brI : InducedModule.BrI := by
  intro hK hMo hC hS hI
  refine ⟨?_, fun hR => ?_, fun hU => ?_, fun hU => ?_⟩
  · intro F _ _ _ r m σ x hc
    obtain ⟨e, π, he, hOf⟩ := ofs hK hc
    exact core hK hI he (fun i => (hc i).1.1) hOf (fun i => (hc i).2) fun w =>
      absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  · intro a ε rec hL F _ _ r m σ x ψ hψ hc
    obtain ⟨k, hk, s, e, π', π, C⟩ := Iso.exists_ctx₂ hMo hC hS hL hψ.1
    refine core hK hI C.isE (fun i => (C.lk i).cusp.1) C.of hψ.2 fun w => ?_
    obtain ⟨hr, hw⟩ := wt_res hK C w
    obtain ⟨b, l, t, hwt, h1, h2⟩ := hc _ hr
    exact umax_reg hR _ (hw b l t hwt) h1 h2
  · intro a ε rec hL F _ _ r m σ x ψ hψ hc
    obtain ⟨k, hk, s, e, π', π, C⟩ := Iso.exists_ctx₂ hMo hC hS hL hψ.1
    have hm := fun i => (C.lk i).cusp.1
    refine core hK hI C.isE hm C.of hψ.2 fun w => ?_
    obtain ⟨hr, hw⟩ := wt_res hK C w
    obtain ⟨b, l, t, hwt, hi⟩ := hc _ hr
    exact umax_all hU _ x (abs_realParameter_sub_exponent_lt_half hm (exp_of hK C.isE hm C.of hψ.2) w) (noRep (hw b l t hwt) fun i j h1 h2 =>
      hi i j h1 (congrArg Prod.fst h2) (congrArg Prod.snd h2))
  · intro F _ _ r m σ x hc
    obtain ⟨e, π, he, hOf⟩ := ofs hK hc
    have hm := fun i => (hc i).1.1
    exact core hK hI he hm hOf (fun i => (hc i).2) fun w =>
      umax_all hU _ x (abs_realParameter_sub_exponent_lt_half hm (exp_of hK he hm hOf fun i => (hc i).2) w) trivial
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
theorem simple_principalSeries_of_re_eq {n : ℕ} (e : Fin n → ℕ) (u : Fin n → ℂ) {x : ℝ} (h : ∀ a, (u a).re = x) : InducedModule.Simp (PrincipalSeriesSubmodule₂ (ch e u)) :=
  ⟨principalSeries_ne_bot e u, fun _ le gk => principalSeries_simple_of_re_eq h le gk⟩
theorem n_eq {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (c : InducedModule.Card β a) (r : β.r = 1) : n = 1 ∨ n = 2 := by
  have i0 : Fin β.r := ⟨0, by omega⟩
  have s (x : Fin n) : β.blk x = i0 := Fin.ext (by have := (β.blk x).2; have := i0.2; omega)
  have h := c i0
  have e : Fintype.card (β.B i0) = n := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv s)]; simp
  rw [e] at h
  have d : ∀ y : SymmetricPowerDeduction.RI, y.dim = 1 ∨ y.dim = 2 := fun y => by rcases y with q | q <;> simp [SymmetricPowerDeduction.RI.dim]
  have := d (a i0).1
  omega
end InducedModule.DiscreteSeriesFourierCoeff
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D InducedModule.DiscreteSeriesFourierCoeff
theorem dIrr : InducedModule.OneBlockAndEqualRealPartSimple := by
  refine ⟨fun n β a ε c r => ?_, fun n e u h => ?_⟩
  · rw [InducedModule.Flat.standardModule_eq_discreteSubmodule c ε]
    have gd := InducedModule.Flat.good c ε
    obtain rfl | rfl := n_eq c r
    · have : PD (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2) (InducedModule.Flat.AA β) (InducedModule.Flat.kap β a) =
          PrincipalSeriesSubmodule₂ (ch (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2)) := by
        refine _root_.le_antisymm (fun f h => h.1) fun f h => ⟨h, fun q => ?_⟩
        have := q.h; have := q.a.2; have := q.b.2; omega
      rw [this]
      exact simple_principalSeries_of_re_eq _ _ (x := (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε 0).2.re) fun i => by rw [Subsingleton.elim i 0]
    · let p : Adj 2 := ⟨0, 1, rfl⟩
      have hp : p ∈ InducedModule.Flat.AA β := Fin.ext (by
        have := (β.blk 0).2; have := (β.blk 1).2; omega)
      refine ⟨discreteSubmodule_ne_bot gd hp (principalSeries_ne_bot _ _), fun N le gk => ?_⟩
      by_cases z : N = ⊥
      · exact .inl z
      · obtain ⟨f, hf, y⟩ := (Submodule.ne_bot_iff _).1 z
        exact .inr (eq_discreteSubmodule_of_isGK_of_ne_zero gd hp le gk hf y)
  · rcases Nat.eq_zero_or_pos n with rfl | l
    · exact simple_principalSeries_of_re_eq e u (x := 0) fun a => a.elim0
    · exact simple_principalSeries_of_re_eq e u (x := (u ⟨0, l⟩).re) fun a => h a _
end InducedModule
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.IsotypicSpan
open InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
variable {π : ∀ i, Cusp K (Fin (m i))} (h : ∀ i, 0 < m i) {P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
variable (hE : Env J R) (hG : Grp) (hI : InducedModuleBasicProperties) (hF : SmoothKFiniteClosure₂)
include hE hG hI hF
theorem spanZ (hS : IndSt) (hX : InducedSectionExtension) (hA : AveragingAwayFromPlace) (hP : ∀ i, IsGK (P i)) (s : Spn J π (tn (β := blks h) P)) :
    globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ T, IsArchimedeanModuleMap (J _) (BlockInducedSubmodule h (tn (β := blks h) P)) (globalInducedModule π) T ∧
      (∀ F ∈ BlockInducedSubmodule h (tn (β := blks h) P), LeviRestrictionMap h F = 0 → ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧
      φ ∈ (BlockInducedSubmodule h (tn (β := blks h) P)).map T} := fun f hf => by
  obtain ⟨N, φ, Q, q, e⟩ := hA K r m h π 𝕜 J R _ hE.plc f hf
  choose ι _ W F w e' using fun a => span1 h hE hG hI hF hP s (q a).1
  choose T t e'' using fun a b => exTh h hE (q a).2 hG hI hF hX (w a b).1 hS s (gkI (β := blks h) (blockOrderIso h) hP)
  have : f = ∑ a, ∑ b, T a b (F a b) :=
    sub_eq_zero.1 ((hI K r m h π).2.2.2.1 _ (sub_mem hf (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      (t a b _ (w a b).2).1)) fun k hk => by
      refine (congrArg slc ((rtL k).map_sub _ _)).trans ?_
      rw [map_sub, sub_eq_zero]
      refine (e k hk).trans ?_
      simp only [map_sum, e' _ _ (hE.plc.kR _ k hk)]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (e'' a b _ (w a b).2 k hk).symm)
  rw [this]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.subset_span ⟨T a b, t a b, fun G hG0 z0 k hk r1 => ?_, _, (w a b).2, rfl⟩
  rw [e'' a b G hG0 k hk, r1, show rt (1 : GLn _ 𝕜) G = G from funext fun g => by simp [rt], z0, map_zero, map_zero]
theorem induced_le_span_images (hS : IndSt) (hX : InducedSectionExtension) (hA : AveragingAwayFromPlace) (u : ∀ n, 0 < n → ∀ π : Cusp K (Fin n), ∀ P, IsGK P → Maps (J n) P π.1 →
    π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (J n) P π.1 T ∧ (∀ f ∈ P, T f ∈ π.fin) ∧ φ ∈ P.map T})
    (π : ∀ i, Cusp K (Fin (m i))) (P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)) (p : ∀ i, IsGK (P i) ∧ Maps (J _) (P i) (π i).1) :
    globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ T, IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)) (globalInducedModule π) T ∧
      (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P), E (β := blks h) (blockOrderIso h) F = 0 →
        ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧
      φ ∈ (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)).map T} :=
  spanZ h hE hG hI hF hS hX hA (fun i => (p i).1)
    (spn (h := h) hE (fun i => (p i).1) fun i => u _ (h i) (π i) _ (p i).1 (p i).2)
end InducedModule.IsotypicSpan
namespace InducedModule
open IsotypicSpan ArchimedeanSpan
open AutomorphicRepresentationsGL (jR jC)
theorem infS2 : ArchimedeanInducedSpanning := by
  intro K _ _ r m h π
  have hE := env (K := K) finC placeStructure_holds
  refine ⟨fun w => ?_, fun w => ?_⟩
  · exact induced_le_span_images (J := fun _ => jR w) (R := fun _ => pRe w) h (hE.1 w) grp ind0 finC indSt gExt averagingAwayFromPlace₂
      (fun n hn π => (AutomorphicRepComparison.u6 K n hn π).2.1 w) π
  · exact induced_le_span_images (J := fun _ => jC w) (R := fun _ => complexPlaceProjection w) h (hE.2 w) grp ind0 finC indSt gExt averagingAwayFromPlace₂
      (fun n hn π => ((AutomorphicRepComparison.u6 K n hn π).2.2 w).1) π
end InducedModule
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LocalUniqueMaximal
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (HasDeterminantExponent)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem exists_irreducible_real_component {n : ℕ} (π : Cusp K (Fin n)) (w : RP K) : ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ Maps (jR w) M π.1 := by
  obtain ⟨M, -, i, k⟩ := LocalHarmonicAnalysis.Lr.exists_irrGK_maps_iff_real_place π w
  exact ⟨M, i, (k _ i.1).2 (RankinSelbergTheory.UnitaryExponents.maps_refl i)⟩
theorem exists_irreducible_complex_component {n : ℕ} (π : Cusp K (Fin n)) (w : CP K) : ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ Maps (jC w) M π.1 := by
  obtain ⟨M, -, i, k⟩ := LocalHarmonicAnalysis.Lr.coreC π w
  exact ⟨M, i, (k _ i.1).2 (RankinSelbergTheory.UnitaryExponents.maps_refl i)⟩
theorem locR (hI : InductionInStages₂) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (w : RP K)
    (hU : RealUniqueMaximalSubmodule (∑ i, m i) (∑ i, (π i).parR w)) : ∃ M, ArchimedeanLocalData h π (fun _ => jR w) M := by
  choose M hM using fun i => exists_irreducible_real_component (π i) w
  choose γ a ε hC hA hφ hm using fun i => (LocalHarmonicAnalysis.Lr.parR_comp LocalHarmonicAnalysis.locAll.2.1 (hM i) _).2 rfl
  obtain ⟨γ', s, hC', ho, hid⟩ := hI.2 _ (blks h) m (blockOrderIso h) γ a ε hC
  have gP : ∀ i, IsGK (realStandardModule (γ i) (a i) (ε i)) := fun i => AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span _ _ _ ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
  obtain ⟨-, Φ, hΦ, on⟩ := LocalHarmonicAnalysis.Lr.P.ind_onto (β := blks h) (m := m) (blockOrderIso h)
    (P := fun i => realStandardModule (γ i) (a i) (ε i)) (M := M) gP (fun i => (hM i).1) hm
  rw [LocalHarmonicAnalysis.Lr.P.ind_eq, LocalHarmonicAnalysis.Lr.P.ind_eq, hid] at hΦ on
  refine ⟨M, fun i => hM i, realInducingCharacter γ' (fun t => a (s t).1 (s t).2) (fun t => ε (s t).1 (s t).2),
    realStandardModule γ' (fun t => a (s t).1 (s t).2) (fun t => ε (s t).1 (s t).2), Φ, ?_,
    AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span _ _ _ ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard, hU _ _ _ hC' ?_, hΦ, on⟩
  · rw [← AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite]
    exact Submodule.span_mono fun f hf => hf.1
  · rw [InducedModule.PrincipalSeriesImageFinGen.map_sigma s a]
    exact Finset.sum_congr rfl fun i _ => (hφ i).symm
theorem exists_local_data_complex_place (hI : InductionInStages₂) (hU : ComplexUniqueMaximalSubmodule) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) {x : ℝ} (hE : ∀ i, HasDeterminantExponent (π i) x)
    (w : CP K) : ∃ M, ArchimedeanLocalData h π (fun _ => jC w) M := by
  choose M hM using fun i => exists_irreducible_complex_component (π i) w
  choose a hA hφ hm using fun i => (LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps LocalHarmonicAnalysis.locAll.2.1 (hM i) _).2 rfl
  let s : Fin (∑ i, m i) ≃ Σ i, Fin (m i) := finSigmaFinEquiv.symm
  let a' : Fin (∑ i, m i) → ℤ × ℂ := fun t => a (s t).1 (s t).2
  have key : ∀ p, a' (finSigmaFinEquiv p) = a p.1 p.2 := fun p => by
    show a (s _).1 (s _).2 = _
    rw [show s (finSigmaFinEquiv p) = p from Equiv.symm_apply_apply _ _]
  have hid := hI.1 ℂ _ (blks h) m (blockOrderIso h) (fun t => chC (a' t).1 (a' t).2) fun t => by simp [chC]
  have e : ∀ i, (PrincipalSeriesSubmodule₂ fun b => chC (a' (blockOrderIso h i b).1).1 (a' (blockOrderIso h i b).1).2) = PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2 := fun i => by
    congr 1
    funext b
    rw [ords_val_eq_finSigmaFinEquiv, key]
  simp only [e] at hid
  have gP : ∀ i, IsGK (PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2) := fun i => InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂
  have hm' : ∀ i, Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2) (M i) := fun i => by
    rw [← AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite]; exact hm i
  obtain ⟨-, Φ, hΦ, on⟩ := LocalHarmonicAnalysis.Lr.P.ind_onto (β := blks h) (m := m) (blockOrderIso h)
    (P := fun i => PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2) (M := M) gP (fun i => (hM i).1) hm'
  rw [LocalHarmonicAnalysis.Lr.P.ind_eq, LocalHarmonicAnalysis.Lr.P.ind_eq, hid] at hΦ on
  refine ⟨M, fun i => hM i, fun t => chC (a' t).1 (a' t).2, PrincipalSeriesSubmodule₂ fun t => chC (a' t).1 (a' t).2, Φ, le_rfl, InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂, hU _ a' fun t t' _ => ?_, hΦ, on⟩
  have B : ∀ t, |(a' t).2.re - x| < 1 / 2 := fun t => InducedModule.PrincipalSeriesImageFinGen.abs_re_complex_param_sub_lt_half (h _) (π (s t).1) (hE _) w (by
    rw [hφ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  have b1 := abs_lt.1 (B t)
  have b2 := abs_lt.1 (B t')
  linarith [b1.1, b2.2]
end InducedModule.LocalUniqueMaximal
namespace InducedModule
theorem localUniqueMaximalImplication_holds : LocalUniqueMaximalImplication := fun hI hU K _ _ r m h π x hE hR =>
  ⟨fun w => LocalUniqueMaximal.locR hI h π w (hR w), fun w => LocalUniqueMaximal.exists_local_data_complex_place hI hU h π hE w⟩
end InducedModule
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSimplicity
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepresentationsGL.Loc (lD)
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E rt_mem_inducedFromLevi Id_E)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem map_lieDeriv_of_isLieCompactModuleMap {n : ℕ} {P L : Submodule ℂ (GLFunction n 𝕜)} {Φ} (h : IsGKModuleMap (.id _) P L Φ) {f} (hf : f ∈ P) (X) :
    Φ (lD X f) = lD X (Φ f) := funext fun g => ((h f hf).2.2 X g).deriv.symm
theorem main (hT : TensorProductSimple) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) {J : ∀ n, GLn n 𝕜 →* GK K n}
    {R : ∀ n, GK K n →* GLn n 𝕜} (pl : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (ne : globalInducedModule π ≠ ⊥)
    (B : Fa K (∑ i, m i) →ₗ⋆[ℂ] Fa K (∑ i, m i) →ₗ[ℂ] ℂ) (pos : PosOn (globalInducedModule π) B)
    (iv : ∀ k ∈ StandardMaximalCompactAdelic K _, ∀ a ∈ globalInducedModule π, ∀ b ∈ globalInducedModule π, B (rt k a) (rt k b) = B a b)
    (lie : ∀ X, ∃ c : ℂ, ∀ a ∈ globalInducedModule π, ∀ b ∈ globalInducedModule π, B (lieDerivativeAlong (J _) X a) b + B a (lieDerivativeAlong (J _) X b) = c * B a b)
    (M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜))
    (sp : globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ T,
      IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) (globalInducedModule π) T ∧
      (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), E (β := blks h) (blockOrderIso h) F = 0 →
        ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧ φ ∈ (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)).map T})
    (hD : ArchimedeanLocalData h π J M) : Simp (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) := by
  obtain ⟨hM, χ, P, Φ, le, gP, ⟨Q, lt, gQ, mx⟩, hΦ, on⟩ := hD
  have ex : ∃ T, IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) (globalInducedModule π) T ∧
      (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), E (β := blks h) (blockOrderIso h) F = 0 →
        ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧
      ∃ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), T F ≠ 0 := by
    by_contra c
    refine ne (le_bot_iff.1 (sp.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨T, a, b, F, hF, rfl⟩
    by_contra z
    exact c ⟨T, a, b, F, hF, z⟩
  obtain ⟨T, hA, hE, F, hF, F0⟩ := ex
  have tm : ∀ b ∈ P, T (Φ b) ∈ globalInducedModule π := fun b hb => (hA _ (hΦ b hb).1).1
  have z : ∀ b ∈ Q, (T ∘ₗ Φ) b = 0 := eq_zero_on_radical_of_invariant_form χ le gP lt gQ mx (T ∘ₗ Φ) B
    (fun b hb e => by
      by_contra c
      have := pos.2 _ (tm b hb) c
      rw [show B (T (Φ b)) (T (Φ b)) = 0 from e] at this
      simp at this)
    (fun k hk a ha b hb => by
      simp only [LinearMap.comp_apply]
      rw [(hΦ a ha).2.1 k hk, (hΦ b hb).2.1 k hk, MonoidHom.id_apply, (hA _ (hΦ a ha).1).2.1 k hk,
        (hA _ (hΦ b hb).1).2.1 k hk, iv _ (pl.kJ _ k hk) _ (tm a ha) _ (tm b hb)])
    (fun X => let ⟨c, hc⟩ := lie X; ⟨c, fun a ha b hb => by
      simp only [LinearMap.comp_apply]
      rw [map_lieDeriv_of_isLieCompactModuleMap hΦ ha, map_lieDeriv_of_isLieCompactModuleMap hΦ hb, (hA _ (hΦ a ha).1).2.2 X, (hA _ (hΦ b hb).1).2.2 X, hc _ (tm a ha) _ (tm b hb)]⟩)
  have qL : Q.map Φ ≤ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M) := by
    rintro _ ⟨f, hf, rfl⟩; exact (hΦ f (lt.le hf)).1
  have gq : IsGK (Q.map Φ) := by
    rintro _ ⟨f, hf, rfl⟩
    have a := hΦ f (lt.le hf)
    exact ⟨a.1.1, a.1.2.1, fun k hk => ⟨_, (gQ f hf).2.2.1 k hk, a.2.1 k hk⟩,
      fun X => ⟨_, (gQ f hf).2.2.2 X, map_lieDeriv_of_isLieCompactModuleMap hΦ (lt.le hf) X⟩⟩
  rcases E_alt (β := blks h) hT (fun i => (hM i).1) qL gq with e | e
  · refine ⟨fun c => F0 (by rw [c] at hF; rw [show F = 0 from hF, map_zero]), fun N hN gN => ?_⟩
    have gN' : IsGK (P ⊓ N.comap Φ) := fun f hf => ⟨(gP f hf.1).1, (gP f hf.1).2.1, fun k hk => ⟨(gP f hf.1).2.2.1 k hk, by
        show Φ _ ∈ N
        rw [(hΦ f hf.1).2.1 k hk]; exact (gN _ hf.2).2.2.1 k hk⟩, fun X => ⟨(gP f hf.1).2.2.2 X, by
        show Φ (lD X f) ∈ N
        rw [map_lieDeriv_of_isLieCompactModuleMap hΦ hf.1]; exact (gN _ hf.2).2.2.2 X⟩⟩
    by_cases c : P ⊓ N.comap Φ = P
    · refine .inr (le_antisymm hN fun y hy => ?_)
      obtain ⟨f, hf, rfl⟩ := on y hy
      rw [← c] at hf
      exact hf.2
    · refine .inl (le_bot_iff.1 fun y hy => ?_)
      obtain ⟨f, hf, rfl⟩ := on y (hN hy)
      exact e ▸ Submodule.mem_map_of_mem (mx _ (lt_of_le_of_ne inf_le_left c) gN' ⟨hf, hy⟩)
  · have k1 : ∀ G ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T G)) = 0 :=
      fun G hG k hk e1 => by
        have := Id_E hG
        rw [← e] at this
        obtain ⟨_, ⟨f, hf, rfl⟩, ef⟩ := this
        have := hE (G - Φ f) (sub_mem hG (hΦ f (lt.le hf)).1) (by rw [map_sub, ef, sub_self]) k hk e1
        rwa [map_sub, show T (Φ f) = 0 from z f hf, sub_zero] at this
    refine (F0 ((asI0 grp finC K r m h π).2.2.2.1 _ (hA F hF).1 fun k hk => ?_)).elim
    have hc := pl.kR _ k hk
    have := k1 _ (rt_mem_inducedFromLevi hF hc) (k * (J _ (R _ k))⁻¹) (mul_mem hk (inv_mem (pl.kJ _ _ hc)))
      (by rw [map_mul, map_inv, pl.sec, mul_inv_cancel])
    rwa [(hA F hF).2.1 _ hc, AutomorphicRepComparison.InvariantPairing.rightTranslate_rightTranslate₉, inv_mul_cancel_right] at this
end InducedModule.ArchimedeanSimplicity
namespace InducedModule
theorem asSa : AsSa := fun hT hS hF K _ _ r m h π x hx ne => by
  obtain ⟨B, pos, iv, lie⟩ := hF K r m h π x hx
  have s := hS K r m h π
  exact ⟨fun w M d => ArchimedeanSimplicity.main hT h π ((placeStructure_holds K).1.1 w) ne B pos iv (lie.1 w) M
      (s.1 w M fun i => ⟨(d.1 i).1.1, (d.1 i).2⟩) d,
    fun w M d => ArchimedeanSimplicity.main hT h π ((placeStructure_holds K).1.2 w) ne B pos iv (lie.2 w) M
      (s.2 w M fun i => ⟨(d.1 i).1.1, (d.1 i).2⟩) d⟩
end InducedModule
end
end
section
namespace InducedModule
theorem irrI (a : AutomorphicRepComparison.A2I) : UnitaryInducedIrreducible := inducedIrreducibleImplication_holds a tensor_simple_holds (localUniqueMaximalImplication_holds induction_in_stages complex_principalSeries_unique_maximal)
  (asSa tensor_simple_holds infS2 (invariantFormImplication_holds grp finC placeStructure_holds ind0 indSt tensorPeterssonFormExists_holds)) (asSta absY tensor_simple_holds infS2) (asStf absY) sphericalOutsideVectors_holds
end InducedModule
end
section
namespace InducedModule
theorem bridgeOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LanglandsQuotient.IrrComplex ∧ (PeelableUniqueMaximalSubmodule → LanglandsQuotient.IrrRegular) ∧ (UniqueIrreducibleQuotients NoRep → LanglandsQuotient.IrrMultFree) ∧
    (UniqueIrreducibleQuotients (fun _ => True) → LanglandsQuotient.IrrAll) :=
  brI (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) AutomorphicRepComparison.models (AutomorphicRepComparison.cuspidalModelLifting_holds (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG)) (AutomorphicRepComparison.formalSumModelLifting_holds (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG)) (irrI IsobaricSumTheory.a2I)
theorem irrComplexOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LanglandsQuotient.IrrComplex := (bridgeOf hG).1
end InducedModule
end
section
namespace InducedModule
theorem langlandsLemmaTwoBlocks_holds : LanglandsLemmaTwoBlocks := asLqs evOn tensorUniqueMaximalStable_holds umO
theorem regU : PeelableUniqueMaximalSubmodule := regularUniqueQuotientImplication_holds (translationCoreImplication_holds casimirScalarAction_holds) principalSeriesMultipliers_holds evOn umO dIrr langlandsLemmaTwoBlocks_holds
theorem irrRegularOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LanglandsQuotient.IrrRegular := (bridgeOf hG).2.1 regU
end InducedModule
end
section
namespace InducedModule
theorem limZ : SubmoduleCoefficientsNoLeadingTerm := langlands_lemma_of_two_block_reduction evOn tensorUniqueMaximalStable_holds umO
theorem simD : SimpleOfHermitianDualSimple := asSd pairg
theorem ontoA : StandardModulePermutationOnto := blockExchangeOntoImplication_holds discreteSeriesSignFlip_holds (twoBlockExchangeOfSimplicity_holds regU dIrr simD (asTw dIrr limZ) blockSwapLimit_holds discreteSeriesSignFlip_holds)
theorem uAll_of (H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop) (h : ∀ φ ψ, ψ ≤ φ → H φ → H ψ) (t : TemperedIrreducibility H) : UniqueIrreducibleQuotients H :=
  (uniqueQuotientImplication_holds regU langlandsLemmaTwoBlocks_holds simD discreteSeriesSignFlip_holds ontoA).2 H h t
theorem uniqueMaximal_of_no_repetition : UniqueIrreducibleQuotients NoRep := uAll_of _ (fun _ _ l h a m r =>
  (Multiset.count_le_of_le a l).trans (h a (Multiset.mem_of_le l m) r)) (uniqueQuotientImplication_holds regU langlandsLemmaTwoBlocks_holds simD discreteSeriesSignFlip_holds ontoA).1
theorem irrMultFreeOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LanglandsQuotient.IrrMultFree := (bridgeOf hG).2.2.1 uniqueMaximal_of_no_repetition
end InducedModule
end
