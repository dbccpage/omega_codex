import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.AdjointKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw continuous_weighted)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

structure Cx (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ) (L : ι → List CharacterEntry) : Prop where
  haar : μ.IsAddHaarMeasure
  nu : NuK ν
  tr : ∀ v ∈ 𝒱, ∀ y, RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) v ∈ 𝒱
  tc : ∀ v ∈ 𝒱, Continuous fun o : ι → GL (Fin n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v)
  cn : ∀ i, ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L i), Continuous φ
  rt : ∀ i, ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L i), ∀ g, (fun y => φ (y * g)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L i)
  inv : ∀ φ : ι → GL (Fin n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) → ∀ v ∈ 𝒱, ∀ (i : ι) (g : GL (Fin n) 𝕜), TranslateFunctionalIntegral ν A τ φ (RepresentationAtInfinitePlace A i g v) = TranslateFunctionalIntegral ν A τ (Function.update φ i fun y => φ i (y * g⁻¹)) v
  bd : ∃ (N : ℕ) (C : ℝ), ∀ v ∈ 𝒱, ∀ B, DerivativeWordsBound A N v B → ∀ (φ : ι → GL (Fin n) 𝕜 → ℂ) (B' : ι → ℝ), (∀ i, Continuous (φ i) ∧ ∀ o, IsUnitaryGL o → ‖φ i o‖ ≤ B' i) → ‖TranslateFunctionalIntegral ν A τ φ v‖ ≤ C * B * ∏ i, B' i
  int : ∀ τ' : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ, Ctv (DerivativeWordsBound A) 𝒱 τ' → ∀ (i : ι) (F : GL (Fin n) 𝕜 → ℂ), IsRapidlyIntegrableKernel μ F → ∀ v ∈ 𝒱, ∃ u ∈ 𝒱, (u : G k n → ℂ) = cJ μ A i F v ∧ τ' u = GeneralLinearIntegral μ fun x => F x * τ' (RepresentationAtInfinitePlace A i x v)
  integral_inv₂ : ∀ F : GL (Fin n) 𝕜 → ℂ, GeneralLinearIntegral μ (fun x => F x⁻¹) = GeneralLinearIntegral μ F
  km : ∀ F : GL (Fin n) 𝕜 → ℂ, Cpt (ex0 F) → IsRapidlyIntegrableKernel μ fun x => conj (F x⁻¹)

variable {μ : Measure 𝕜} {ν : Measure (GL (Fin n) 𝕜)} {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)} {τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ} {L : ι → List CharacterEntry}

theorem isCompact_unitary₂ : IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x} := GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.cpt

theorem Cx.itg (C : Cx μ ν A 𝒱 τ L) {v : AdelicBoundedContinuous k n} (hv : v ∈ 𝒱) {h : ι → GL (Fin n) 𝕜 → ℂ} (hh : ∀ i, Continuous (h i)) :
    Integrable (fun o : ι → GL (Fin n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v) * ∏ i, conj (h i (o i))) (Measure.pi fun _ => ν) := by
  have := C.nu.1
  exact integrable_mul_prod_conj isCompact_unitary₂ C.nu.2.1 (C.tc v hv) hh

theorem Cx.ext (C : Cx μ ν A 𝒱 τ L) {φ : ι → GL (Fin n) 𝕜 → ℂ} (hφ : ∀ i, Continuous (φ i)) :
    ∃ τ' : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ, (∀ v ∈ 𝒱, τ' v = TranslateFunctionalIntegral ν A τ φ v) ∧ Ctv (DerivativeWordsBound A) 𝒱 τ' := by
  let f0 : 𝒱 →ₗ[ℂ] ℂ :=
    { toFun := fun v => TranslateFunctionalIntegral ν A τ φ v.1
      map_add' := fun v v' => by
        unfold TranslateFunctionalIntegral
        rw [← integral_add (C.itg v.2 hφ) (C.itg v'.2 hφ)]
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        simp only [Submodule.coe_add, map_add, add_mul]
      map_smul' := fun a v => by
        unfold TranslateFunctionalIntegral
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, mul_assoc] }
  obtain ⟨g, hg⟩ := f0.exists_extend
  have hg' : ∀ v ∈ 𝒱, g v = TranslateFunctionalIntegral ν A τ φ v := fun v hv => by
    have := congrArg (fun q : 𝒱 →ₗ[ℂ] ℂ => q ⟨v, hv⟩) hg
    exact this
  obtain ⟨N, C0, hb⟩ := C.bd
  choose B' hB' using fun i => (isCompact_unitary₂ (n := n) (𝕜 := 𝕜)).exists_bound_of_continuousOn (hφ i).continuousOn
  refine ⟨g, hg', N, C0 * ∏ i, B' i, fun v hv B hB => ?_⟩
  rw [hg' v hv]
  have := hb v hv B hB φ B' fun i => ⟨hφ i, fun o ho => hB' i o ho⟩
  linarith

def ph (μ : Measure 𝕜) (F φ : ι → GL (Fin n) 𝕜 → ℂ) (l : List ι) : ι → GL (Fin n) 𝕜 → ℂ :=
  fun i => if i ∈ l then (fun g => GeneralLinearIntegral μ fun x => F i x * φ i (g * x)) else φ i

theorem continuous_partialConvolution [μ.IsAddHaarMeasure] {F φ : ι → GL (Fin n) 𝕜 → ℂ} (hF : ∀ i, Cpt (ex0 (F i))) (hφ : ∀ i, Continuous (φ i)) (l : List ι) (i : ι) : Continuous (ph μ F φ l i) := by
  unfold ph
  split_ifs
  · exact continuous_groupIntegral_translate μ (hF i) (hφ i)
  · exact hφ i

theorem update_apply_mem_induced {φ : ι → GL (Fin n) 𝕜 → ℂ} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) {χ : GL (Fin n) 𝕜 → ℂ} (hχ : χ ∈ NormalisedPrincipalSeries (L i)) (j : ι) : Function.update φ i χ j ∈ NormalisedPrincipalSeries (L j) := by
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact hχ
  · rw [Function.update_of_ne h]; exact hφ j

theorem Cx.ind (C : Cx μ ν A 𝒱 τ L) {F : ι → GL (Fin n) 𝕜 → ℂ} (hF : ∀ i, Cpt (ex0 (F i))) : ∀ l : List ι, l.Nodup → ∀ φ : ι → GL (Fin n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) →
    ∀ v ∈ 𝒱, ∃ u ∈ 𝒱, (u : G k n → ℂ) = l.foldr (fun i w => cJ μ A i (fun x => conj (F i x⁻¹)) w) v ∧ TranslateFunctionalIntegral ν A τ (ph μ F φ l) v = TranslateFunctionalIntegral ν A τ φ u := by
  have := C.haar
  have := C.nu.1
  intro l
  induction l with
  | nil =>
    intro _ φ _ v hv
    exact ⟨v, hv, rfl, by congr 1⟩
  | cons i l ih =>
    intro hnd φ hφ v hv
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have ih' := ih (List.nodup_cons.1 hnd).2
    obtain ⟨u', hu', eu', _⟩ := ih' φ hφ v hv
    obtain ⟨τ', ht, hct⟩ := C.ext (fun j => C.cn j _ (hφ j))
    obtain ⟨u, hu, e1, e2⟩ := C.int τ' hct i _ (C.km _ (hF i)) u' hu'
    refine ⟨u, hu, by rw [List.foldr_cons, ← eu']; exact e1, ?_⟩
    have hfin := isFiniteMeasure_lS μ (hF i)
    have hc := continuous_partialConvolution (μ := μ) hF (fun j => C.cn j _ (hφ j)) l
    have hpi : ph μ F φ l i = φ i := by simp [ph, hi]
    have s1 : ph μ F φ (i :: l) = Function.update (ph μ F φ l) i fun g => ∫ x, cw (F i) x * ph μ F φ l i (g * x) ∂lS μ (F i) := by
      funext j
      by_cases h : j = i
      · subst h
        rw [Function.update_self, hpi]
        funext g
        simp only [ph, List.mem_cons, true_or, if_true]
        exact groupIntegral_eq_integral_weighted μ (F j) (F j) (fun x hx => eq_zero_of_notMem_supportSet hx) _
      · rw [Function.update_of_ne h]
        simp [ph, h]
    have s2 : ∀ x, TranslateFunctionalIntegral ν A τ (Function.update (ph μ F φ l) i fun g => ph μ F φ l i (g * x)) v = τ' (RepresentationAtInfinitePlace A i x⁻¹ u') := fun x => by
      have hm : ∀ j, Function.update φ i (fun g => φ i (g * x)) j ∈ NormalisedPrincipalSeries (L j) := update_apply_mem_induced hφ i (C.rt i _ (hφ i) x)
      have e : (Function.update (ph μ F φ l) i fun g => ph μ F φ l i (g * x)) = ph μ F (Function.update φ i fun g => φ i (g * x)) l := by
        funext j
        by_cases h : j = i
        · subst h
          rw [Function.update_self, hpi]
          simp [ph, hi]
        · rw [Function.update_of_ne h]
          simp [ph, Function.update_of_ne h]
      obtain ⟨u'', hu'', eu'', e3⟩ := ih' _ hm v hv
      have : u'' = u' := DFunLike.coe_injective (eu''.trans eu'.symm)
      have hm2 : RepresentationAtInfinitePlace A i x⁻¹ u' ∈ 𝒱 := C.tr u' hu' (A.infinitePlaceEmbedding₃ i x⁻¹)
      rw [e, e3, this, ht _ hm2, C.inv φ hφ u' hu' i x⁻¹, inv_inv]
    have s3 := fubini_convolution_pairing (ν := ν) isCompact_unitary₂ C.nu.2.1 (lS μ (F i)) (isCompact_SS₂ (hF i)) (ae_lS_mem_SS μ (F i)) (continuous_weighted (f_cont (hF i))) (C.tc v hv) hc i
    show BB ν _ _ = _
    rw [s1, s3, ← ht u hu, e2, ← C.integral_inv₂]
    have s4 := groupIntegral_eq_integral_weighted μ (F i) (fun y => conj (F i y)) (fun x hx => by simp [eq_zero_of_notMem_supportSet hx]) (fun x => τ' (RepresentationAtInfinitePlace A i x⁻¹ u'))
    simp only [inv_inv]
    rw [s4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ * TranslateFunctionalIntegral ν A τ _ v = _
    rw [s2]
    show _ = cw (fun y => conj (F i y)) x * _
    rw [weighted_conj]

end GeneralLinearForms.Proofs₂.InducedPairingConvolution
