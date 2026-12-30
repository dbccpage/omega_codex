import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZonalSphericalFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

section pure
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)

theorem cont_of (hK : IsOpen (K : Set G)) (ω : G → ℂ) (hω : ∀ x ∈ K, ∀ g, ω (g * x) = ω g) : Continuous ω := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun z => g⁻¹ * z) ⁻¹' K, hK.preimage (continuous_const.mul continuous_id), by simp, fun z hz => ?_⟩
  have := hω _ hz g
  rwa [mul_inv_cancel_left] at this

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

theorem integrable_comp_mul_of_continuous {ω : G → ℂ} (hc : Continuous ω) (g : G) : Integrable (fun x : K => ω (x.1 * g)) ν :=
  (hc.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem left_inv (ω : G → ℂ) (y : G) (hy : y ∈ K) (g : G) : ∫ x : K, ω (x.1 * (y * g)) ∂ν = ∫ x : K, ω (x.1 * g) ∂ν := by
  have := integral_mul_right_eq_self (μ := ν) (fun x : K => ω (x.1 * g)) ⟨y, hy⟩
  simpa [mul_assoc] using this

theorem hecke_eigen_integral {ω : G → ℂ} (hc : Continuous ω) {T : Type} (O : Set T) (hO : O.Finite) (r : T → G) (c : ℂ)
    (h : ∀ g, ∑ᶠ t ∈ O, ω (g * r t) = c * ω g) (g : G) :
    ∑ᶠ t ∈ O, ∫ x : K, ω (x.1 * (g * r t)) ∂ν = c * ∫ x : K, ω (x.1 * g) ∂ν := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, ← integral_finsetSum _ fun t _ => integrable_comp_mul_of_continuous K ν hc _, ← integral_const_mul]
  congr 1; ext x
  rw [← h, finsum_mem_eq_finite_toFinset_sum _ hO]
  simp only [mul_assoc]
end pure

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ball_open (v : Pl k) : IsOpen {x : kv v | ‖x‖ ≤ 1} := by
  have : {x : kv v | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := by
    ext x
    exact (Valued.toNormedField.norm_le_one_iff.trans (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).symm)
  rw [this]; exact Valued.isOpen_valuationSubring _

theorem isOpen_integralGL₆ (hc : AdelicGLComponentProperties k n) (v : Pl k) : IsOpen (KO v n : Set (GL (Fin n) (kv v))) := by
  have : (KO v n : Set (GL (Fin n) (kv v))) =
      ⋂ a, ⋂ b, ((fun y : GL (Fin n) (kv v) => y.val a b) ⁻¹' {x | ‖x‖ ≤ 1} ∩
        (fun y : GL (Fin n) (kv v) => y.inv a b) ⁻¹' {x | ‖x‖ ≤ 1}) := by
    ext y; simp only [SetLike.mem_coe, hc.ko v y, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
  · exact (ball_open v).preimage ((Units.continuous_val (M := Matrix (Fin n) (Fin n) (kv v))).matrix_elem a b)
  · exact (ball_open v).preimage ((Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (kv v))).matrix_elem a b)

def IntegralMatrices₂ (v : Pl k) (n : ℕ) : Set (Matrix (Fin n) (Fin n) (kv v)) := {A | ∀ a b, ‖A a b‖ ≤ 1}

theorem isCompact_integralMatrices₃ (v : Pl k) [ProperSpace (kv v)] : IsCompact (IntegralMatrices₂ v n) := by
  have : IntegralMatrices₂ v n = Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : kv v) 1 := by
    ext A
    exact ⟨fun h a _ b _ => mem_closedBall_zero_iff.2 (h a b), fun h a b => mem_closedBall_zero_iff.1 (h a trivial b trivial)⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem isCompact_integralGL₈ (hc : AdelicGLComponentProperties k n) (v : Pl k) [ProperSpace (kv v)] : IsCompact (KO v n : Set (GL (Fin n) (kv v))) := by
  have : (KO v n : Set (GL (Fin n) (kv v))) =
      Units.embedProduct _ ⁻¹' (IntegralMatrices₂ v n ×ˢ (MulOpposite.op '' IntegralMatrices₂ v n)) := by
    ext y
    simp only [SetLike.mem_coe, hc.ko v y, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, IntegralMatrices₂, Set.mem_image,
      Set.mem_ofPred_eq, MulOpposite.op_inj, exists_eq_right]
    exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
  rw [this]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((isCompact_integralMatrices₃ v).prod ((isCompact_integralMatrices₃ v).image MulOpposite.continuous_op))

theorem gl_sc (v : Pl k) [ProperSpace (kv v)] : SecondCountableTopology (GL (Fin n) (kv v)) := by
  have h0 : SecondCountableTopology (kv v) := secondCountable_of_proper
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) (kv v)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → kv v))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) (kv v))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem orb_fin (hs : SymmetricFunctions.St_cos) (v : Pl k) (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) (i : ℕ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hU⟩ := hs k v n i ϖ hϖ hi
  rw [← hU.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_univ.prod (Set.finite_iUnion fun I => (U I).finite_toSet)) ?_)
  rintro ⟨I, u⟩ ⟨-, hu⟩
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hu⟩⟩

theorem main : AdelicAnalysis.St_cmp → SymmetricFunctions.St_cos → LocalHaarMeasureProperties → ZonalFunctionIntegral := by
  intro hC hs hm k _ _ v n ϖ hϖ
  have hc := hC k n
  have : ProperSpace (kv v) := (hm k v).1
  have : CompactSpace (KO v n) := isCompact_iff_compactSpace.1 (isCompact_integralGL₈ hc v)
  have : SecondCountableTopology (GL (Fin n) (kv v)) := gl_sc v
  let : MeasurableSpace (KO v n) := borel _
  have : BorelSpace (KO v n) := ⟨rfl⟩
  let μ : Measure (KO v n) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (KO v n)))⟩
  have : IsProbabilityMeasure μ.inv := ⟨by rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  refine ⟨inferInstance, inferInstance, μ.inv, inferInstance, inferInstance,
    Topology.IsInducing.subtypeVal.secondCountableTopology, fun a ω hω h1 => ?_⟩
  have hcont := cont_of (KO v n) (isOpen_integralGL₆ hc v) ω hω.1
  refine ⟨hcont, ⟨fun x hx g => ?_, fun i hi g => ?_⟩, fun x hx g => left_inv _ _ ω x hx g, ?_⟩
  · simp only [← mul_assoc, hω.1 x hx]
  · exact hecke_eigen_integral (KO v n) μ.inv hcont _ (orb_fin hs v ϖ hϖ i hi) _ _ (hω.2 i hi) g
  · have : ∀ x : KO v n, ω (x.1 * 1) = 1 := fun x => by
      rw [mul_one, ← one_mul x.1, hω.1 _ x.2, h1]
    simp only [this, integral_const, probReal_univ, one_smul]

end GeneralLinearForms.Proofs₂.ZonalSphericalFunction
