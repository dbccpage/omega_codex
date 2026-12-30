import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RepresentationTheory.SchurLemma.ConvolutionOrthogonality

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]
  {A : UniformInfinitePlaces k 𝕜 ι} {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)}

theorem continuous_innerProduct_fst {n : ℕ} [IsFiniteMeasure (mu0 k n)] (w : AdelicBoundedContinuous k n) : Continuous fun v : AdelicBoundedContinuous k n => ip (v : G k n → ℂ) w := by
  let L : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ :=
    { toFun := fun v => ip (v : G k n → ℂ) w
      map_add' := fun a b => by
        unfold ip
        rw [← integral_add (GeneralLinearForms.Proofs₂.InnerProductFunctional.intg a w) (GeneralLinearForms.Proofs₂.InnerProductFunctional.intg b w)]
        exact integral_congr_ae (Eventually.of_forall fun g => by simp [add_mul])
      map_smul' := fun z a => by
        unfold ip
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun g => by simp [mul_assoc]) }
  have hb : ∀ a : AdelicBoundedContinuous k n, ‖L a‖ ≤ ((mu0 k n).real Set.univ * ‖star w‖) * ‖a‖ := by
    intro a
    have e : L a = ∫ g, (a * star w) g ∂mu0 k n := by
      show ip (a : G k n → ℂ) w = _
      unfold ip
      exact integral_congr_ae (Eventually.of_forall fun g => by simp)
    rw [e]
    refine (BoundedContinuousFunction.norm_integral_le_mul_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rw [mul_comm]; exact norm_mul_le _ _
  exact AddMonoidHomClass.continuous_of_bound L _ hb

def co (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) : 𝒰 →ₗ[ℂ] (G k f.n → ℂ) :=
  { toFun := fun b => (b.1 : G k f.n → ℂ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem exists_riesz_representative_mem [IsFiniteMeasure (mu0 k f.n)] (hrz : BumpProductRieszRepresentation) (hμ : μ.IsAddHaarMeasure) (hcs : IsClosedInvariantFormSpace f M 𝒰) (β : ι → Mx f.n 𝕜 → ℝ) (hβ : ∀ i, IsSymmetricBumpKernel (β i))
    (T : 𝒰 →ₗ[ℂ] 𝒰) (hT : ∀ v : 𝒰, ⇑(T v).1 = archKernelOperatorProd μ A β v.1) (V : Submodule ℂ 𝒰) (N : Set 𝒰) (hV : ∀ v, v ∈ V ↔ ∀ w ∈ N, bf 𝒰 v w = 0)
    (hst : ∀ b ∈ V, T b ∈ V) (u : 𝒰) : ∃ p ∈ V, ∀ b ∈ V, bf 𝒰 (T b) u = bf 𝒰 b p := by
  have hcl : IsClosed ((V.map 𝒰.subtype : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Set (AdelicBoundedContinuous k f.n)) := by
    have e : ((V.map 𝒰.subtype : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Set (AdelicBoundedContinuous k f.n)) = (𝒰 : Set (AdelicBoundedContinuous k f.n)) ∩ ⋂ w ∈ N, {v : AdelicBoundedContinuous k f.n | ip (v : G k f.n → ℂ) w.1 = 0} := by
      ext v
      simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b.2, fun w hw => (hV b).1 hb w hw⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨v, h1⟩, (hV _).2 fun w hw => h2 w hw, rfl⟩
    rw [e]
    exact hcs.1.inter (isClosed_biInter fun w _ => isClosed_eq (continuous_innerProduct_fst w.1) continuous_const)
  have hinj : LinearMap.ker (co 𝒰) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    exact Subtype.ext (DFunLike.coe_injective hab)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (co 𝒰) hinj
  have hr' : ∀ b : 𝒰, r (b.1 : G k f.n → ℂ) = b := fun b => LinearMap.congr_fun hr b
  obtain ⟨p, hp, hpp⟩ := hrz k 𝕜 μ ι A f M 𝒰 hμ hcs β hβ (V.map 𝒰.subtype) (Submodule.map_subtype_le _ _) hcl
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨(T b).1, ⟨T b, hst b hb, rfl⟩, hT b⟩)
    (((bf 𝒰).flip u) ∘ₗ r)
    ⟨n2 (u.1 : G k f.n → ℂ), by
      rintro _ ⟨b, _, rfl⟩
      have : (((bf 𝒰).flip u) ∘ₗ r) ((𝒰.subtype b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = ip (b.1 : G k f.n → ℂ) u.1 := by
        show bf 𝒰 (r (b.1 : G k f.n → ℂ)) u = _
        rw [hr']; rfl
      rw [this]
      exact GeneralLinearForms.Proofs₂.InnerProductFunctional.cs b.1 u.1⟩
  obtain ⟨p0, hp0, rfl⟩ := hp
  refine ⟨p0, hp0, fun b hb => ?_⟩
  have := hpp b.1 ⟨b, hb, rfl⟩
  rw [← hT b] at this
  have e : (((bf 𝒰).flip u) ∘ₗ r) ((T b).1 : G k f.n → ℂ) = bf 𝒰 (T b) u := by
    show bf 𝒰 (r ((T b).1 : G k f.n → ℂ)) u = _
    rw [hr']
  rw [← e, this]; rfl

theorem coe_list (β : ι → Mx f.n 𝕜 → ℝ) (Tj : ι → Module.End ℂ 𝒰) (hTj : ∀ j (φ : 𝒰), ⇑(Tj j φ).1 = cJ μ A j (fun x => (β j x.val : ℂ)) φ.1) (l : List ι) (v : 𝒰) :
    ⇑((l.map Tj).prod v).1 = l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v.1 := by
  induction l with
  | nil => simp
  | cons j l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hTj, ih, List.foldr_cons]

theorem fd (β : ι → Mx f.n 𝕜 → ℝ) (c : ι → ℂ) (Tj : ι → Module.End ℂ 𝒰) (hTj : ∀ j (φ : 𝒰), ⇑(Tj j φ).1 = cJ μ A j (fun x => (β j x.val : ℂ)) φ.1)
    (h : FiniteDimensional ℂ (Submodule.span ℂ {v : AdelicBoundedContinuous k f.n | v ∈ 𝒰 ∧ ∀ i, cJ μ A i (fun x => (β i x.val : ℂ)) v = c i • (v : G k f.n → ℂ)})) :
    FiniteDimensional ℂ (JointEigenspace₄ Tj c) := by
  have hle : (JointEigenspace₄ Tj c).map 𝒰.subtype ≤ Submodule.span ℂ {v : AdelicBoundedContinuous k f.n | v ∈ 𝒰 ∧ ∀ i, cJ μ A i (fun x => (β i x.val : ℂ)) v = c i • (v : G k f.n → ℂ)} := by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨b.2, fun j => ?_⟩
    have := hb j
    show cJ μ A j (fun x => (β j x.val : ℂ)) b.1 = _
    rw [← hTj, this]; rfl
  have := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional (Submodule.equivSubtypeMap 𝒰 (JointEigenspace₄ Tj c)).symm

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
