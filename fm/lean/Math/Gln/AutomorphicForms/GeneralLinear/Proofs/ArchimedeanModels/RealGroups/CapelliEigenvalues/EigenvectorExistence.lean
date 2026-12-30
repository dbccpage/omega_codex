import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.EigenvalueOnClass

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.MatrixDerivatives

theorem eig_ex {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hne : W ≠ ⊥) (T : V → V)
    (hT : ∀ v ∈ W, T v ∈ W) (hadd : ∀ v ∈ W, ∀ w ∈ W, T (v + w) = T v + T w) (hsm : ∀ (c : ℂ), ∀ v ∈ W, T (c • v) = c • T v) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ l : ℂ, T v = l • v := by
  let L : W →ₗ[ℂ] W :=
    { toFun := fun v => ⟨T v.1, hT v.1 v.2⟩
      map_add' := fun v w => Subtype.ext (hadd v.1 v.2 w.1 w.2)
      map_smul' := fun c v => Subtype.ext (hsm c v.1 v.2) }
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  refine ⟨v.1, v.2, fun h => hv.2 (Subtype.ext h), l, ?_⟩
  exact congrArg Subtype.val hv.apply_eq_smul

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem smoothAt_const_smul {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) {v : H → ℂ} (c : ℂ) (h : SmoothAt j v) : SmoothAt j (c • v) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := h g
  exact ⟨fun X => c * Φ X, contDiffOn_const.mul h1, fun x => by simp [h2]⟩

theorem smoothAt_conj {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) {v : H → ℂ} (h : SmoothAt j v) : SmoothAt j fun g => conj (v g) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := h g
  exact ⟨fun X => conj (Φ X), Complex.conjCLE.contDiff.comp_contDiffOn h1, fun x => by simp [h2]⟩

variable (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰)

include hCS in
theorem cont_E {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒰) (g : G k f.n) : Continuous fun x : GL (Fin f.n) (EE k) => v (g * jE x) :=
  (BoundedContinuousFunction.evalCLM ℂ g).continuous.comp (hCS.2 v hv).2.2.1

include hCS in
theorem cont_1 {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒰) (i : ι) (g : G k f.n) : Continuous fun x : GL (Fin f.n) 𝕜 => v (g * jA A i x) :=
  (cont_E hCS hv g).comp (continuous_placeInclusion_generalLinear A i)

include hCS in
theorem cont_2 {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒰) (l i : ι) (g : G k f.n) :
    Continuous fun p : GL (Fin f.n) 𝕜 × GL (Fin f.n) 𝕜 => v (g * jA A l p.1 * jA A i p.2) := by
  have h : Continuous fun p : GL (Fin f.n) 𝕜 × GL (Fin f.n) 𝕜 => v (g * jE (A.infinitePlaceEmbedding₃ l p.1 * A.infinitePlaceEmbedding₃ i p.2)) :=
    (cont_E hCS hv g).comp (((continuous_placeInclusion_generalLinear A l).comp continuous_fst).mul ((continuous_placeInclusion_generalLinear (n := f.n) A i).comp continuous_snd))
  refine h.congr fun p => ?_
  rw [map_mul jE, mul_assoc]
  rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]

include hCS in
theorem cJ_add_of_mem {κ : Mx f.n 𝕜 → ℂ} (hκ : Cpt κ) (i : ι) {v w : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒰) (hw : w ∈ 𝒰) :
    cJ μ A i (fun x => κ x.val) ((v : G k f.n → ℂ) + w) = cJ μ A i (fun x => κ x.val) v + cJ μ A i (fun x => κ x.val) w := by
  funext g
  show GeneralLinearIntegral μ (fun x => κ x.val * (v (g * jA A i x) + w (g * jA A i x))) =
    GeneralLinearIntegral μ (fun x => κ x.val * v (g * jA A i x)) + GeneralLinearIntegral μ fun x => κ x.val * w (g * jA A i x)
  exact groupIntegral_kernel_mul_add μ hκ (F := fun x => w (g * jA A i x)) (F' := fun x => v (g * jA A i x)) (cont_1 A hCS hw i g) (cont_1 A hCS hv i g)

include hCS in
theorem cJ_cJ_comm_of_mem {κ₁ κ₂ : Mx f.n 𝕜 → ℂ} (h₁ : Cpt κ₁) (h₂ : Cpt κ₂) {l i : ι} (hli : l ≠ i) {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒰) :
    cJ μ A l (fun x => κ₁ x.val) (cJ μ A i (fun x => κ₂ x.val) v) = cJ μ A i (fun x => κ₂ x.val) (cJ μ A l (fun x => κ₁ x.val) v) := by
  funext g
  show GeneralLinearIntegral μ (fun x => κ₁ x.val * GeneralLinearIntegral μ fun y => κ₂ y.val * v (g * jA A l x * jA A i y)) =
    GeneralLinearIntegral μ fun y => κ₂ y.val * GeneralLinearIntegral μ fun x => κ₁ x.val * v (g * jA A i y * jA A l x)
  have e : ∀ x y, v (g * jA A i y * jA A l x) = v (g * jA A l x * jA A i y) := fun x y => by
    rw [mul_assoc, ← jA_mul_comm_of_ne A hli, ← mul_assoc]
  simp only [e]
  exact fubini_two_kernels μ κ₁ κ₂ h₁ h₂ (fun p => v (g * jA A l p.1 * jA A i p.2)) (cont_2 A hCS hv l i g)

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
