import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.EquivariantDifference
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.KernelOperatorEquivariance
open ArtinGalois.Z

section defs
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def topPairingFun (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (G : (Fin X.q → X.H) → X.δ → ℂ) : ℂ :=
  ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), let v := fun j => X.e (X.b₀ (τ j))
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x (v (.inl ())) * (α (fun i => v (.inr (.inl i))) ⬝ᵥ G fun i => v (.inr (.inr i)))

def operatorIntegrand (η : X.ValuedDifferentialForm X.q) (s : ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (x' : X.H) : X.δ → ℂ :=
  (((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
    cexp (-∑ σ, (X.u x x' 1 σ).trace)) • ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ η x' a fun i => (w (.inr i)).2

def permutationSumAlternating (x x' : X.H) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (v : Fin X.q → X.H) : X.δ → ℂ :=
  ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ β fun i => (w (.inr i)).2

def kA (x x' : X.H) : ℂ :=
  (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * cexp (-∑ σ, (X.u x x' 1 σ).trace)

theorem top_eq (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.top x α β = topPairingFun X x α β := rfl

theorem isA_iff_eq_integral_operatorIntegrand (η : X.ValuedDifferentialForm X.q) (s : ℂ) (A : X.ValuedDifferentialForm X.q) :
    X.IsKernelOperatorImage η s A ↔ ∀ x ∈ X.cone, ∀ a v, A x a v = ∫ x' in X.cone, operatorIntegrand X η s x a v x' := Iff.rfl

theorem operatorIntegrand_eq (η : X.ValuedDifferentialForm X.q) (s : ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (x' : X.H) :
    operatorIntegrand X η s x a v x' = ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s • (kA X x x' • permutationSumAlternating X x x' (η x' a) v) := by
  unfold operatorIntegrand kA permutationSumAlternating
  rw [smul_smul, mul_assoc]

theorem topPairingFun_smul (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (c : ℂ) (G : (Fin X.q → X.H) → X.δ → ℂ) :
    topPairingFun X x α (fun v => c • G v) = c * topPairingFun X x α G := by
  unfold topPairingFun
  simp only [dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => by ring

theorem topPairingFun_congr (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (G G' : (Fin X.q → X.H) → X.δ → ℂ)
    (h : ∀ v, G v = G' v) : topPairingFun X x α G = topPairingFun X x α G' := by
  unfold topPairingFun; simp only [h]

theorem integral_dot {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (c : X.δ → ℂ) (f : Y → X.δ → ℂ)
    (hf : Integrable f μ) : ∫ y, c ⬝ᵥ f y ∂μ = c ⬝ᵥ ∫ y, f y ∂μ := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => (hf.eval i).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, eval_integral (fun j => hf.eval j)]

theorem integrable_dot {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (c : X.δ → ℂ) (f : Y → X.δ → ℂ)
    (hf : Integrable f μ) : Integrable (fun y => c ⬝ᵥ f y) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => (hf.eval i).const_mul (c i)

theorem topPairingFun_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (x : X.H)
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (f : (Fin X.q → X.H) → Y → X.δ → ℂ)
    (hf : ∀ v, Integrable (f v) μ) :
    ∫ y, topPairingFun X x α (fun v => f v y) ∂μ = topPairingFun X x α (fun v => ∫ y, f v y ∂μ) := by
  unfold topPairingFun
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun τ _ => (integrable_dot X μ _ _ (hf _)).const_mul _]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, integral_dot X μ _ _ (hf _)]

theorem continuous_coneDeterminant : Continuous X.detProduct₂ := by
  unfold Setup.detProduct₂
  refine continuous_finsetProd _ fun σ _ => Complex.continuous_re.comp ?_
  refine Continuous.matrix_det ?_
  unfold hm
  refine continuous_matrix fun a b => ?_
  fun_prop

theorem measurable_m : Measurable X.m := by
  unfold Setup.m
  exact ((continuous_coneDeterminant X).measurable.comp measurable_fst).mul
    ((measurable_from_top (f := fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet q.out)).comp measurable_snd)

theorem measurableSet_slab (D : Set X.Z) (hD : MeasurableSet D) : MeasurableSet (X.slab D) := by
  show MeasurableSet (D ∩ ({z | 1 ≤ X.m z} ∩ {z | X.m z ≤ Real.exp 1}))
  exact hD.inter ((measurableSet_le measurable_const (measurable_m X)).inter
    (measurableSet_le (measurable_m X) measurable_const))

end defs

def FibreIntegralIntegrableAndSmooth : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), ∃ r : ℝ, ∀ η, X.Closed false η →
  ∀ s : ℂ, r < s.re → (∀ x ∈ X.cone, ∀ a v, IntegrableOn (operatorIntegrand X η s x a v) X.cone) ∧ ∃ A, X.Eqv false A ∧ X.IsKernelOperatorImage η s A

def ShP : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ, ∀ X : Setup K N, Fix X X₀ →
  ∀ (x x' : X.H) α β, X.ker x x' 1 α β = ((ε : ℤ) : ℂ) * topPairingFun X x α (fun v => kA X x x' • permutationSumAlternating X x x' β v)

theorem fibre_integral_of_integrable_of_shuffle (hI : FibreIntegralIntegrableAndSmooth) (hS : ShP) : ArtinGalois.Z.S3a := by
  unfold ArtinGalois.Z.S3a
  intro _ _ K _ _ N X₀
  obtain ⟨ε, hε⟩ := hS K N X₀
  refine ⟨ε, fun X hX => ?_⟩
  obtain ⟨r, hr⟩ := hI K N X
  refine ⟨r, fun η hη s hs => ?_⟩
  obtain ⟨hint, A, hA, hIA⟩ := hr η hη s hs
  refine ⟨A, hA, hIA, fun D η' hD hη' => ?_⟩
  unfold Setup.KernelIntegral₂ Setup.pair
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_slab X D hD.1) fun z hz => ?_
  have hx : z.1 ∈ X.cone := hD.2.1 z hz.1
  rw [top_eq, topPairingFun_congr X z.1 _ _ (fun v => ∫ x' in X.cone, operatorIntegrand X η s z.1 z.2.out v x')
      (fun v => hIA z.1 hx z.2.out v),
    ← topPairingFun_integral X _ z.1 _ _ (fun v => hint z.1 hx z.2.out v), ← integral_const_mul]
  congr 1
  funext x'
  rw [hε X hX, topPairingFun_congr X z.1 _ _ _ (fun v => operatorIntegrand_eq X η s z.1 z.2.out v x')]
  simp only [topPairingFun_smul]
  ring

end ArtinGaloisProofs.KernelOperatorEquivariance
