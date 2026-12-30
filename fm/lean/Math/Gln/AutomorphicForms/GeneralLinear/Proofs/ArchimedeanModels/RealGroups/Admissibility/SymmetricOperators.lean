import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperatorLinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (Lin lin_all lin_and lin_eq lin_congr e av cont_uni)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem linear_averagingOperator [AdeleTopologyProperties k] (ha : St_avg) (M : (Ad k)ˣ) (u : ℝ) : Lin fun φ : AdelicBoundedContinuous k n => IsCuspidalWithRealCentralCharacter M u φ := by
  unfold IsCuspidalWithRealCentralCharacter IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev
  refine lin_and (lin_and ?_ ?_) (lin_and ?_ ?_)
  · exact lin_all fun γ => lin_all fun g => lin_all fun _ => lin_eq (e (rat γ * g)) (e g)
  · refine lin_all fun i => lin_all fun _ => lin_all fun _ => lin_all fun g => ?_
    obtain ⟨L, hL⟩ := av (n := n) (ha k (Blk n i)) (fun x => uni x * g) (cont_uni.mul continuous_const)
    exact lin_congr (fun φ => by rw [← hL]; rfl) (lin_eq L 0)
  · exact lin_all fun y => lin_all fun g => lin_all fun _ => lin_eq (e (g * y)) (e g)
  · exact lin_all fun x => lin_all fun g => lin_eq (e (blockScalarDiagonal n (zr k x) * g)) (exp (-(u * x) * I) • e g)

theorem sym_prod {V ι : Type} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (B : ι → Module.End ℂ V)
    (hs : ∀ i x y, b (B i x) y = b x (B i y)) (hc : ∀ i j, Commute (B i) (B j)) (l : List ι) :
    ∀ x y, b ((l.map B).prod x) y = b x ((l.map B).prod y) := by
  induction l with
  | nil => intro x y; simp
  | cons i l ih =>
    intro x y
    have hcm : Commute (B i) (l.map B).prod := Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
      exact hc i j
    rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [hcm.eq]
    simp only [Module.End.mul_apply]
    rw [hs, ih]

section
variable [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]
  {A : UniformInfinitePlaces k 𝕜 ι} {M : (Ad k)ˣ} {u : ℝ}

theorem exB (hA : BumpOperatorPreservesCuspidalSpace) (hN : BumpOperatorLinear) (hμ : μ.IsAddHaarMeasure) (hn : 0 < n) (V : Submodule ℂ (AdelicBoundedContinuous k n))
    (hV : ∀ φ, φ ∈ V ↔ IsCuspidalWithRealCentralCharacter M u φ) (i : ι) (β : Mx n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β) :
    ∃ B : Module.End ℂ V, ∀ φ : V, ⇑(B φ).1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := by
  have ex : ∀ φ : V, ∃ ψ : V, ⇑ψ.1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := fun φ => by
    obtain ⟨ψ, e1, e2⟩ := hA k 𝕜 μ ι A n M u i β hμ hn hβ φ.1 ((hV _).1 φ.2)
    exact ⟨⟨ψ, (hV _).2 e1⟩, e2⟩
  choose Af hAf using ex
  have key : ∀ (c : ℂ) (x y : V), Af (c • x + y) = c • Af x + Af y := fun c x y =>
    Subtype.ext (DFunLike.coe_injective (by
      rw [hAf]
      have := hN k 𝕜 μ ι A n i β hμ hβ c x.1 y.1
      show cJ μ A i (fun x => (β x.val : ℂ)) ((c • x.1 + y.1 : AdelicBoundedContinuous k n) : G k n → ℂ) = c • ⇑(Af x).1 + ⇑(Af y).1
      rw [this, hAf, hAf]))
  have z : Af 0 = 0 := by
    have := key (-1) 0 0
    simpa using this
  refine ⟨{ toFun := Af, map_add' := fun x y => by simpa using key 1 x y,
            map_smul' := fun c x => by simpa [z] using key c x 0 }, hAf⟩

theorem core (hhs : St_hs) (hslz : SliceMeasureIntegration) (ha : St_avg) (hA : BumpOperatorPreservesCuspidalSpace) (hN : BumpOperatorLinear) (hC : BumpOperatorsCommute)
    (hμ : μ.IsAddHaarMeasure) (hn : 0 < n) (β : ι → Mx n 𝕜 → ℝ) (hβ : ∀ i, IsSymmetricBumpKernel (β i))
    (hG : ∃ C : ℝ, ∀ φ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → ∀ g, ‖archKernelOperatorProd μ A β φ g‖ ≤ C * ∫ y, ‖φ y‖ ∂mu0 k n)
    (hS : ∀ i, ∀ φ ψ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → IsCuspidalWithRealCentralCharacter M u ψ →
      ∫ g, cJ μ A i (fun x => (β i x.val : ℂ)) φ g * conj (ψ g) ∂mu0 k n =
        ∫ g, φ g * conj (cJ μ A i (fun x => (β i x.val : ℂ)) ψ g) ∂mu0 k n)
    (c : ℂ) (hc : c ≠ 0) :
    FiniteDimensional ℂ (Submodule.span ℂ {φ : AdelicBoundedContinuous k n | IsCuspidalWithRealCentralCharacter M u φ ∧ archKernelOperatorProd μ A β φ = c • (φ : G k n → ℂ)}) := by
  have : IsFiniteMeasure (mu0 k n) := (hslz k n hn).1
  obtain ⟨V, hVc, hV⟩ := linear_averagingOperator (k := k) (n := n) ha M u
  choose B hB using fun i => exB (μ := μ) (A := A) hA hN hμ hn V hV i (β i) (hβ i)
  have wu : ∀ φ : V, IsCuspidalWithRealCentralCharacter M u φ.1 := fun φ => (hV _).1 φ.2
  have hcm : ∀ i j, Commute (B i) (B j) := fun i j => by
    by_cases h : i = j
    · subst h; exact Commute.refl _
    · refine LinearMap.ext fun φ => Subtype.ext (DFunLike.coe_injective ?_)
      simp only [Module.End.mul_apply, hB]
      exact hC k 𝕜 μ ι A n M u i j (β i) (β j) hμ h (hβ i) (hβ j) φ.1
  have hP : ∀ (l : List ι) (φ : V), ⇑(((l.map B).prod) φ).1 =
      l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) φ.1 := fun l => by
    induction l with
    | nil => intro φ; simp
    | cons i l ih => intro φ; rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hB, ih]; rfl
  set P : Module.End ℂ V := ((Finset.univ : Finset ι).toList.map B).prod with hPd
  have hP' : ∀ φ : V, ⇑(P φ).1 = archKernelOperatorProd μ A β φ.1 := fun φ => hP _ φ
  obtain ⟨C, hC0⟩ := hG
  have hfd := (hhs (G k n) (mu0 k n) V P C hVc
    (fun φ => by
      have h1 : ∀ g, ‖(P φ).1 g‖ ≤ C * ∫ y, ‖φ.1 y‖ ∂mu0 k n := fun g => by rw [hP']; exact hC0 φ.1 (wu φ) g
      exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h1 1))).2 h1)
    (sym_prod (fun φ ψ : V => ∫ x, φ.1 x * conj (ψ.1 x) ∂mu0 k n) B
      (fun i φ ψ => by simp only [hB]; exact hS i φ.1 ψ.1 (wu φ) (wu ψ)) hcm _)).1 c hc
  have hle : Submodule.span ℂ {φ : AdelicBoundedContinuous k n | IsCuspidalWithRealCentralCharacter M u φ ∧ archKernelOperatorProd μ A β φ = c • (φ : G k n → ℂ)} ≤
      (Module.End.eigenspace P c).map V.subtype := by
    refine Submodule.span_le.2 fun φ hφ => ?_
    refine ⟨⟨φ, (hV _).2 hφ.1⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext (DFunLike.coe_injective ?_)), rfl⟩
    rw [hP']; exact hφ.2
  exact Submodule.finiteDimensional_of_le hle
end

end GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
