import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.LogarithmicDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev E (X : Setup K N) : Type := ℝ × (Fin (X.q' + X.q) → ℝ)

def πJm : X.H ≃ᵐ (J X → ℝ) where
  toEquiv := (eqJ X).toEquiv
  measurable_toFun := by
    change Measurable fun y : X.H => fun j => y (X.b₀ j).1 (X.b₀ j).2.1 (X.b₀ j).2.2
    fun_prop
  measurable_invFun := by
    apply measurable_pi_lambda; intro σ; apply measurable_pi_lambda; intro a; apply measurable_pi_lambda; intro b
    exact measurable_pi_apply _

theorem mp_J : MeasurePreserving (πJm X) volume volume := by
  refine ⟨(πJm X).measurable, ?_⟩
  rw [volume_pi (α := fun _ : J X => ℝ)]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (πJm X).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (πJm X) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun σ => Set.univ.pi fun a => Set.univ.pi fun b => s (X.b₀.symm (σ, a, b))) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h σ a b
      have := h (X.b₀.symm (σ, a, b))
      simpa [πJm, eqJ] using this
    · intro h j
      have hh : y (X.b₀ j).1 (X.b₀ j).2.1 (X.b₀ j).2.2 ∈ s (X.b₀.symm (X.b₀ j)) := h (X.b₀ j).1 (X.b₀ j).2.1 (X.b₀ j).2.2
      rw [Equiv.symm_apply_apply] at hh
      simpa [πJm, eqJ] using hh
  rw [hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [← Equiv.prod_comp X.b₀.symm (fun j => volume (s j))]
  simp only [Fintype.prod_prod_type]


def πLE : X.H ≃ₗ[ℝ] E X := (eqJ X).trans ((LinearEquiv.sumArrowLequivProdArrow Unit (Fin X.q' ⊕ Fin X.q) ℝ ℝ).trans
  (LinearEquiv.prodCongr (LinearEquiv.funUnique Unit ℝ ℝ) (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)))

theorem radialCoordEquiv_apply (y : X.H) : πLE X y = (y (X.b₀ (.inl ())).1 (X.b₀ (.inl ())).2.1 (X.b₀ (.inl ())).2.2,
    fun i => y (X.b₀ (.inr (finSumFinEquiv.symm i))).1 (X.b₀ (.inr (finSumFinEquiv.symm i))).2.1
      (X.b₀ (.inr (finSumFinEquiv.symm i))).2.2) := rfl

def πm : X.H ≃ᵐ E X := (πJm X).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ : J X => ℝ)).trans
  (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)))

theorem mp_πm : MeasurePreserving (πm X) volume volume :=
  ((volume_preserving_funUnique Unit ℝ).prod (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : J X => ℝ)).comp (mp_J X))

theorem πm_eq (y : X.H) : πm X y = πLE X y := by
  rw [radialCoordEquiv_apply]
  ext i
  · rfl
  · change (Equiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv
      (fun k => y (X.b₀ (.inr k)).1 (X.b₀ (.inr k)).2.1 (X.b₀ (.inr k)).2.2)) i = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl

def bE : Module.Basis (J X) ℝ (E X) := (bH X).map (πLE X)

theorem radialCoordBasis_inl : bE X (.inl ()) = (1, 0) := by
  rw [bE, Module.Basis.map_apply, coneBasis_apply, radialCoordEquiv_apply]
  ext i
  · simp [Setup.e]
  · simp only [Setup.e, Prod.mk.eta, Pi.zero_apply]
    rw [if_neg]; intro h; exact absurd (X.b₀.injective h) (by simp)

theorem radialCoordBasis_inr (k : Fin X.q' ⊕ Fin X.q) : bE X (.inr k) = (0, Pi.single (finSumFinEquiv k) 1) := by
  rw [bE, Module.Basis.map_apply, coneBasis_apply, radialCoordEquiv_apply]
  ext i
  · simp only [Setup.e, Prod.mk.eta]
    rw [if_neg]; intro h; exact absurd (X.b₀.injective h) (by simp)
  · simp only [Setup.e, Prod.mk.eta, Pi.single_apply]
    by_cases h : i = finSumFinEquiv k
    · subst h; simp
    · rw [if_neg, if_neg h]; intro h'; apply h; have := X.b₀.injective h'; simp at this; rw [← this]; simp

theorem det_comp (L : E X →ₗ[ℝ] X.H) :
    LinearMap.det ((πLE X).toLinearMap ∘ₗ L) = (bH X).det (fun j => L (bE X j)) := by
  rw [← LinearMap.det_toMatrix (bE X), Module.Basis.det_apply]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  simp [bE, Module.Basis.map_repr]

end ArtinGaloisProofs.ConeRadialIntegral
