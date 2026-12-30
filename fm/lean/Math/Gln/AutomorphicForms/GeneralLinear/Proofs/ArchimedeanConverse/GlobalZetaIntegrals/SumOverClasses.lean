import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.ClassIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.OpenFinitePart

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem integral_eq_sum_over_classes [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat)
    (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ) (c₀ : ℝ)
    (hC : ∀ (t : Fin m → (Ad k)ˣ) (κ : G k m) (C : ℂ) (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (F : G k m → ℂ),
      (∀ i, pinf (t i).val = 1) → Near Set.univ 0 1 κ → Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
      (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * (dg t * κ) * σ) →
      (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * (dg t * κ) * σ) = C * ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) →
      Integrable F (qm k m 0) ∧ ∫ g, F g ∂qm k m 0 = C * (c₀ * Real.exp (-∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))) * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i))
    {N : ℕ} (t : Fin N → Fin m → (Ad k)ˣ) (κ : Fin N → G k m) (ht : ∀ j i, pinf (t j i).val = 1) (hκ : ∀ j, Near Set.univ 0 1 (κ j))
    (hz : ∀ j, glInfiniteComponent (dg (t j) * κ j) = 1) (F φ : G k m → ℂ) (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (hF : Measurable F) (hZ : IsInvariantUnipotentTrivialColumns 0 F)
    (hval : ∀ x z, glInfiniteComponent z = 1 → F (jE x * z) = φ z * ∏ i, Ψ i (A.gI i x))
    (hlev : ∀ g σ, Near Set.univ 0 M σ → F (g * σ) = F g)
    (hsup : ∀ g, F g ≠ 0 → ∃ j, fin g ∈ D M (dg (t j) * κ j)) (hΨ : ∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) :
    ∫ g, F g ∂qm k m 0 = (∑ j, ee M (fun j => dg (t j) * κ j) j * (φ (dg (t j) * κ j) *
      (c₀ * Real.exp (-∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t j i))))) * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i) := by
  have mes : ∀ j, MeasurableSet (FinitePartPreimage (D M (dg (t j) * κ j))) := fun j => (isOpen_Ct hc M _ (D_right hc M _)).measurableSet
  have each := fun j => hC (t j) (κ j) (φ (dg (t j) * κ j)) Ψ ((FinitePartPreimage (D M (dg (t j) * κ j))).indicator F) (ht j) (hκ j)
    (hF.indicator (mes j)) (zGk hb hc hm M _ F hZ) (fun g hg => sGk hc M _ g (Set.mem_of_indicator_ne_zero hg))
    (fun x σ hσ => by rw [Set.indicator_of_mem (mGk hc M _ (hz j) x σ hσ), hlev _ σ hσ, hval x _ (hz j)]) hΨ
  have e : F = fun g => ∑ j, ee M (fun j => dg (t j) * κ j) j * (FinitePartPreimage (D M (dg (t j) * κ j))).indicator F g :=
    funext (hsum hc hm M (fun j => dg (t j) * κ j) F hsup)
  conv_lhs => rw [e]
  rw [integral_finsetSum _ (fun j _ => (each j).1.const_mul _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (each j).2]
  ring

theorem infComponent_diagonalGL_eq_one (hm : St_mat) (t : Fin m → (Ad k)ˣ) (ht : ∀ i, pinf (t i).val = 1) : glInfiniteComponent (dg t : G k m) = 1 := by
  have h := ((hm (Ad k) m).map _ (pinf (k := k))).2.2.1 t
  have h2 : (fun i => Units.map (pinf (k := k)).toMonoidHom (t i)) = 1 := funext fun i => Units.ext (ht i)
  rw [h2] at h
  exact h.trans (Units.ext (by simp [dg]))

theorem unipotentIntegral_mul_right_iff (u : Pl k) (g σ : G k m) (h : gv u σ ∈ KO u m) : NK u (g * σ) ↔ NK u g := by
  unfold NK
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [map_mul, ← mul_assoc]
  exact Subgroup.mul_mem_cancel_right _ h

theorem unipotentIntegral_congr_localComponent (u : Pl k) (g h : G k m) (e : gv u g = gv u h) : NK u g ↔ NK u h := by
  unfold NK; rw [e]

end GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
