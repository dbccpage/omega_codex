import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.ImageCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
variable {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])
  (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ)

theorem matrix_eq_zero_of_weight_neg_two (hp : 3 ≤ p) (H H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (Tz : Matrix (Fin R) (Fin R) ℂ_[p])
    (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) {m : ℕ}
    (E : Matrix (Fin R) (Fin m) ℂ_[p]) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p])
    (hinj : Function.Injective E.mulVec) (hTE : Tz * E = 0)
    (hcol : ∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j)
    (Ω : Matrix (Fin m) (Fin m) ℂ_[p])
    (hΩ : ∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ * Ω.map fun a => σ • a) = Ω * cc σ) : Ω = 0 := by
  have hH' : IsOpen ((H ⊓ H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hH0
  have hst := smul_mem_imageCoordinateSubmodule U ζ v w H H0 Tz hT hv E cc hTE hcol
  have hle := le_span_fixed_vectors_of_stable₂ p (H ⊓ H0) (imageCoordinateSubmodule v E) hst
  have key : ∀ a, (∀ σ ∈ H ⊓ H0, ∀ y, σ • v.equivFun (E.mulVec a) y = v.equivFun (E.mulVec a) y) →
      Ω.mulVec a = 0 := by
    intro a hfix
    have h1 : ∀ σ ∈ H ⊓ H0, (cc σ).mulVec (fun j => σ • a j) = a := by
      intro σ hσ
      apply hinj
      apply v.equivFun.injective
      rw [← fib_E U ζ σ E (cc σ) (hcol σ hσ.1), equivFun_fib_mulVec U ζ v w H0 Tz hT hv E hTE σ hσ.2 a]
      funext y
      exact hfix σ hσ y
    have h2 : ∀ σ ∈ H ⊓ H0, ∀ y, cyclotomicCharPow p σ 2 * σ • v.equivFun (E.mulVec (Ω.mulVec a)) y =
        v.equivFun (E.mulVec (Ω.mulVec a)) y := by
      intro σ hσ y
      have e1 := equivFun_fib_mulVec U ζ v w H0 Tz hT hv E hTE σ hσ.2 (Ω.mulVec a)
      rw [fib_E U ζ σ E (cc σ) (hcol σ hσ.1), inertia_smul_mulVec₃] at e1
      have e3 : chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ).mulVec ((Ω.map fun x => σ • x).mulVec fun j => σ • a j) =
          Ω.mulVec a := by
        rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, hΩ σ hσ.1, ← Matrix.mulVec_mulVec, h1 σ hσ]
      have e4 := congrFun e1 y
      conv_rhs => rw [← e3, Matrix.mulVec_smul, map_smul, Pi.smul_apply, smul_eq_mul, e4, chi_pow_eq_cyclotomicCharPow]
      norm_num
    have h3 : v.equivFun (E.mulVec (Ω.mulVec a)) = 0 :=
      funext fun y => tate_eq_zero_of_weight_ne_zero p hp hH' (by norm_num : (2 : ℤ) ≠ 0) fun σ hσ => h2 σ hσ y
    have h4 : E.mulVec (Ω.mulVec a) = 0 := v.equivFun.injective (by rw [h3, map_zero])
    exact hinj (by rw [h4, Matrix.mulVec_zero])
  let g := v.equivFun.toLinearMap ∘ₗ E.mulVecLin
  have hg : Function.Injective g := v.equivFun.injective.comp hinj
  have hsp : Submodule.span ℂ_[p] {f | f ∈ imageCoordinateSubmodule v E ∧ ∀ σ ∈ H ⊓ H0, ∀ y, σ • f y = f y} ≤
      Submodule.map g (LinearMap.ker Ω.mulVecLin) := by
    rw [Submodule.span_le]
    rintro u ⟨hu, hfix⟩
    obtain ⟨a, rfl⟩ := (mem_imageCoordinateSubmodule v E u).1 hu
    exact ⟨a, key a hfix, rfl⟩
  have hall : ∀ a, Ω.mulVec a = 0 := by
    intro a
    obtain ⟨x, hx, hxa⟩ := hsp (hle ((mem_imageCoordinateSubmodule v E _).2 ⟨a, rfl⟩))
    rw [← hg hxa]
    exact hx
  ext i j
  have := congrFun (hall (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
