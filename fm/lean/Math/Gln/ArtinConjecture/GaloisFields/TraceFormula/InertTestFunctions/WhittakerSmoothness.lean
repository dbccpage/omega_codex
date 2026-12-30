import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertUnfolding
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertWhittakerFunction
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding
open ArtinGalois.EllipticWhittakerLocal

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {n : ℕ}

def bar : Q.x.G n →* Q.x.G n := GeneralLinearGroup.map (Q.σ : Q.x.K →+* Q.x.K)

theorem bar_val (g : Q.x.G n) : (bar Q g).val = Q.entrywiseConjugate g.val := rfl

theorem act_one_val (g : Q.x.G n) : Q.act 1 g.val = (g⁻¹ * bar Q g).val := by
  change g.val⁻¹ * 1 * Q.entrywiseConjugate g.val = (g⁻¹).val * (bar Q g).val
  rw [Matrix.mul_one, bar_val, Matrix.coe_units_inv]

theorem act_eq_fix (g g' : Q.x.G n) (h : Q.act 1 g.val = Q.act 1 g'.val) :
    ∃ b : Q.y.G n, g = GeneralLinearGroup.map Q.e.f b * g' := by
  have e1 : g⁻¹ * bar Q g = g'⁻¹ * bar Q g' := Units.ext (by rw [← act_one_val, ← act_one_val, h])
  set a := g * g'⁻¹ with ha_def
  have ha : bar Q a = a := by
    calc bar Q a = bar Q g * (bar Q g')⁻¹ := by simp [a, map_mul, map_inv]
      _ = g * (g⁻¹ * bar Q g) * (bar Q g')⁻¹ := by group
      _ = g * (g'⁻¹ * bar Q g') * (bar Q g')⁻¹ := by rw [e1]
      _ = a := by rw [ha_def]; group
  have hfix : ∀ i j, ∃ y, Q.e.f y = a.val i j := fun i j => by
    have h1 : Q.σ (a.val i j) = a.val i j := by
      have := congrArg (fun x : Q.x.G n => x.val i j) ha
      simpa [bar_val, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_apply] using this
    exact (Q.fix _).1 h1
  let bm : Matrix (Fin n) (Fin n) Q.y.K := Matrix.of fun i j => (hfix i j).choose
  have hbm : bm.map Q.e.f = a.val := Matrix.ext fun i j => (hfix i j).choose_spec
  have hdet : bm.det ≠ 0 := by
    intro h0
    have h2 : Q.e.f bm.det = a.val.det := by
      rw [RingHom.map_det]; exact congrArg Matrix.det hbm
    rw [h0, map_zero] at h2
    exact (Units.ne_zero (Matrix.GeneralLinearGroup.det a)) (by
      rw [Matrix.GeneralLinearGroup.val_det_apply]; exact h2.symm)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero bm hdet, ?_⟩
  have hb : GeneralLinearGroup.map Q.e.f (GeneralLinearGroup.mkOfDetNeZero bm hdet) = a := Units.ext hbm
  rw [hb, ha_def]; group

theorem tr_mul (a g : Q.x.G n) (W : Q.x.G n → ℂ) : Q.tr (a * g) W = Q.tr a (Q.tr g W) := by
  funext x; simp [QL.tr, mul_assoc]

theorem tr_mem (σ : LocalCorrespondence.Irr Q.x n) (ψ : AddChar Q.x.K Circle) (W : Q.x.G n → ℂ) (hW : W ∈ σ.Wh ψ)
    (g : Q.x.G n) : Q.tr g W ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π g a, hΛ, ?_⟩
  funext x
  simp [QL.tr, map_mul, Module.End.mul_apply]

end

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {m : ℕ}

theorem whittakerOrbitFunction_act_eq_period (σ : LocalCorrespondence.Irr Q.x (m + 1)) (hD : Q.Dist σ) (W : Q.x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh Q.Dx.ψ)
    (g : Q.x.G (m + 1)) : Q.InertTestFunctionOfWhittaker W (Q.act 1 g.val) = Q.per (Q.tr g W) := by
  have hex : ∃ g' : Q.x.G (m + 1), Q.act 1 g'.val = Q.act 1 g.val := ⟨g, rfl⟩
  unfold QL.InertTestFunctionOfWhittaker
  rw [dif_pos hex]
  obtain ⟨b, hb⟩ := act_eq_fix Q hex.choose g hex.choose_spec
  rw [hb, tr_mul]
  exact hD _ (tr_mem Q σ _ W hW g) b

theorem whittaker_right_invariant_open (σ : LocalCorrespondence.Irr Q.x (m + 1)) (ψ : AddChar Q.x.K Circle) (W : Q.x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh ψ) :
    ∃ V : Set (Q.x.G (m + 1)), IsOpen V ∧ (1 : Q.x.G (m + 1)) ∈ V ∧ ∀ y, ∀ v ∈ V, W (y * v) = W y := by
  obtain ⟨Λ, a, _, rfl⟩ := hW
  refine ⟨{g | σ.π g a = a}, σ.smooth a, by simp, fun y v hv => ?_⟩
  have hv' : σ.π v a = a := hv
  simp [map_mul, Module.End.mul_apply, hv']

end
end ArtinGaloisProofs.InertUnfolding
