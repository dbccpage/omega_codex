import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.PolynomialGaussianTranslates

open Matrix MeasureTheory
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace

section
variable {n : ℕ}

theorem orth_inv {o : GL (Fin n) ℝ} (h : transposeInverse₃ o = o) : o.inv = o.valᵀ := by
  have h2 : o.invᵀ = o.val := congrArg Units.val h
  rw [← h2, transpose_transpose]

theorem ev_swap {p q : ℕ} (P : MvPolynomial (Fin p × Fin q) ℂ) (x : Fin q → Fin p → ℝ) :
    ev (MvPolynomial.rename Prod.swap P) x = ev P (fun a b => x b a) := by
  show MvPolynomial.eval (fun r => ((x r.1 r.2 : ℝ) : ℂ)) (MvPolynomial.rename Prod.swap P) =
    MvPolynomial.eval (fun r => ((x r.2 r.1 : ℝ) : ℂ)) P
  rw [MvPolynomial.eval_rename]; rfl

theorem poly_left (P : MvPolynomial (Fin n × Fin n) ℂ) : ∃ W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ),
    FiniteDimensional ℂ W ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ, ∃ B ∈ W, ∀ κ : Mx n ℝ,
      ev P (of.symm (x * of κ)) = ev B κ := by
  obtain ⟨W, hW, h⟩ := T2_fin (lin_mem P)
  exact ⟨W, hW, fun x => by obtain ⟨B, hB, e⟩ := h x; exact ⟨B, hB, fun κ => e κ⟩⟩

theorem poly_right (P : MvPolynomial (Fin n × Fin n) ℂ) : ∃ W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ),
    FiniteDimensional ℂ W ∧ ∀ κ : Matrix (Fin n) (Fin n) ℝ, ∃ B ∈ W, ∀ o : Mx n ℝ,
      ev P (of.symm (of o * κ)) = ev B o := by
  obtain ⟨W, hW, h⟩ := poly_left (MvPolynomial.rename Prod.swap P)
  refine ⟨W.map (MvPolynomial.rename Prod.swap).toLinearMap, inferInstance, fun κ => ?_⟩
  obtain ⟨B, hB, e⟩ := h κᵀ
  refine ⟨MvPolynomial.rename Prod.swap B, Submodule.mem_map_of_mem hB, fun o => ?_⟩
  rw [ev_swap, ← e (fun a b => o b a), ev_swap]
  congr 1
  funext a b
  simp only [of_symm_apply, mul_apply, transpose_apply, of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem deg_bound {σ : Type} (W : Submodule ℂ (MvPolynomial σ ℂ)) [FiniteDimensional ℂ W] :
    ∃ d, ∀ B ∈ W, B.totalDegree ≤ d := by
  let b := Module.finBasis ℂ W
  refine ⟨Finset.univ.sup fun i => (b i : MvPolynomial σ ℂ).totalDegree, fun B hB => ?_⟩
  have hB' : B = ∑ i, b.repr ⟨B, hB⟩ i • (b i : MvPolynomial σ ℂ) := by
    have h2 : ((∑ i, b.repr ⟨B, hB⟩ i • b i : W) : MvPolynomial σ ℂ) = B := by rw [b.sum_repr]
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm
  rw [hB']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    (Finset.le_sup (f := fun i => (b i : MvPolynomial σ ℂ).totalDegree) (Finset.mem_univ i))

def IndS (χ : ℕ → ℝˣ → ℂ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | Ind χ f}
  add_mem' := fun {f g} hf hg y t x hy => by
    simp only [Pi.add_apply, hf y t x hy, hg y t x hy, mul_add]
  zero_mem' := fun y t x hy => by simp
  smul_mem' := fun c f hf y t x hy => by
    simp only [Pi.smul_apply, smul_eq_mul, hf y t x hy]; ring

theorem exists_bn_real (g : GL (Fin n) ℝ) : ∃ C, HasEntriesBoundedBy C g := by
  have h : ∀ a b, ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity)
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity)
        (Finset.mem_univ a))
  exact ⟨_, fun a b => ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (h a b),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h a b)⟩⟩

theorem ind_zero (hr2 : St_r2) {χ : ℕ → ℝˣ → ℂ} {F : GL (Fin n) ℝ → ℂ} (hF : Ind χ F)
    (h : ∀ o, transposeInverse₃ o = o → F o = 0) : F = 0 := by
  funext g
  obtain ⟨C, hC⟩ := exists_bn_real g
  obtain ⟨y, t, x, hy, hx, rfl, -⟩ := (hr2 n).2.2 g C hC
  rw [hF y t x hy, h x hx, mul_zero]; rfl

theorem ind_ext (hr2 : St_r2) {χ : ℕ → ℝˣ → ℂ} {F G : GL (Fin n) ℝ → ℂ} (hF : Ind χ F) (hG : Ind χ G)
    (h : ∀ o, transposeInverse₃ o = o → F o = G o) : F = G := by
  have := ind_zero hr2 ((IndS χ).sub_mem hF hG) (fun o ho => by simp [h o ho])
  exact sub_eq_zero.mp this

def OrthogonalRestriction₂ (n : ℕ) : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ({o : GL (Fin n) ℝ // transposeInverse₃ o = o} → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun o : {o : GL (Fin n) ℝ // transposeInverse₃ o = o} => o.1)

def OrthogonalEvaluation (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] ({o : GL (Fin n) ℝ // transposeInverse₃ o = o} → ℂ) where
  toFun B := fun o => evM B o.1.val
  map_add' B B' := by funext o; simp [evM]
  map_smul' c B := by funext o; simp [evM]

theorem fd_of_ind (hr2 : St_r2) (χ : ℕ → ℝˣ → ℂ) (S : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (hS : S ≤ IndS χ)
    (W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ f ∈ S, ∃ B ∈ W, ∀ o, transposeInverse₃ o = o → f o = evM B o.val) : FiniteDimensional ℂ S := by
  have hinj : Function.Injective ((OrthogonalRestriction₂ n).domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (ind_zero hr2 (hS f.2) (fun o ho => congrFun hf ⟨o, ho⟩))
  have hle : LinearMap.range ((OrthogonalRestriction₂ n).domRestrict S) ≤ W.map (OrthogonalEvaluation n) := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨B, hB, e⟩ := hW f f.2
    exact ⟨B, hB, funext fun o => (e o.1 o.2).symm⟩
  have : FiniteDimensional ℂ (LinearMap.range ((OrthogonalRestriction₂ n).domRestrict S)) := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional (LinearEquiv.ofInjective _ hinj).symm

end
end GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
