import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.UnitaryGroup.HaarSupport

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothIwasawaBounds (cpt unitary_inv₂ unitary_mul)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ν : Measure (GL (Fin n) 𝕜)}

theorem sq_int (f : GL (Fin n) 𝕜 → ℂ) : ∫ o, conj (f o) * f o ∂ν = ((∫ o, ‖f o‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]; congr 1; funext o; rw [Complex.conj_mul']; push_cast; rfl

theorem int_r (hν : NuK ν) {f : GL (Fin n) 𝕜 → ℝ} (hf : Continuous f) : Integrable f ν := by
  have := hν.1
  obtain ⟨C, hC⟩ := (cpt (𝕜 := 𝕜) (n := n)).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hν.2.1.mono fun o ho => hC o ho)

theorem exists_orthonormal_expansion_unitary (hν : NuK ν) (𝒮 : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ 𝒮] (hc : ∀ θ ∈ 𝒮, Continuous θ) :
    ∃ (m : ℕ) (e : Fin m → GL (Fin n) 𝕜 → ℂ), (∀ a, e a ∈ 𝒮) ∧ ∀ θ ∈ 𝒮, ∀ x, IsUnitaryGL x → θ x = ∑ a, (∫ o, conj (e a o) * θ o ∂ν) * e a x := by
  let 𝒩 : Submodule ℂ 𝒮 :=
    { carrier := {θ | ∀ o, IsUnitaryGL o → θ.1 o = 0}
      add_mem' := fun {a b} ha hb o ho => by show a.1 o + b.1 o = 0; rw [ha o ho, hb o ho, add_zero]
      zero_mem' := fun o _ => rfl
      smul_mem' := fun c a ha o ho => by show c * a.1 o = 0; rw [ha o ho, mul_zero] }
  obtain ⟨q, hq⟩ := 𝒩.exists_isCompl
  have cq : ∀ x : q, Continuous x.1.1 := fun x => hc _ x.1.2
  have ii : ∀ x y : q, Integrable (fun o => conj (x.1.1 o) * y.1.1 o) ν := fun x y =>
    int_c hν ((Complex.continuous_conj.comp (cq x)).mul (cq y))
  let cd : InnerProductSpace.Core ℂ q :=
    { inner := fun x y => ∫ o, conj (x.1.1 o) * y.1.1 o ∂ν
      conj_inner_symm := fun x y => by
        show conj (∫ o, conj (y.1.1 o) * x.1.1 o ∂ν) = ∫ o, conj (x.1.1 o) * y.1.1 o ∂ν
        rw [← integral_conj]; congr 1; funext o; simp [mul_comm]
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (∫ o, conj (x.1.1 o) * x.1.1 o ∂ν)
        rw [sq_int]; simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
        exact integral_nonneg fun o => sq_nonneg _
      add_left := fun x y z => by
        show ∫ o, conj (x.1.1 o + y.1.1 o) * z.1.1 o ∂ν = _
        rw [← integral_add (ii x z) (ii y z)]; congr 1; funext o; rw [map_add, add_mul]
      smul_left := fun x y r => by
        show ∫ o, conj (r * x.1.1 o) * y.1.1 o ∂ν = conj r * ∫ o, conj (x.1.1 o) * y.1.1 o ∂ν
        rw [← integral_const_mul]; congr 1; funext o; rw [map_mul, mul_assoc]
      definite := fun x h => by
        have h1 : ∫ o, conj (x.1.1 o) * x.1.1 o ∂ν = 0 := h
        rw [sq_int, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun o => sq_nonneg _) (int_r hν ((cq x).norm.pow 2))] at h1
        have h2 : ∀ᵐ o ∂ν, x.1.1 o = 0 := h1.mono fun o ho => by simpa using ho
        have h3 := supp hν (cq x) h2
        exact Subtype.ext (Submodule.disjoint_def.1 hq.disjoint x.1 h3 x.2) }
  obtain ⟨m, b, hb⟩ := exists_sum_inner_smul_eq cd
  refine ⟨m, fun a => (b a).1.1, fun a => (b a).1.2, fun θ hθ x hx => ?_⟩
  obtain ⟨nn, hn, y, hy, hsum⟩ := Submodule.mem_sup.1 (hq.sup_eq_top ▸ Submodule.mem_top : (⟨θ, hθ⟩ : 𝒮) ∈ 𝒩 ⊔ q)
  have hθ' : ∀ o, IsUnitaryGL o → θ o = y.1 o := fun o ho => by
    have := congrFun (congrArg Subtype.val hsum) o
    have e : nn.1 o + y.1 o = θ o := this
    rw [← e, hn o ho, zero_add]
  have e1 := congrArg (fun z : q => z.1.1 x) (hb ⟨y, hy⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at e1
  rw [hθ' x hx, ← e1]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact integral_congr_ae (hν.2.1.mono fun o ho => by simp only; rw [hθ' o ho])

end GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
