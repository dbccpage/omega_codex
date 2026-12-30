import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.UnitaryGroup.OrthonormalExpansion

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothIwasawaBounds (cpt unitary_inv₂ unitary_mul)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ν : Measure (GL (Fin n) 𝕜)}

def kk {m : ℕ} (e : Fin m → GL (Fin n) 𝕜 → ℂ) (b o : GL (Fin n) 𝕜) : ℂ := ∑ a, e a b * conj (e a o)

theorem uk1 : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]

section
variable {m : ℕ} {e : Fin m → GL (Fin n) 𝕜 → ℂ} (ce : ∀ a, Continuous (e a))
include ce

theorem continuous_kk_right (b : GL (Fin n) 𝕜) : Continuous (kk e b) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (Complex.continuous_conj.comp (ce a))

theorem continuous_kk_left (y : GL (Fin n) 𝕜) : Continuous fun b => kk e b y :=
  continuous_finsetSum _ fun a _ => (ce a).mul continuous_const

theorem sum_int (hν : NuK ν) {φ : GL (Fin n) 𝕜 → ℂ} (hφ : Continuous φ) (b : GL (Fin n) 𝕜) :
    ∫ o, kk e b o * φ o ∂ν = ∑ a, (∫ o, conj (e a o) * φ o ∂ν) * e a b := by
  unfold kk
  simp_rw [Finset.sum_mul]
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin m)), Integrable (fun o => e a b * conj (e a o) * φ o) ν := fun a _ =>
    int_c hν ((continuous_const.mul (Complex.continuous_conj.comp (ce a))).mul hφ)
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_mul_const]; congr 1; funext o; ring
end

theorem conj_kk_symm {m : ℕ} (e : Fin m → GL (Fin n) 𝕜 → ℂ) (b o : GL (Fin n) 𝕜) : conj (kk e b o) = kk e o b := by
  unfold kk; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

theorem main : St_rk := by
  intro 𝕜 _ n ν 𝒮 hν hfd hc hst
  obtain ⟨m, e, he, hx⟩ := exists_orthonormal_expansion_unitary hν 𝒮 hc
  have ce : ∀ a, Continuous (e a) := fun a => hc _ (he a)
  have rep : ∀ θ ∈ 𝒮, ∀ b, IsUnitaryGL b → θ b = ∫ o, kk e b o * θ o ∂ν := fun θ hθ b hb => by
    rw [sum_int ce hν (hc θ hθ), hx θ hθ b hb]
  have kS : ∀ y, (fun b => kk e b y) ∈ 𝒮 := fun y => by
    have : (fun b => kk e b y) = ∑ a, conj (e a y) • e a := by
      funext b; simp only [kk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [this]; exact 𝒮.sum_mem fun a _ => 𝒮.smul_mem _ (he a)
  have pA : ∀ θ ∈ 𝒮, ∀ y, IsUnitaryGL y → ∫ o, conj (θ o) * kk e o y ∂ν = conj (θ y) := fun θ hθ y hy => by
    rw [rep θ hθ y hy, ← integral_conj]; congr 1; funext o
    rw [map_mul, conj_kk_symm, mul_comm]
  have inv : ∀ g b y, IsUnitaryGL g → IsUnitaryGL b → IsUnitaryGL y → kk e (g * b) (g * y) = kk e b y := by
    intro g b y hg hb hy
    obtain ⟨B', hB', hB⟩ := hst _ (kS (g * y)) g hg
    have hD : B' - (fun b => kk e b y) ∈ 𝒮 := 𝒮.sub_mem hB' (kS y)
    have h0 : ∀ θ ∈ 𝒮, ∫ o, conj (θ o) * (B' - fun b => kk e b y) o ∂ν = 0 := by
      intro θ hθ
      obtain ⟨θ'', hθ'', ht⟩ := hst θ hθ g⁻¹ (unitary_inv₂ hg)
      have c1 : Continuous fun o => conj (θ o) * B' o := (Complex.continuous_conj.comp (hc θ hθ)).mul (hc _ hB')
      have c2 : Continuous fun o => conj (θ o) * kk e o y := (Complex.continuous_conj.comp (hc θ hθ)).mul (continuous_kk_left ce y)
      have e1 : ∫ o, conj (θ o) * B' o ∂ν = conj (θ y) := by
        have c3 : Continuous fun o => conj (θ'' o) * kk e o (g * y) := (Complex.continuous_conj.comp (hc _ hθ'')).mul (continuous_kk_left ce _)
        rw [← show θ'' (g * y) = θ y by rw [ht _ (unitary_mul hg hy)]; simp, ← pA θ'' hθ'' _ (unitary_mul hg hy), ← int_left hν c3 hg]
        refine integral_congr_ae (hν.2.1.mono fun o ho => ?_)
        simp only
        rw [hB o ho, ht _ (unitary_mul hg ho)]; simp
      have : (fun o => conj (θ o) * (B' - fun b => kk e b y) o) = fun o => conj (θ o) * B' o - conj (θ o) * kk e o y := by
        funext o; simp only [Pi.sub_apply]; ring
      rw [this, integral_sub (int_c hν c1) (int_c hν c2), e1, pA θ hθ y hy, sub_self]
    have h1 := hx _ hD b hb
    rw [Finset.sum_eq_zero fun a _ => by rw [h0 _ (he a), zero_mul]] at h1
    have h2 : B' b - kk e b y = 0 := h1
    rw [← hB b hb]; exact sub_eq_zero.1 h2
  refine ⟨kk e 1, continuous_kk_right ce 1, fun θ hθ o' ho' => ?_, fun φ hφ => ?_⟩
  · obtain ⟨θ', hθ', ht⟩ := hst θ hθ o' ho'
    have : θ o' = θ' 1 := by rw [ht 1 uk1, mul_one]
    rw [this, rep θ' hθ' 1 uk1]
    exact integral_congr_ae (hν.2.1.mono fun o ho => by simp only; rw [ht o ho])
  · refine ⟨∑ a, (∫ o, conj (e a o) * φ o ∂ν) • e a, 𝒮.sum_mem fun a _ => 𝒮.smul_mem _ (he a), fun o' ho' => ?_⟩
    have c1 : Continuous fun o => kk e 1 (o'⁻¹ * o) * φ o := ((continuous_kk_right ce 1).comp (continuous_GL_mul_left _)).mul hφ
    have e1 : ∫ o, kk e 1 o * φ (o' * o) ∂ν = ∫ o, kk e 1 (o'⁻¹ * o) * φ o ∂ν := by
      rw [← int_left hν c1 ho']; congr 1; funext o; simp
    rw [e1]
    have e2 : ∫ o, kk e 1 (o'⁻¹ * o) * φ o ∂ν = ∫ o, kk e o' o * φ o ∂ν :=
      integral_congr_ae (hν.2.1.mono fun o ho => by
        simp only
        rw [← inv o' 1 (o'⁻¹ * o) ho' uk1 (unitary_mul (unitary_inv₂ ho') ho)]; simp)
    rw [e2, sum_int ce hν hφ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
