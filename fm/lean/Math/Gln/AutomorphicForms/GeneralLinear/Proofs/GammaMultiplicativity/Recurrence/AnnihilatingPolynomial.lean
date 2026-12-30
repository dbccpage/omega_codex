import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.DiagonalShift

open Polynomial
open scoped Classical

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

section gen
variable {Γ H : Type} [Group Γ] [Group H]

def RightTranslationMap₂ (x : Γ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) := LinearMap.funLeft ℂ ℂ (fun g => g * x)

@[simp] theorem rightTranslationMap_apply₂ (x : Γ) (ψ : Γ → ℂ) (g : Γ) : RightTranslationMap₂ x ψ g = ψ (g * x) := rfl

theorem rightTranslationMap_comp (x y : Γ) (ψ : Γ → ℂ) : RightTranslationMap₂ x (RightTranslationMap₂ y ψ) = RightTranslationMap₂ (x * y) ψ := by funext g; simp [mul_assoc]

def PP (j : H →* Γ) (φ : Γ → ℂ) (F : H → ℂ) : Submodule ℂ ((Γ → ℂ) × (H → ℂ)) := Submodule.span ℂ (Set.range fun x : H => (RightTranslationMap₂ (j x) φ, RightTranslationMap₂ x F))

variable {j : H →* Γ} {φ : Γ → ℂ} {F : H → ℂ}

theorem rightTranslate_pair_mem_PP (x : H) : (RightTranslationMap₂ (j x) φ, RightTranslationMap₂ x F) ∈ PP j φ F := Submodule.subset_span ⟨x, rfl⟩

theorem rightTranslate_mem_PP_of_mem {p : (Γ → ℂ) × (H → ℂ)} (hp : p ∈ PP j φ F) (x : H) : (RightTranslationMap₂ (j x) p.1, RightTranslationMap₂ x p.2) ∈ PP j φ F := by
  have h : (PP j φ F).map ((RightTranslationMap₂ (j x)).prodMap (RightTranslationMap₂ x)) ≤ PP j φ F := by
    rw [PP, Submodule.map_span_le]
    rintro _ ⟨y, rfl⟩
    have : ((RightTranslationMap₂ (j x)).prodMap (RightTranslationMap₂ x)) (RightTranslationMap₂ (j y) φ, RightTranslationMap₂ y F) = (RightTranslationMap₂ (j (x * y)) φ, RightTranslationMap₂ (x * y) F) := by
      simp only [LinearMap.prodMap_apply, rightTranslationMap_comp, map_mul]
    rw [this]; exact rightTranslate_pair_mem_PP _
  exact h (Submodule.mem_map_of_mem hp)

theorem snd_eq_zero_of_mem_pairSpan (rel : ∀ m : H →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * j x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0)
    {p : (Γ → ℂ) × (H → ℂ)} (hp : p ∈ PP j φ F) (h0 : p.1 = 0) : p.2 = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hp
  have h1 : ∀ g, c.sum (fun x a => a * φ (g * j x)) = 0 := by
    intro g
    have := congrFun h0 g
    simpa [Finsupp.sum, Prod.fst_sum, Finset.sum_apply] using this
  funext g
  have := rel c h1 g
  simpa [Finsupp.sum, Prod.snd_sum, Finset.sum_apply] using this

theorem snd_eq_of_fst_eq_of_mem_PP (rel : ∀ m : H →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * j x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0)
    {p p' : (Γ → ℂ) × (H → ℂ)} (hp : p ∈ PP j φ F) (hp' : p' ∈ PP j φ F) (h : p.1 = p'.1) : p.2 = p'.2 := by
  have := snd_eq_zero_of_mem_pairSpan rel ((PP j φ F).sub_mem hp hp') (by simp [h])
  exact sub_eq_zero.1 this

def RightTranslateSum₂ (w : H →₀ ℂ) : (H → ℂ) →ₗ[ℂ] (H → ℂ) := w.sum fun x a => a • RightTranslationMap₂ x
def TwG (j : H →* Γ) (w : H →₀ ℂ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) := w.sum fun x a => a • RightTranslationMap₂ (j x)

theorem Tw_apply (w : H →₀ ℂ) (Ψ : H → ℂ) (g : H) : RightTranslateSum₂ w Ψ g = w.sum fun x a => a * Ψ (g * x) := by
  simp [RightTranslateSum₂, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
theorem translateSum_along_apply (w : H →₀ ℂ) (ψ : Γ → ℂ) (g : Γ) : TwG j w ψ g = w.sum fun x a => a * ψ (g * j x) := by
  simp [TwG, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]

theorem TwG_Tw_mem_PP_of_mem {p : (Γ → ℂ) × (H → ℂ)} (hp : p ∈ PP j φ F) (w : H →₀ ℂ) : (TwG j w p.1, RightTranslateSum₂ w p.2) ∈ PP j φ F := by
  have : (TwG j w p.1, RightTranslateSum₂ w p.2) = ∑ x ∈ w.support, w x • (RightTranslationMap₂ (j x) p.1, RightTranslationMap₂ x p.2) := by
    simp only [TwG, RightTranslateSum₂, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (rightTranslate_mem_PP_of_mem hp x)

theorem translateSum_pow_mem_pairSpan {p : (Γ → ℂ) × (H → ℂ)} (hp : p ∈ PP j φ F) (w : H →₀ ℂ) (r : ℕ) : ((TwG j w ^ r) p.1, (RightTranslateSum₂ w ^ r) p.2) ∈ PP j φ F := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', pow_succ']
    exact TwG_Tw_mem_PP_of_mem ih w

theorem kill {V : Type} [AddCommGroup V] [Module ℂ V] (E : Submodule ℂ V) [FiniteDimensional ℂ E] (T : V →ₗ[ℂ] V) (hE : ∀ x ∈ E, T x ∈ E) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ x ∈ E, ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r • (T ^ r) x = 0 := by
  refine ⟨(T.restrict hE).charpoly, (LinearMap.charpoly_monic _).ne_zero, fun x hx => ?_⟩
  have h1 : ∀ (r : ℕ) (z : E), (((T.restrict hE) ^ r) z : V) = (T ^ r) z.1 := by
    intro r
    induction r with
    | zero => intro z; simp
    | succ r ih => intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.restrict_coe_apply, ih]
  have h2 := LinearMap.aeval_self_charpoly (T.restrict hE)
  rw [aeval_eq_sum_range] at h2
  have h3 := congrArg (fun L : E →ₗ[ℂ] E => ((L ⟨x, hx⟩ : E) : V)) h2
  simpa [LinearMap.sum_apply, h1] using h3
end gen

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation
