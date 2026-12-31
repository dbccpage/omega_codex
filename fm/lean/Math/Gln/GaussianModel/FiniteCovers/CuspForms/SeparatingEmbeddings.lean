import Gln.GaussianModel.FiniteCovers.CuspForms.InfinityTypes
import Gln.GaussianModel.FiniteCovers.CuspForms.DerivativesAtInfinity
import Gln.GaussianModel.FiniteCovers.CuspForms.UnitaryCharacters

noncomputable section
namespace FiniteCoverTheory.Forms
open NumberField Filter GaussianFoundations.Ideles Automorphic Automorphic.Vectors Automorphic.Standard
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem eq_one_of_chars {c : Class F} (h : ∀ χ : Class F →ₜ* Circle, χ c = 1) : c = 1 := by
  refine by_contra fun n => (Standard.exists_char (by_contra fun z => ?_) n).elim fun χ n => n (h χ)
  have : Circle.exp (Real.pi / pos c * pos c) = 1 :=
    h ⟨.mk' (fun x => Circle.exp (Real.pi / pos c * pos x)) (by simp [mul_add]), show Continuous fun x => Circle.exp _ by fun_prop⟩
  exact Circle.exp_pi_ne_one (by rwa [div_mul_cancel₀ _ z] at this)

theorem embAt_of_types {x : mixedSpace F} (h : ∀ χ μ, HasType χ μ → ∑ σ, μ σ * embAt σ x = 0) (σ) : embAt σ x = 0 := by
  have one (t : ℝ) : Complex.exp (t * embAt σ x) = 1 := by
    obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff _).1 <| eq_one_of_chars (F := F) (c := archIdele (expUnit (t • x))) fun χ => Circle.ext <| by
      obtain ⟨μ, type⟩ := exists_type χ
      simp [type _, mul_left_comm _ (t : ℂ), ← Finset.mul_sum, h χ μ type]
    replace e : diag a = archIdele (expUnit (t • x)) := e
    obtain ⟨v⟩ : Nonempty (Place F) := (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField F)).nonempty
    obtain rfl : a = 1 := by simpa using congr(ev v ($e).1)
    simpa [embAt_expUnit] using congr(embAt σ (arch ($e).1)).symm
  simpa [one] using ((hasDerivAt_mul_const (embAt σ x)).cexp.comp_ofReal (z := 0)).deriv.symm

theorem exists_type_ne {σ τ : F →+* ℂ} (n : σ ≠ τ) : ∃ χ μ, HasType χ μ ∧ μ σ ≠ μ τ := by
  have delta (σ : F →+* ℂ) : ∃ x y, ∀ ρ, embAt ρ x - I * embAt ρ y = if ρ = σ then 1 else 0 := by
    refine ⟨Statement.atEmbedding σ (InfinitePlace.mk σ).mult⁻¹, Statement.atEmbedding σ (I / (InfinitePlace.mk σ).mult), fun ρ => ?_⟩
    have : ((InfinitePlace.mk σ).mult : ℂ) ≠ 0 := Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero
    simp only [embAt_atEmbedding, map_inv₀, map_div₀, map_natCast, Complex.conj_I]
    split_ifs <;> field_simp <;> norm_num
  obtain ⟨x, y, a⟩ := delta σ
  obtain ⟨x', y', b⟩ := delta τ
  have e (ρ) : embAt ρ (x - x') - I * embAt ρ (y - y') = (if ρ = σ then 1 else 0) - if ρ = τ then 1 else 0 := by
    rw [← a, ← b, map_sub, map_sub]; ring
  generalize x - x' = x, y - y' = y at e
  by_contra! h
  have (χ μ) (type : HasType χ μ) : ∑ σ, μ σ * embAt σ x = 0 ∧ ∑ σ, μ σ * embAt σ y = 0 := by
    have re (x) : (∑ σ, μ σ * embAt σ x).re = 0 := Real.exp_eq_one_iff _ |>.1 (by rw [← Complex.norm_exp, ← type, Circle.norm_coe])
    have : ∑ σ, μ σ * embAt σ x - I * ∑ σ, μ σ * embAt σ y = 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_left_comm I, ← mul_sub, e]; simp [mul_sub, h χ μ type]
    have p := re x; have q := re y
    generalize ∑ σ, μ σ * embAt σ x = u, ∑ σ, μ σ * embAt σ y = v at *
    simpa [Complex.ext_iff, p, q, and_comm] using this
  simpa [embAt_of_types (this · · · |>.1), embAt_of_types (this · · · |>.2), n] using e σ

variable (F) in
theorem exists_separating : ∃ (η : Class F →ₜ* Circle) (μ : _), HasType η μ ∧ Unramified η ∧ μ.Injective := by
  have (s : Finset ((F →+* ℂ) × (F →+* ℂ))) : ∃ χ μ, HasType χ μ ∧ ∀ p ∈ s, μ p.1 = μ p.2 → p.1 = p.2 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, (exists_type 1).imp fun _ h => ⟨h, by simp⟩⟩
    | cons p s _ ih =>
      obtain ⟨χ, μ, a, h⟩ := ih
      simp only [Finset.forall_mem_cons]
      by_cases n : p.1 = p.2
      · exact ⟨χ, μ, a, fun _ => n, h⟩
      obtain ⟨η, ν, b, ne⟩ := exists_type_ne n
      obtain ⟨k, e⟩ := (eventually_all.2 fun p : _ × _ => eventually_separates (μ p.1, ν p.1) (μ p.2, ν p.2)).exists
      refine ⟨_, _, a.mul (hasType_pow b k), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      exact ⟨fun z => (ne congr(($(e p z)).2)).elim, fun q m z => h q m congr(($(e q z)).1)⟩
  obtain ⟨χ, μ, type, h⟩ := this .univ
  obtain ⟨k, n, un⟩ := exists_unramified χ
  exact ⟨_, _, hasType_pow type k, un, fun σ τ e => h (σ, τ) (by simp) (by simpa [n] using e)⟩

end FiniteCoverTheory.Forms
