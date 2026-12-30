import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.FrobeniusClasses
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.AdditiveLimits
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.CayleyHamilton

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Rigid Rigid.Purity
open Integers (placesOver)
open scoped ComplexConjugate

def Rigid.Purity.twiceRe (u : ℂ) : ℂ →ₗ[ℝ] ℝ := (2 : ℝ) • Complex.reLm ∘ₗ .mulLeft ℝ u

theorem Rigid.Purity.coe_part (u x) : (twiceRe u x : ℂ) = u * x + conj (u * x) := (Complex.add_conj _).symm

theorem Rigid.Purity.isIntegral_part {x} (i : IsIntegral ℤ x) (k : ℕ) : IsIntegral ℤ (twiceRe (.I ^ k) x) :=
  have i := ((Complex.isIntegral_I ℤ).pow k).mul i
  (isIntegral_algHom_iff Complex.ofRealHom.toIntAlgHom Complex.ofReal_injective).1 <|
    show IsIntegral ℤ (twiceRe _ x : ℂ) from coe_part _ _ ▸ i.add (i.map (starRingEnd ℂ).toIntAlgHom)

open NumberField in
theorem Rigid.Purity.exists_parts (E : Subfield ℂ) [NumberField E] : ∃ F : Subfield ℝ, NumberField F ∧ ∀ k : Fin 2, ∀ x ∈ E, twiceRe (.I ^ k.1) x ∈ F := by
  let s := Set.range fun i : Fin 2 × _ => twiceRe (.I ^ i.1.1) (integralBasis E i.2)
  have int (i) : IsIntegral ℤ (integralBasis E i : ℂ) := by
    rw [integralBasis_apply]; exact (RingOfIntegers.isIntegral_coe _).map E.subtype.toIntAlgHom
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by rintro _ ⟨i, rfl⟩; exact (isIntegral_part (int i.2) i.1).tower_top)
  refine ⟨(IntermediateField.adjoin ℚ s).toSubfield, NumberField.of_module_finite ℚ (IntermediateField.adjoin ℚ s), fun k x m => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : _ → ℚ, ∑ i, c i • (integralBasis E i : ℂ) = x :=
    ⟨_, by simpa only [map_sum, map_rat_smul, Subfield.coe_subtype] using congrArg E.subtype ((integralBasis E).sum_repr ⟨x, m⟩)⟩
  simp only [map_sum, map_rat_smul, IntermediateField.mem_toSubfield]
  exact sum_mem fun i _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin ℚ s ⟨(k, i), rfl⟩)

theorem Rigid.Purity.norm_part_le {x : ℂ} {B} (b : ∀ σ : ℂ →+* ℂ, ‖σ x‖ ≤ B) (k : ℕ) (σ : ℂ →+* ℂ) : ‖σ (twiceRe (.I ^ k) x)‖ ≤ B * 2 := by
  have : ‖σ .I‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 4) (by simp [← map_pow]) (by simp)
  rw [coe_part, map_add, mul_two]
  exact norm_add_le_of_le (by simpa [this] using b σ) (by simpa [this] using b (σ.comp conj))

theorem Stage.superrigidity {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) (R : Rep Z) (all : ∀ z, z ∈ R.H)
    (f : Matrix (Fin R.d) (Fin R.d) ℂ →ₗ[ℂ] ℂ) (E : Subfield ℂ) [NumberField E] (C : ℕ)
    (integral : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p,
      let x := f (R.Θ (S.T.θ (p, v))); x ∈ E ∧ IsIntegral ℤ x ∧ ∀ y ∈ (minpoly ℚ x).aroots ℂ, ‖y‖ ≤ p ^ C) :
    ∃ 𝒮 : Submodule ℝ C(Z, ℝ), FiniteDimensional ℝ 𝒮 ∧ (∀ Φ ∈ 𝒮, ∀ g, Φ.comp (.mulRight g) ∈ 𝒮) ∧
      ∀ ξ (ψ : ℕ → Z → ℝ), Tendsto ξ atTop atTop → (∀ j, ∃ l : E →ₗ[ℚ] ℝ, ∀ z m, ψ j z = l ⟨f (R.Θ z), m⟩) →
        (∀ B, ∃ K, Rarely S.Θ.primes ξ B fun j ω => K < |ψ j (S.T.θ ω)|) → ∃ Φ ∈ 𝒮, ∃ e : ℕ → ℕ, StrictMono e ∧ ConvergesTo S.T (ξ ∘ e) (ψ ∘ e) Φ := by
  obtain ⟨F, field, mem⟩ := exists_parts E
  have int (k : Fin 2) : IsIntegralIn S.T F fun z => twiceRe (.I ^ k.1) (f (R.Θ z)) := ⟨field, C + 1, integral.mono fun p h => h.mono fun v ⟨m, i, b⟩ =>
    ⟨mem k _ m, isIntegral_part i k, fun σ => (norm_part_le (fun σ => b _ (map_mem_aroots i σ)) k σ).trans (by
      rw [pow_succ]; gcongr; exact_mod_cast p.2.two_le)⟩⟩
  have eq (u z) : (twiceRe u ∘ₗ f.restrictScalars ℝ) (hom R all z) = twiceRe u (f (R.Θ z)) := LinearMap.comp_apply ..
  obtain ⟨M, h, -, k⟩ := exists_integral_frame (T := S.T) (E := F) (hom R all) (theta_real R) (fun k : Fin 2 => twiceRe (.I ^ k.1) ∘ₗ f.restrictScalars ℝ)
    (by simpa only [eq] using int)
  simp only [eq] at k
  choose x e using k
  obtain ⟨𝒮, fin, st, k⟩ := exists_limits S h (x := x 0) (y := x 1) (E := F) (by rw [e]; exact int 0) (by rw [e]; exact int 1)
  refine ⟨𝒮, fin, st, fun ξ ψ r lin => ?_⟩
  choose l eq using lin
  obtain ⟨π, inv⟩ := E.subtype.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let σ (u : ℂ) (j) : ℝ →+ ℝ := .mk' (fun t => l j (π (u * t))) (by simp [mul_add])
  refine k ξ ψ (σ (1 / 2)) (σ (-.I / 2)) r (integral.mono fun p h => h.mono fun v ⟨m, _⟩ j => ?_)
  simp only [eq j _ m, σ, AddMonoidHom.mk'_apply, ← map_add, e]
  refine congrArg (l j) ((show π _ = ⟨_, m⟩ from LinearMap.congr_fun inv ⟨_, m⟩).symm.trans (congrArg π ?_))
  apply Complex.ext <;> simp [twiceRe] <;> ring

end FiniteCoverTheory
