import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

theorem intermediateField_bot_ne_top_of_finrank_prime {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra F₁ F₂]
    [FiniteDimensional F₁ F₂] {l : ℕ} (hl : l.Prime) (hr : Module.finrank F₁ F₂ = l) :
    (⊥ : IntermediateField F₁ F₂) ≠ ⊤ := by
  intro h
  have h1 := congrArg (fun E : IntermediateField F₁ F₂ => Module.finrank F₁ E) h
  simp only [IntermediateField.finrank_bot, IntermediateField.finrank_top', hr] at h1
  exact hl.one_lt.ne h1

theorem exists_kummer_generator_of_finrank_prime {K F₁ F₂ : Type} [Field K] [IsAlgClosed K] [Field F₁]
    [Algebra K F₁] [Field F₂] [Algebra F₁ F₂] [FiniteDimensional F₁ F₂] [IsGalois F₁ F₂]
    {l : ℕ} (hl : l.Prime) (hlK : (l : K) ≠ 0) (hr : Module.finrank F₁ F₂ = l) :
    ∃ (y : F₂) (f : F₁ˣ), y ^ l = algebraMap F₁ F₂ (f : F₁) ∧
      IntermediateField.adjoin F₁ {y} = ⊤ ∧ f ∉ twPow F₁ l := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed₄ (k := K) hl.pos hlK
  have hζ1 : IsPrimitiveRoot (algebraMap K F₁ ζ) l := hζ.map_of_injective (algebraMap K F₁).injective
  have : Fact l.Prime := ⟨hl⟩
  have : IsCyclic (F₂ ≃ₐ[F₁] F₂) := isCyclic_of_prime_card (p := l) (by
    rw [IsGalois.card_aut_eq_finrank, hr])
  have hne : (primitiveRoots (Module.finrank F₁ F₂) F₁).Nonempty :=
    ⟨_, (mem_primitiveRoots (by rw [hr]; exact hl.pos)).2 (hr ▸ hζ1)⟩
  obtain ⟨α, ⟨a, ha⟩, htop⟩ := exists_root_adjoin_eq_top_of_isCyclic F₁ F₂ hne
  rw [hr] at ha
  have hbt := intermediateField_bot_ne_top_of_finrank_prime hl hr
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hbt
    rw [← htop, eq_comm, IntermediateField.adjoin_simple_eq_bot_iff]
    exact zero_mem _
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hα0
    simpa [hl.ne_zero] using ha.symm
  refine ⟨α, Units.mk0 a ha0, by simpa using ha.symm, htop, ?_⟩
  rintro ⟨u, hu⟩
  have hu' : (u : F₁) ^ l = a := by
    have := congrArg Units.val hu
    simpa using this
  have hζ2 : IsPrimitiveRoot (algebraMap F₁ F₂ (algebraMap K F₁ ζ)) l :=
    hζ1.map_of_injective (algebraMap F₁ F₂).injective
  have hu0 : algebraMap F₁ F₂ (u : F₁) ≠ 0 := by simp
  have hpow : (α / algebraMap F₁ F₂ (u : F₁)) ^ l = 1 := by
    rw [div_pow, ← map_pow, hu', ha, div_self (pow_ne_zero _ hα0)]
  obtain ⟨i, -, hi⟩ := hζ2.eq_pow_of_pow_eq_one hpow
  have hαeq : α = algebraMap F₁ F₂ ((algebraMap K F₁ ζ) ^ i * (u : F₁)) := by
    rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hu0]
  apply hbt
  rw [← htop, eq_comm, IntermediateField.adjoin_simple_eq_bot_iff, hαeq]
  exact IntermediateField.algebraMap_mem _ _

end G
end PadicSections
