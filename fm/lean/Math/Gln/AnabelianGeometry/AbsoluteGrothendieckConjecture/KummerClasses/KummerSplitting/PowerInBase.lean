import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem root_pow_finrank_mem_range_algebraMap [FiniteDimensional F E] [IsGalois F E] {M : ℕ} (hM : 0 < M) {ζ : F}
    (hζ : IsPrimitiveRoot ζ M) {c : F} {α : E} (hα : α ^ M = algebraMap F E c) :
    ∃ y : F, algebraMap F E y = α ^ Module.finrank F E := by
  have hζE := hζ.map_of_injective (algebraMap F E).injective
  have hj : ∀ σ : E ≃ₐ[F] E, ∃ j : ℕ, σ α = algebraMap F E (ζ ^ j) * α := by
    intro σ
    have hpow : (σ α) ^ M = algebraMap F E c := by rw [← map_pow, hα, σ.commutes]
    have hmem : σ α ∈ nthRoots M (algebraMap F E c) := (mem_nthRoots hM).mpr hpow
    rw [hζE.nthRoots_eq hα] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    exact ⟨j, by rw [← hj, map_pow]⟩
  choose j hj using hj
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  set w : F := ∏ σ : E ≃ₐ[F] E, ζ ^ j σ with hw
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ hζ0
  have hn := Algebra.norm_eq_prod_automorphisms F α
  simp only [hj] at hn
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod] at hn
  refine ⟨Algebra.norm F α / w, ?_⟩
  rw [map_div₀, hn, ← hw, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr hw0)]
  rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
