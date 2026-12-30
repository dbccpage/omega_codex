import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

instance sp_nf (p : F[X]) : NumberField (SplittingField p) :=
  haveI : CharZero (SplittingField p) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  haveI : FiniteDimensional ℚ (SplittingField p) := Module.Finite.trans F _
  { }

abbrev kummerSplittingField₂ (F : Type) [Field F] (M : ℕ) (c : F) : Type := SplittingField (X ^ M - C c)

theorem isGalois_kummerSplittingField (M : ℕ) (c : F) (hM : 0 < M) (hc : c ≠ 0) : IsGalois F (kummerSplittingField₂ F M c) :=
  IsGalois.of_separable_splitting_field (separable_X_pow_sub_C c (by exact_mod_cast hM.ne') hc)

theorem exists_root_kummerSplittingField (M : ℕ) (c : F) (hM : 0 < M) :
    ∃ α : kummerSplittingField₂ F M c, α ^ M = algebraMap F _ c := by
  have : NeZero M := ⟨hM.ne'⟩
  exact ⟨rootOfSplitsXPowSubC (NeZero.pos M) c _, rootOfSplitsXPowSubC_pow c _⟩

theorem kummerSplittingField_aut_eq_one_of_fix_root {M : ℕ} {ζ c : F} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) {α : kummerSplittingField₂ F M c}
    (hα : α ^ M = algebraMap F _ c) (σ : kummerSplittingField₂ F M c ≃ₐ[F] kummerSplittingField₂ F M c) (h : σ α = α) :
    σ = 1 := by
  have hroots : Set.EqOn (σ : kummerSplittingField₂ F M c →ₐ[F] kummerSplittingField₂ F M c) (AlgHom.id F _)
      ((X ^ M - C c).rootSet (kummerSplittingField₂ F M c)) := by
    intro x hx
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero hM c)] at hx
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hx
    have hx' : x ^ M = algebraMap F _ c := sub_eq_zero.mp hx
    have hmem : x ∈ nthRoots M (algebraMap F (kummerSplittingField₂ F M c) c) := (mem_nthRoots hM).mpr hx'
    rw [(hζ.map_of_injective (algebraMap F (kummerSplittingField₂ F M c)).injective).nthRoots_eq hα] at hmem
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hmem
    simp [h]
  have h2 := AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) hroots
  ext x
  have := congrArg (fun f : kummerSplittingField₂ F M c →ₐ[F] kummerSplittingField₂ F M c => f x) h2
  simpa using this

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
