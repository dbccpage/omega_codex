import Gln.ForMathlib.Valuation.Place.Chevalley
import Gln.ForMathlib.Valuation.IntegralClosure.Basic
import Gln.ForMathlib.Valuation.Place.Specialization

open MvPolynomial FunctionField Set

variable {R A K F σ : Type*} [CommRing R] [CommRing A] [Field K] [Field F] [IsAlgClosed F]
  [Algebra R A] [Algebra R K] [Algebra R F] {x : σ → K} {y : σ → F}

theorem AlgHom.exists_placeOver (j : A →ₐ[R] K) (f : A →ₐ[R] F) (h : ∀ a, j a = 0 → f a = 0) :
    ∃ π : PlaceOver R K F, ∀ a, j a ∈ π.ring ∧ π.toSpecialization (j a) = f a := by
  obtain ⟨O, ψ, z, _, coe_ψ, z_ψ⟩ := j.toRingHom.exists_valuationSubring_of_ker_le f.toRingHom h
  have mem (a : A) : j a ∈ O := by simpa [coe_ψ] using (ψ a).2
  have value (a : A) : z ⟨j a, mem a⟩ = f a :=
    (congrArg z (Subtype.ext (coe_ψ a).symm)).trans (z_ψ a)
  let π : PlaceOver R K F :=
    { ring := O
      hom := z
      hom_eq_zero a := by
        rw [← O.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← isUnit_map_iff z, isUnit_iff_ne_zero, not_not]
      algebraMap_mem c := by simpa using mem (algebraMap R A c)
      hom_algebraMap c := by simpa using value (algebraMap R A c) }
  exact ⟨π, fun a ↦ ⟨mem a, (π.toSpecialization_of_mem (mem a)).trans (value a)⟩⟩

theorem SpecializesOver.exists_placeOver (h : SpecializesOver R x y) : ∃ π :
    PlaceOver R K F, ∀ i, x i ∈ π.ring ∧ π.toSpecialization (x i) = y i := by
  obtain ⟨π, hπ⟩ := (MvPolynomial.aeval x).exists_placeOver (MvPolynomial.aeval y) h
  exact ⟨π, fun i ↦ by simpa using hπ (X i)⟩
