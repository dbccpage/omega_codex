import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.CohenNormalization
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Artinian.Ring
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing TensorProduct

noncomputable section
namespace ArtinGaloisProofs.PointRingEvaluation

theorem exists_maximalIdeal_pow_le_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S]
    [Module.Finite R S] : ∃ J : ℕ, maximalIdeal S ^ J ≤ (maximalIdeal R).map (algebraMap R S) := by
  set I := (maximalIdeal R).map (algebraMap R S) with hIdef
  by_cases hI : I = ⊤
  · exact ⟨0, by rw [hI]; exact le_top⟩
  letI := Ideal.Quotient.field (maximalIdeal R)
  haveI : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ I) := Module.Finite.of_restrictScalars_finite R _ _
  haveI : IsArtinianRing (S ⧸ I) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (S ⧸ I)
  haveI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  haveI : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨J, hJ⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S ⧸ I)
  refine ⟨J, ?_⟩
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hJ
  have hle : (maximalIdeal S).map (Ideal.Quotient.mk I) ≤ maximalIdeal (S ⧸ I) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (S ⧸ I)ˣ).val
    have h1 : Ideal.Quotient.mk I (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← hu, Units.mul_inv, map_one, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 : x * y - 1 ∈ maximalIdeal S := IsLocalRing.le_maximalIdeal hI h1
    have h3 : (1 : S) ∈ maximalIdeal S := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_right y _ hx) h2
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  have h4 : ((maximalIdeal S) ^ J).map (Ideal.Quotient.mk I) = ⊥ := by
    rw [Ideal.map_pow, ← le_bot_iff, ← Ideal.zero_eq_bot, ← hJ]
    exact Ideal.pow_right_mono hle J
  rw [← Ideal.mk_ker (I := I)]
  intro z hz
  rw [RingHom.mem_ker, ← Ideal.mem_bot, ← h4]
  exact Ideal.mem_map_of_mem _ hz

section
variable {p : ℕ} [Fact p.Prime]

theorem norm_point_lt_one_of_mem_maximalIdeal {E : Cf p} (A : CompleteNoetherianLocalAlgebra E) (x : A.R →ₐ[OE E] OE E) {a : A.R} (ha : a ∈ maximalIdeal A.R) :
    ‖((x a : OE E) : Ql p)‖ < 1 := by
  rcases (LocalLiftingRing.nle (x a)).lt_or_eq with h | h
  · exact h
  exfalso
  have hne : ((x a : OE E) : Ql p) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hwE : ((x a : OE E) : Ql p)⁻¹ ∈ E := inv_mem (LocalLiftingRing.mem_coefficientRing_iff.1 (x a).2).1
  have hwn : ‖((x a : OE E) : Ql p)⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
  set o' : OE E := ⟨((x a : OE E) : Ql p)⁻¹, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hwE, hwn⟩⟩ with ho'
  have hu : IsUnit (1 - algebraMap (OE E) A.R o' * a) := by
    by_contra hn
    have h0 : 1 - algebraMap (OE E) A.R o' * a ∈ maximalIdeal A.R := hn
    have h1 : (1 : A.R) ∈ maximalIdeal A.R := by
      have := Ideal.add_mem _ h0 (Ideal.mul_mem_left _ (algebraMap (OE E) A.R o') ha)
      rwa [sub_add_cancel] at this
    exact (maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have h2 : o' * x a = 1 := Subtype.ext (by
    change ((x a : OE E) : Ql p)⁻¹ * ((x a : OE E) : Ql p) = 1
    exact inv_mul_cancel₀ hne)
  have := hu.map x
  rw [map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, h2,
    sub_self] at this
  exact not_isUnit_zero this

theorem X_max {E : Cf p} {d : ℕ} {A : CompleteNoetherianLocalAlgebra E} {ι : A.R →+* MvPowerSeries (Fin d) E} {i : Fin d}
    {a : A.R} (h : ι a = MvPowerSeries.X i) : a ∈ maximalIdeal A.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := (hu.map ι).map (MvPowerSeries.constantCoeff (σ := Fin d) (R := E))
  rw [h, MvPowerSeries.constantCoeff_X] at this
  exact not_isUnit_zero this

end

theorem exists_forall_ge_pow_lt {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) : ∃ N : ℕ, ∀ t ≥ N, r ^ t < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  exact ⟨N, fun t ht => lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr1.le ht) hN⟩

theorem exists_tensorProduct_ringHom_tmul_eq_mul₂ {A T D R : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing R] [Algebra A T]
    [Algebra A D] (a : T →+* R) (b : D →+* R) (h : a.comp (algebraMap A T) = b.comp (algebraMap A D)) :
    ∃ e : T ⊗[A] D →+* R, ∀ t d, e (t ⊗ₜ d) = a t * b d := by
  letI : Algebra A R := (a.comp (algebraMap A T)).toAlgebra
  let aA : T →ₐ[A] R := { a with commutes' := fun _ => rfl }
  let bA : D →ₐ[A] R := { b with commutes' := fun x => (RingHom.congr_fun h x).symm }
  exact ⟨(Algebra.TensorProduct.productMap aA bA : T ⊗[A] D →+* R), fun t d => by
    simp [Algebra.TensorProduct.productMap_apply_tmul, aA, bA]⟩

end ArtinGaloisProofs.PointRingEvaluation
