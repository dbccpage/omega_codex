import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.NormalRetract
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.NormalRetract

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (σ : Type) {ϖ : O} (hϖ : Irreducible ϖ)

def red : ArtinSoluble.Reduction (MvPowerSeries σ O) (MvPowerSeries σ (ResidueField O)) where
  u := C ϖ
  π := MvPowerSeries.map (residue O)
  surj q := ⟨fun d => Classical.choose (residue_surjective (coeff d q)), by
    ext d; exact Classical.choose_spec (residue_surjective (coeff d q))⟩
  ker a := by
    have hm : ∀ x : O, residue O x = 0 ↔ ϖ ∣ x := fun x => by
      rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    constructor
    · intro h
      have : ∀ d, ϖ ∣ coeff d a := fun d => (hm _).1 (by simpa using congrArg (coeff d) h)
      let b : MvPowerSeries σ O := fun d => Classical.choose (this d)
      refine ⟨b, ?_⟩
      ext d; rw [coeff_C_mul]; exact Classical.choose_spec (this d)
    · rintro ⟨b, rfl⟩
      ext d; simp [(hm ϖ).2 dvd_rfl]
  reg a h := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by simpa using congrArg constantCoeff h) hϖ.ne_zero
    · exact h

def y0 : PrimeSpectrum (MvPowerSeries σ (ResidueField O)) := ⟨⊥, Ideal.isPrime_bot⟩

abbrev CompletedCoefficientRing : Type := (red O σ hϖ).O (y0 O σ)

abbrev uC : CompletedCoefficientRing O σ hϖ := (red O σ hϖ).uO (y0 O σ)

variable {O σ}

theorem unit_or_dvd (z : CompletedCoefficientRing O σ hϖ) : IsUnit z ∨ uC O σ hϖ ∣ z := by
  set r := red O σ hϖ
  set y := y0 O σ
  obtain ⟨a, s, hs, w, hw⟩ := r.approx y 1 z
  rw [pow_one] at hw
  have hsU := r.isUnit_algebraMap y hs
  by_cases ha : r.π a ∈ y.asIdeal
  · right
    obtain ⟨b, hb⟩ := (r.ker a).1 (Ideal.mem_bot.1 ha)
    refine hsU.dvd_mul_right.1 ⟨w + algebraMap _ _ b, ?_⟩
    have : algebraMap _ (r.O y) a = r.uO y * algebraMap _ _ b := by rw [hb, map_mul]
    linear_combination hw + this
  · left
    obtain ⟨v, hv⟩ := r.isUnit_algebraMap y ha
    have hj := IsAdicComplete.le_jacobson_bot (Ideal.span {r.uO y}) (Ideal.mem_span_singleton_self (r.uO y))
    have h1 := (Ideal.mem_jacobson_bot.1 hj) (w * ↑v⁻¹)
    have hvv : (v : r.O y) * ↑v⁻¹ = 1 := Units.mul_inv v
    have e : z * algebraMap _ _ s = ↑v * (r.uO y * (w * ↑v⁻¹) + 1) := by
      linear_combination hw - hv - (r.uO y * w) * hvv
    exact isUnit_of_mul_isUnit_left (e ▸ (v.isUnit.mul h1))

theorem C_facts (hu : ¬ IsUnit (uC O σ hϖ)) : ∃ _ : IsLocalRing (CompletedCoefficientRing O σ hϖ),
    IsAdicComplete (maximalIdeal (CompletedCoefficientRing O σ hϖ)) (CompletedCoefficientRing O σ hϖ) ∧ IsDomain (CompletedCoefficientRing O σ hϖ) ∧
    maximalIdeal (CompletedCoefficientRing O σ hϖ) = Ideal.span {uC O σ hϖ} := by
  have : Nontrivial (CompletedCoefficientRing O σ hϖ) := nontrivial_of_ne 0 1 fun h => hu ⟨⟨_, 0, by rw [mul_zero]; exact h, by rw [zero_mul]; exact h⟩, rfl⟩
  have key : ∀ z : CompletedCoefficientRing O σ hϖ, ¬ IsUnit z ↔ uC O σ hϖ ∣ z := fun z =>
    ⟨fun h => (unit_or_dvd hϖ z).resolve_left h, fun h hz => hu (isUnit_of_dvd_unit h hz)⟩
  let loc : IsLocalRing (CompletedCoefficientRing O σ hϖ) :=
    IsLocalRing.of_nonunits_add fun a b ha hb => (key _).2 (dvd_add ((key a).1 ha) ((key b).1 hb))
  have hmax : maximalIdeal (CompletedCoefficientRing O σ hϖ) = Ideal.span {uC O σ hϖ} := by
    ext z; rw [mem_maximalIdeal, mem_nonunits_iff, key, Ideal.mem_span_singleton]
  refine ⟨loc, hmax ▸ inferInstance, ?_, hmax⟩
  refine ArtinSoluble.CA.isDomain_of_reduction (residue (CompletedCoefficientRing O σ hϖ)) (uC O σ hϖ)
    (fun a => by rw [residue_eq_zero_iff, hmax, Ideal.mem_span_singleton]) ?_
  exact mem_nonZeroDivisors_iff.2 ⟨fun x hx => (red O σ hϖ).eq_zero_of_uO_mul_eq_zero (y0 O σ) x hx,
    fun x hx => (red O σ hϖ).eq_zero_of_uO_mul_eq_zero (y0 O σ) x (by rw [mul_comm]; exact hx)⟩

example [Finite σ] : IsNoetherianRing (CompletedCoefficientRing O σ hϖ) ∧ IsIntegrallyClosed (CompletedCoefficientRing O σ hϖ) := ⟨inferInstance, inferInstance⟩

end ArtinGaloisProofs.NormalRetract
