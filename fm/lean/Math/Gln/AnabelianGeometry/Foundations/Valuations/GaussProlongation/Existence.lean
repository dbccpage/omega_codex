import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ModelStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.MinpolyCoefficients
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem eval_injective_of_transcendental (b : ConstantFieldWithResidueMap l Ω κ) {t : F} (ht : Transcendental Ω t) :
    Function.Injective (eval₂RingHom ((algebraMap Ω F).comp b.O.subtype) t) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : aeval t (p.map b.O.subtype) = 0 := by
    rw [aeval_def, eval₂_map]; exact hp
  have h2 : p.map b.O.subtype = 0 := by
    by_contra hne; exact ht ⟨_, hne, h1⟩
  exact (Polynomial.map_injective _ Subtype.val_injective) (by rw [h2, Polynomial.map_zero])

theorem gaussProlongation_exists : M0_Ex := by
  intro l _ Ω κ F _ _ _ _ b t hF ht
  set φ := eval₂RingHom ((algebraMap Ω F).comp b.O.subtype) t with hφ
  let e : b.O[X] ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun p q h => eval_injective_of_transcendental b ht (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let g : φ.range →+* κ[X] := (mapRingHom b.r).comp e.symm.toRingHom
  haveI hP : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hmemP : ∀ p : b.O[X], e p ∈ RingHom.ker g ↔ p.map b.r = 0 := by
    intro p; rw [RingHom.mem_ker]; simp [g]
  have he : ∀ p, ((e p : φ.range) : F) = φ p := fun p => rfl
  obtain ⟨B, hB⟩ := (LocalSubring.ofPrime φ.range (RingHom.ker g)).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hB
  have hAS := LocalSubring.le_ofPrime φ.range (RingHom.ker g)
  have inB : ∀ p : b.O[X], φ p ∈ B := fun p => hle (hAS (e p).2)
  have unit_of : ∀ p : b.O[X], p.map b.r ≠ 0 → B.valuation (φ p) = 1 := by
    intro p hp
    have hu : IsUnit (algebraMap φ.range (LocalSubring.ofPrime φ.range (RingHom.ker g)).toSubring (e p)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker g) (e p)).2 (by
        intro h; exact hp ((hmemP p).1 h))
    have hu2 := hu.map (Subring.inclusion hle)
    exact (B.valuation_eq_one_iff ⟨φ p, inB p⟩).1 hu2
  refine ⟨B, fun c => ⟨fun hc => ?_, fun hc => ?_⟩, fun c hc => ?_⟩
  · by_contra hnc
    have hinv : ‖b.j c⁻¹‖ < 1 := by
      have h1 : 1 < ‖b.j c‖ := lt_of_not_ge (fun h => hnc ((b.ok.2.2.1 c).2 h))
      rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ h1
    have hcO : c⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 hinv.le
    have hk := residue_eq_zero_of_norm_lt_one₂ b ⟨c⁻¹, hcO⟩ hinv
    have hnu : ¬ IsUnit (algebraMap φ.range (LocalSubring.ofPrime φ.range (RingHom.ker g)).toSubring
        (e (C ⟨c⁻¹, hcO⟩))) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker g)]
      intro h; exact h ((hmemP _).2 (by simp [hk]))
    apply hnu
    apply hloc.map_nonunit
    have hc0 : algebraMap Ω F c ≠ 0 := by
      intro h0; rw [map_eq_zero] at h0; rw [h0] at hnc; exact hnc b.O.zero_mem
    refine (Units.mkOfMulEqOne _ (⟨algebraMap Ω F c, hc⟩ : B.toSubring) ?_).isUnit
    apply Subtype.ext
    show φ (C ⟨c⁻¹, hcO⟩) * algebraMap Ω F c = 1
    simp [φ, map_inv₀, inv_mul_cancel₀ hc0]
  · have := inB (C ⟨c, hc⟩); simpa [φ] using this
  · have := unit_of (X - C (⟨c, hc⟩ : b.O)) (by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact X_sub_C_ne_zero _)
    simpa [φ] using this
end
end PadicSections.G.LocalCurveModels
