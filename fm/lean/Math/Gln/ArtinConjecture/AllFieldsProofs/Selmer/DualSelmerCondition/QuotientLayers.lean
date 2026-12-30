import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.PowerSeriesLimits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerFiniteLayers
open IsLocalRing PowerSeries

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k]
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* PowerSeries k) [IsLocalHom f]

theorem exists_J (H : ∀ Y : PowerSeries (ZMod p), ∃ b : R, f b = PowerSeries.map (algebraMap (ZMod p) k) Y) :
    ∃ J : PowerSeries (ZMod p) →+* R ⧸ RingHom.ker f,
      ∀ Y a, f a = PowerSeries.map (algebraMap (ZMod p) k) Y → J Y = Ideal.Quotient.mk _ a := by
  have hr : ∀ Y, PowerSeries.map (algebraMap (ZMod p) k) Y ∈ f.range := fun Y => by
    obtain ⟨b, hb⟩ := H Y; exact ⟨b, hb⟩
  refine ⟨(RingHom.quotientKerEquivRange f).symm.toRingHom.comp
    ((PowerSeries.map (algebraMap (ZMod p) k)).codRestrict f.range hr), fun Y a ha => ?_⟩
  show (RingHom.quotientKerEquivRange f).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  apply Subtype.ext
  simp [RingHom.quotientKerEquivRange, ha]

theorem kerLift_mem_span_X {x : R ⧸ RingHom.ker f} (hx : x ∈ Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R)) :
    (X : PowerSeries k) ∣ RingHom.kerLift f x := by
  obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  rw [RingHom.kerLift_mk]
  exact X_dvd_of_mem f hr

theorem layer_ne_top (N : ℕ) (hN : 0 < N) :
    Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N ≠ ⊤ := by
  intro h
  have h1 : (1 : R ⧸ RingHom.ker f) ∈ Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) :=
    Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hN) (h ▸ Submodule.mem_top)
  have := kerLift_mem_span_X f h1
  rw [map_one, PowerSeries.X_dvd_iff, map_one] at this
  exact one_ne_zero this

theorem quot_nontrivial : Nontrivial (R ⧸ RingHom.ker f) :=
  Ideal.Quotient.nontrivial_iff.mpr (fun h => one_ne_zero (by
    have : (1 : R) ∈ RingHom.ker f := h ▸ Submodule.mem_top
    simpa using this : (1 : PowerSeries k) = 0))

theorem layer_local (N : ℕ) (hN : 0 < N) :
    IsLocalRing ((R ⧸ RingHom.ker f) ⧸ Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N) := by
  haveI := Ideal.Quotient.nontrivial_iff.mpr (layer_ne_top f N hN)
  exact IsLocalRing.of_surjective' ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk (RingHom.ker f)))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)

theorem layer_finite [IsNoetherianRing R] [Finite (R ⧸ maximalIdeal R)] (N : ℕ) :
    Finite ((R ⧸ RingHom.ker f) ⧸ Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N) := by
  set I := Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R)
  have hfg : I.FG := IsNoetherian.noetherian I
  have hq : Finite ((R ⧸ RingHom.ker f) ⧸ I) := by
    have hk : ∀ a ∈ maximalIdeal R, ((Ideal.Quotient.mk I).comp (Ideal.Quotient.mk (RingHom.ker f))) a = 0 :=
      fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ ha
    exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (maximalIdeal R) hk
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  exact Ideal.finite_quotient_pow hfg N

theorem layer_isLocalHom (J : PowerSeries (ZMod p) →+* R ⧸ RingHom.ker f)
    (hJ : ∀ Y a, f a = PowerSeries.map (algebraMap (ZMod p) k) Y → J Y = Ideal.Quotient.mk _ a)
    (a : R) (ha : f a = X) (N : ℕ) (hN : 0 < N) :
    IsLocalHom ((Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N)).comp J) := by
  haveI := Ideal.Quotient.nontrivial_iff.mpr (layer_ne_top f N hN)
  constructor
  intro Y hY
  rw [PowerSeries.isUnit_iff_constantCoeff]
  by_contra h0
  have h0' : constantCoeff Y = 0 := by
    by_contra h; exact h0 (Ne.isUnit h)
  obtain ⟨Y', rfl⟩ := (PowerSeries.X_dvd_iff).mpr h0'
  have hJX : J X = Ideal.Quotient.mk _ a := hJ X a (by rw [ha, PowerSeries.map_X])
  have ham : a ∈ maximalIdeal R := mem_max_of_map f (T := (X : PowerSeries (ZMod p)))
    (by rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]) (by rw [ha, PowerSeries.map_X])
  set ι := (Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N)).comp J
  have hnil : ι X ^ N = 0 := by
    rw [← map_pow, RingHom.comp_apply, map_pow, hJX, Ideal.Quotient.eq_zero_iff_mem, ← map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ ham) N
  rw [map_mul] at hY
  have hXu : IsUnit (ι X) := isUnit_of_mul_isUnit_left hY
  have : IsUnit (ι X ^ N) := hXu.pow N
  rw [hnil] at this
  exact not_isUnit_zero this

end ArtinAllFieldsProofs.DualSelmerFiniteLayers
