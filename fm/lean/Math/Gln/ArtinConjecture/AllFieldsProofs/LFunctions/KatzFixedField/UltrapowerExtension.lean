import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.CoefficientStatement
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.CompletedUltrapower

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.ValuationRingUltrapowerExtension
open ArtinSoluble ArtinSoluble.Z Filter IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {y : W →+* ℂ_[p]}

theorem norm_le_one_of_isIntegral {z : ℂ_[p]} (hz : IsIntegral (WittSubring p) z) : ‖z‖ ≤ 1 := by
  obtain ⟨P, mon, e⟩ := hz
  rw [← aeval_def] at e
  by_contra! h
  rw [mon.as_sum, map_add, map_pow, aeval_X, map_sum, add_eq_zero_iff_eq_neg] at e
  have n0 : P.natDegree ≠ 0 := fun n => by simp [n] at e
  have : ‖z ^ P.natDegree‖ ≤ ‖z‖ ^ (P.natDegree - 1) := by
    rw [e, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) (wittSubring_le_integers (P.coeff i).2)).trans ?_
    exact pow_le_pow_right₀ h.le (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))
  rw [norm_pow] at this
  exact (pow_lt_pow_right₀ h (Nat.sub_one_lt n0)).not_ge this

variable (hb : ∀ a, ‖y a‖ ≤ 1)

def seqHom : (ℕ → W) →+* Ultra ℂ_[p] :=
  Ultra.mk.comp ((RingHom.pi fun m : ℕ => y.comp (Pi.evalRingHom (fun _ => W) m)).codRestrict
    (Ultra.bdd ℂ_[p]) fun a => ⟨1, .of_forall fun m => hb (a m)⟩)

theorem hasLim_seqHom (a : ℕ → W) : Ultra.HasLim (fun m => y (a m)) (seqHom hb a) := ⟨_, rfl⟩

variable [IsDomain W] [IsDiscreteValuationRing W]

theorem norm_lt_one [PComplete p W] (hb : ∀ a, ‖y a‖ ≤ 1) {ϖ : W} (h : Irreducible ϖ) : ‖y ϖ‖ < 1 := by
  by_contra! l
  have l := le_antisymm (hb ϖ) l
  have p0 : (p : W) ≠ 0 := fun e =>
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0) (by simpa using congrArg y e)
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible p0 h
  have := congrArg (fun w => ‖y w‖) e
  simp only [map_mul, map_pow, norm_mul, norm_pow, map_natCast, l, one_pow] at this
  nlinarith [norm_p_lt_one (p := p), norm_nonneg (p : ℂ_[p]), hb u]

variable [PComplete p W]

omit [PComplete p W] in
include hb in
theorem norm_le_of_mem {ϖ : W} (h : Irreducible ϖ) {a : W} {n : ℕ} (ha : a ∈ maximalIdeal W ^ n) :
    ‖y a‖ ≤ ‖y ϖ‖ ^ n := by
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hb b)

theorem seqHom_null : ∀ a ∈ UltraRing.null W, seqHom hb a = 0 := fun a ha => by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible W
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_lt_one hb h)) fun n => (hasLim_seqHom hb a).norm_le ((ha n).mono fun m hm => norm_le_of_mem hb h hm))

def coeffHom : UltraRing W →+* Ultra ℂ_[p] := Ideal.Quotient.lift _ (seqHom hb) (seqHom_null hb)

theorem coeffHom_mk (a : ℕ → W) : coeffHom hb (UltraRing.mk a) = seqHom hb a := rfl

theorem coeffHom_algebraMap (a : W) :
    coeffHom hb (algebraMap W (UltraRing W) a) = algebraMap ℂ_[p] (Ultra ℂ_[p]) (y a) :=
  (hasLim_seqHom hb fun _ => a).unique (.const _)

theorem coeffHom_injective (inj : Function.Injective y) : Function.Injective (coeffHom hb) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible W
  refine (injective_iff_map_eq_zero _).2 fun z e => by_contra fun hz => ?_
  obtain ⟨n, u, rfl⟩ := UltraRing.exists_associated h hz
  rw [map_mul, map_pow, coeffHom_algebraMap, mul_eq_zero, or_iff_left (u.isUnit.map _).ne_zero] at e
  exact h.ne_zero (inj (by simpa using eq_zero_of_pow_eq_zero e))

theorem coeffHom_lt {z : UltraRing W} (hz : ¬ IsUnit z) : ‖coeffHom hb z‖ < 1 := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨a, rfl⟩ := UltraRing.mk_surjective z
  refine ((hasLim_seqHom hb a).norm_le (C := ‖y ϖ‖) ((UltraRing.mk_mem_maximalIdeal.1 hz).mono fun m hm => ?_)).trans_lt
    (norm_lt_one hb h)
  simpa using norm_le_of_mem hb h (n := 1) (by simpa using hm)

end ArtinAllFieldsLemmas.ValuationRingUltrapowerExtension

namespace ArtinAllFieldsProofs.C.Fixed
open ArtinSoluble ArtinSoluble.Z IsLocalRing ArtinAllFieldsLemmas.ValuationRingUltrapowerExtension

theorem ext_holds : ArtinAllFieldsProofs.C.Fixed.Ext := by
  unfold ArtinAllFieldsProofs.C.Fixed.Ext
  intro p _ W _ _ _ _ _ _ y inj hWr int
  have hb : ∀ a, ‖y a‖ ≤ 1 := fun a => norm_le_one_of_isIntegral (int a)
  have hp : (p : UltraRing W) ∈ maximalIdeal (UltraRing W) := by_contra fun h => by
    rw [← map_natCast (algebraMap W (UltraRing W)), mem_maximalIdeal, mem_nonunits_iff, not_not] at h
    obtain ⟨b, e⟩ := (isUnit_of_map_unit (algebraMap W (UltraRing W)) _ h).exists_right_inv
    have e := congrArg (fun w => ‖y w‖) e
    simp only [map_mul, map_natCast, map_one, norm_mul, norm_one] at e
    nlinarith [norm_p_lt_one (p := p), norm_nonneg (p : ℂ_[p]), hb b]
  refine ⟨UltraRing W, inferInstance, inferInstance, {}, .of_mem _ hp,
    ((algebraMap W (UltraRing W)).comp (algebraMap ℤ_[p] W)).toAlgebra, coeffHom hb, algebraMap W (UltraRing W),
    ⟨coeffHom_injective hb inj, fun _ => coeffHom_lt hb, fun c => ?_⟩, FaithfulSMul.algebraMap_injective _ _,
    inferInstance, coeffHom_algebraMap hb, fun _ => rfl⟩
  choose a ha using fun m => hWr (c m)
  refine ⟨UltraRing.mk a, ?_⟩
  rw [coeffHom_mk]
  simpa [ha] using hasLim_seqHom hb a

end ArtinAllFieldsProofs.C.Fixed
