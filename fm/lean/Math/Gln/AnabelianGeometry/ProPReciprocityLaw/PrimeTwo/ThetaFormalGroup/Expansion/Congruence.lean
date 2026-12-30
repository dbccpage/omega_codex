import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Expansion.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (BoundedBy)
open ProP.Comparison.Series (isBound_boundedBy)
open ProP.Comparison.Model (hasCoeffsIn_of_mul)

attribute [local instance] placeAlgebra

variable {ι : ℂ ≃+* ℂ_[2]} {g k l : ℕ} [Fact l.Prime] {Ω Ω' : Mat g ℂ} {M : Model ι Ω} {M' : Model ι Ω'}
  {s u : (Fin (g + g) → ℂ) → ℂ}

theorem norm_sub_lt_one {a b : ℂ_[2]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  sub_eq_add_neg a b ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem norm_mul_lt_one {a b : ℂ_[2]} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 :=
  (norm_mul_le_of_le le_rfl hb).trans_lt (by rwa [mul_one])

theorem ne_zero_of_norm_eq_one {a : ℂ_[2]} (h : ‖a‖ = 1) : a ≠ 0 := fun h0 => by simp [h0] at h

theorem labelPoint_zero {d : ℕ} (a : ℕ) : labelPoint a (0 : Fin d → ℤ_[l]) = 0 := by
  ext
  simp [labelPoint, toComplex_apply]

variable (M) in
theorem boundedBy_quotient (H : HasCoordinates ι Ω) (hs : s ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω k)
    (bs : SupLE ι 1 s) (bu : SupLE ι 1 u) (h1 : u 0 = 1) : BoundedBy 1 (M.quotient s u) :=
  hasCoeffsIn_of_mul (R := (NormedField.valuation (K := ℂ_[2])).integer)
    (by rw [quotient_mul_affine M k s h1]; exact boundedBy_affine M H hs bs) (boundedBy_affine M H hu bu)
    (by rw [constantCoeff_affine, h1, map_one])

variable (M l) in
theorem hasExpansion_parameter (j : Fin g) :
    M.HasExpansion (l := l) (fun a t => M.form (some j) (labelPoint a t) / M.form none (labelPoint a t)) (X j) :=
  ⟨1, _, form_mem M (some j), _, form_mem M none, M.parameters.integral _, M.parameters.integral _, M.form_origin none,
    ⟨0, one_pos, by simp [quotient_form, BoundedBy]⟩, by simp⟩

theorem isSmall_of_hasExpansion (H : HasCoordinates ι Ω) (hl : l ≠ 2) {f : ℕ → (Fin (g + g) → ℤ_[l]) → ℂ} {h h'} :
    M.HasExpansion f h → M.HasExpansion f h' → IsSmall (h - h') := by
  rintro ⟨k, s, hs, u, hu, bs, bu, h1, near, value⟩ ⟨k', s', hs', u', hu', bs', bu', h1', near', value'⟩
  have unit := mul_mem_ofDegree hu hu'
  have cross := sub_mem (mul_mem_ofDegree hu hs') (mul_mem_ofDegree hs hu')
  have small := isSmall_affine M H hl (mul_mem_ofDegree unit cross) fun a t => by
    rw [Pi.mul_apply, map_mul]
    obtain lt | eq := (show ‖ι ((u * u') (labelPoint a t))‖ ≤ 1 from bu.mul bu' _).lt_or_eq
    · exact norm_mul_lt_one lt ((bu.mul bs').sub (bs.mul bu') _)
    rw [norm_mul, mul_comm, eq, mul_one]
    rw [Pi.mul_apply, map_mul] at eq
    have n' : ‖ι (u' (labelPoint a t))‖ = 1 := norm_eq_one_of_mul (bu _) (bu' _) eq
    have n : ‖ι (u (labelPoint a t))‖ = 1 := by simpa [n'] using eq
    convert norm_mul_lt_one (norm_sub_lt_one (value a t n) (value' a t n')) eq.le using 2
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul, map_div₀]
    field [ne_zero_of_norm_eq_one n, ne_zero_of_norm_eq_one n']
  have cancel {F} := IsSmall.of_mul (f := F) (boundedBy_affine M H unit (bu.mul bu'))
    (by simp [constantCoeff_affine, h1, h1'])
  have quotients : IsSmall (M.quotient s' u' - M.quotient s u) := cancel <| cancel <| by
    convert small using 1
    rw [affine_mul M unit cross, affine_sub M (mul_mem_ofDegree hu hs') (mul_mem_ofDegree hs hu'), affine_mul M hu hu',
      affine_mul M hu hs', affine_mul M hs hu', ← quotient_mul_affine M k s h1, ← quotient_mul_affine M k' s' h1']
    ring
  convert (IsSmall.sub near near').sub quotients using 1
  ring

variable {γ : Mat (g + g) ℤ_[l]} {c : ℕ → (Fin (g + g) → ℤ_[l]) → ℂ}

variable (ι Ω γ c) in
structure IsCongruentPullback (k : ℕ) (f f' : (Fin (g + g) → ℂ) → ℂ) : Prop where
  mem : f ∈ ofDegree Ω k
  integral : SupLE ι 1 f
  origin : f 0 = f' 0
  value : ∀ a t, ‖ι (f (labelPoint a t)) - ι (c a t) ^ k * ι (f' (labelPoint a (γ *ᵥ t)))‖ < 1

theorem exists_isCongruentPullback (hϑ : IsCongruentPullback ι Ω γ c 1 (M.form none) (M'.form none)) (hs : s ∈ ofDegree Ω 1)
    (bs : SupLE ι 1 s) (bu : SupLE ι 1 u)
    (h : ∀ a t, ‖ι (s (labelPoint a t) - c a t * u (labelPoint a (γ *ᵥ t)))‖ < 1) : ∃ f, IsCongruentPullback ι Ω γ c 1 f u := by
  have small : ‖ι (s 0 - u 0)‖ < 1 := by
    convert norm_sub_lt_one (h 0 0) (norm_mul_lt_one (hϑ.value 0 0) bu.origin) using 2
    simp [labelPoint_zero, form_origin, sub_mul]
  refine ⟨s - (s 0 - u 0) • M.form none, sub_mem hs (Submodule.smul_mem _ _ hϑ.mem),
    bs.sub (hϑ.integral.smul small.le), by simp [form_origin], fun a t => ?_⟩
  convert norm_sub_lt_one (h a t) (norm_mul_lt_one (b := ι (M.form none (labelPoint a t))) small (hϑ.integral _)) using 2
  simp [sub_right_comm]

variable (hc : ∀ a t, ‖ι (c a t)‖ = 1) {E : Presentation M'} {w : Option (Fin g) ⊕ Fin E.n → (Fin (g + g) → ℂ) → ℂ}
  (hw : ∀ i, IsCongruentPullback ι Ω γ c 1 (w i) (E.w i)) {P : MvPolynomial (Option (Fin g) ⊕ Fin E.n) (Charts.integers ι)}
include hc hw

theorem isCongruentPullback_aeval (hP : P.IsHomogeneous k) : IsCongruentPullback ι Ω γ c k (P.aeval w) (P.aeval E.w) where
  mem := aeval_mem (fun i => (hw i).mem) hP
  integral := supLE_aeval (fun i => (hw i).integral) P
  origin := ι.injective (by simp only [← aeval_value, (hw _).origin])
  value a t := by
    rw [← aeval_value, ← aeval_value, mul_comm, ← aeval_mul_of_isHomogeneous hP]
    refine norm_aeval_sub_lt norm_algebraMap_le (fun i => ?_) (fun i => by simpa [mul_comm] using (hw i).value a t) P
    rw [norm_mul, hc, mul_one]
    exact E.integral i _

variable (H : HasCoordinates ι Ω) (hl : l ≠ 2) (hr : ∀ j, w (.inl j) = M.form j)
include H hl hr

theorem isSmall_aeval_sub (hP : P.IsHomogeneous k) : IsSmall (affine M' k (P.aeval E.w) - affine M k (P.aeval w)) := by
  have mem (i) := (hw i).mem
  have bound (i) := boundedBy_affine M H (mem i) (hw i).integral
  obtain ⟨ρ, lt, h0, hρ⟩ := IsSmall.uniform fun i => isSmall_affine M H hl (aeval_mem mem (E.homogeneous i))
    (by simpa [E.aeval_eq] using (isCongruentPullback_aeval hc hw (E.homogeneous i)).value)
  rw [affine_aeval M mem hP, affine_aeval M' E.mem hP]
  exact ⟨ρ, lt, bound_aeval_sub norm_algebraMap_le isBound_boundedBy E.boundedBy bound h0
    (E.boundedBy_sub lt.le (fun i => by rw [constantCoeff_affine, (hw i).origin]) bound
      (fun j => by rw [hr, affine_form]) fun i => affine_aeval M mem (E.homogeneous i) ▸ hρ i) P⟩

theorem hasExpansion_pullback (H' : HasCoordinates ι Ω') {f : ℕ → (Fin (g + g) → ℤ_[l]) → ℂ} {h} :
    M'.HasExpansion f h → M.HasExpansion (fun a t => f a (γ *ᵥ t)) h := by
  rintro ⟨k, s', hs', u', hu', bs', bu', h1', near, value⟩
  obtain ⟨n, q, hq, bq, q1, ⟨s, hs, ss⟩, u, hu, su⟩ : ∃ n, ∃ q ∈ ofDegree Ω' n, SupLE ι 1 q ∧ q 0 = 1 ∧
      letI T f' := ∃ f, IsCongruentPullback ι Ω γ c (n + k) f f' ∧ IsSmall (affine M' (n + k) f' - affine M (n + k) f)
      T (q * s') ∧ T (q * u') := by
    obtain ⟨n, P, Q, hP, hQ, q1, e⟩ := H'.generation _ _ E.generates k s' hs' bs'
    obtain ⟨n', P', Q', hP', hQ', q1', e'⟩ := H'.generation _ _ E.generates k u' hu' bu'
    refine ⟨n + n', _, aeval_mem E.mem (hQ.mul hQ'), supLE_aeval E.integral _, by simp [q1, q1'], ?_, ?_⟩
    · rw [map_mul, mul_right_comm, e, ← map_mul, add_right_comm]
      exact ⟨_, isCongruentPullback_aeval hc hw (hP.mul hQ'), isSmall_aeval_sub hc hw H hl hr (hP.mul hQ')⟩
    · rw [map_mul, mul_assoc, e', ← map_mul, add_assoc]
      exact ⟨_, isCongruentPullback_aeval hc hw (hQ.mul hP'), isSmall_aeval_sub hc hw H hl hr (hQ.mul hP')⟩
  have h1 : u 0 = 1 := by simp [hu.origin, q1, h1']
  refine ⟨n + k, s, hs.mem, u, hu.mem, hs.integral, hu.integral, h1, ?_, fun a t unit => ?_⟩
  · rw [← sub_sub_sub_cancel_right h _ (M'.quotient s' u')]
    refine IsSmall.sub near (.of_mul (boundedBy_affine M H hu.mem hu.integral) (by simp [constantCoeff_affine, h1]) ?_)
    convert (su.mul (boundedBy_quotient M' H' hs' hu' bs' bu' h1')).sub ss using 1
    rw [affine_mul M' hq hu', affine_mul M' hq hs', ← quotient_mul_affine M _ s h1, ← quotient_mul_affine M' _ s' h1']
    ring
  have unit' : ‖ι (u' (labelPoint a (γ *ᵥ t)))‖ = 1 :=
    norm_eq_one_of_mul (a := ι (q (labelPoint a (γ *ᵥ t)))) (bq _) (bu' _)
      (by simpa [hc] using norm_eq_one_of_sub_lt unit (hu.value a t))
  have ratio : ‖ι (s' (labelPoint a (γ *ᵥ t))) / ι (u' (labelPoint a (γ *ᵥ t)))‖ ≤ 1 := by
    rw [norm_div, unit', div_one]
    exact bs' _
  convert norm_sub_lt_one (value a _ unit') (norm_mul_lt_one (b := (ι (u (labelPoint a t)))⁻¹)
    (norm_sub_lt_one (hs.value a t) (norm_mul_lt_one (hu.value a t) ratio)) (by simp [unit])) using 2
  simp only [Pi.mul_apply, map_sub, map_mul, map_div₀]
  field [ne_zero_of_norm_eq_one unit, ne_zero_of_norm_eq_one unit']

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
