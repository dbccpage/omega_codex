import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part30

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
open IntermediateField
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)

variable {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {O H H' : Subgroup Q}

namespace SolvableBelow

theorem le_base (h : SolvableBelow n O H) : H ≤ O := by
  induction h with
  | refl => rfl
  | step _ _ hle _ _ _ ih => exact hle.trans ih

theorem isOpen_of_base (h : SolvableBelow n O H) (hO : IsOpen (O : Set Q)) : IsOpen (H : Set Q) := by
  cases h <;> assumption

theorem exists_exponent (h : SolvableBelow n O H) : ∃ k, ∀ a ∈ O, a ^ n ^ k ∈ H := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | step k _ _ _ _ hpow ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + k, fun a ha => by rw [pow_add, pow_mul]; exact hpow _ (hj a ha)⟩

theorem inf_comap (h : SolvableBelow n O H) (h' : SolvableBelow n O H') (hO : IsOpen (O : Set Q))
    {ρ : Q →* Q} (hρ : Continuous ρ) (hρO : O ≤ O.comap ρ) : SolvableBelow n O (H ⊓ H'.comap ρ) := by
  induction h' with
  | refl => rwa [inf_eq_left.2 (h.le_base.trans hρO)]
  | step k _ hle hopen hcomm hpow ih =>
    exact ih.step k (inf_le_inf_left _ (Subgroup.comap_mono hle))
      ((h.isOpen_of_base hO).inter (hopen.preimage hρ))
      (fun a ha b hb => ⟨H.mul_mem (H.mul_mem (H.mul_mem ha.1 hb.1) (H.inv_mem ha.1)) (H.inv_mem hb.1),
        by simpa using hcomm _ ha.2 _ hb.2⟩)
      fun a ha => ⟨H.pow_mem ha.1 _, by simpa using hpow _ ha.2⟩

end SolvableBelow

variable {L κ Ω : Type} [Field L] [Field κ] [Field Ω] [Algebra L Ω] [Algebra κ Ω]
  {R : ValuationSubring Ω} {τ : Ω ≃ₐ[L] Ω}

theorem keeps_of_inertia (hτ : IsInertiaMap R τ) : PreservesValuationSubring₃ τ R :=
  ProPGrothendieck.MarkedExtensions₂.B.apply_mem_iff_of_valuation_sub_pow_lt_one one_ne_zero (by simpa [IsInertiaMap] using hτ)

theorem inertia_pow (hτ : IsInertiaMap R τ) (k : ℕ) : IsInertiaMap R ⇑(τ ^ k) := by
  induction k with
  | zero => simp [IsInertiaMap]
  | succ k ih =>
    intro z hz
    rw [pow_succ, AlgEquiv.mul_apply, ← sub_add_sub_cancel _ (τ z)]
    exact R.valuation.map_add_lt (ih _ ((keeps_of_inertia hτ z).2 hz)) (hτ z hz)

theorem inertia_commutator (hτ : IsInertiaMap R τ) {d d' : RingAut Ω} (hd : PreservesValuationSubring₃ d R)
    (hd' : ∀ z, d' (τ z) = τ (d z)) : IsInertiaMap R ⇑(d⁻¹ * d') := by
  refine τ.surjective.forall.2 fun z hz => ?_
  rw [keeps_of_inertia hτ] at hz
  rw [← ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp hd, map_sub, ← RingAut.mul_apply, mul_inv_cancel_left, hd',
    ← sub_sub_sub_cancel_right _ _ (d z), ← map_sub]
  exact R.valuation.map_sub_lt (hτ _ ((hd z).2 hz)) ((ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp hd).2 (hτ z hz))

variable [CharZero κ] [IsAlgClosed κ] [IsAlgClosed Ω] {M : IntermediateField κ Ω}
  [Algebra.IsAlgebraic M Ω] {x : Ω} {A : ValuationSubring κ}
  (hx : IsTranscendenceBasis κ fun _ : Unit => x) (hR : LiesOverGaussPoint A x R) (hn : R.valuation n = 1)
include hx hR hn

theorem mem_of_inertia {U : Subgroup (ProPGrothendieck.Ge M)} (hU : IsOpen (U : Set (ProPGrothendieck.Ge M))) {w : ProPGrothendieck.Ge M}
    (hw : IsInertiaMap R w.1) (hpow : w ^ n ∈ U) : w ∈ U := by
  have halg : Algebra.IsAlgebraic κ⟮x⟯ Ω := Set.range_const (ι := Unit) (c := x) ▸ hx.isAlgebraic_field
  refine ProPGrothendieck.MotivicMarkedExtensions.T1.K.mem_closed_subgroup_of_fixes_via_galois U (U.isClosed_of_isOpen hU) w fun z hz =>
    ProPGrothendieck.MarkedExtensions₂.M.eq_of_tame_inertia_pow_apply_eq (K := κ) R w.1.toRingEquiv (fun a => w.1.commutes (algebraMap κ M a)) hw
      (fun y => ((ProPGrothendieck.MarkedExtensions₂.M.gaussPoints_holds κ Ω x (hx.1.transcendental ()) A).2 R hR).2.2 y (halg.1 y)) hn
      (.trans ?_ (hz _ hpow))
  exact (DFunLike.congr_fun
    (map_pow ((MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω).comp (ProPGrothendieck.Ge M).subtype) w n) z).symm

theorem inv_mul_mem_of_inertia {h : ProPGrothendieck.Ge M →* Q} (hh : Continuous h) (hO : IsOpen (O : Set Q))
    (hdec : ∀ H, SolvableBelow n O H → ∀ u, h u ∈ O → ∃ d : ProPGrothendieck.Ge M, PreservesValuationSubring₃ d.1 R ∧ h (d⁻¹ * u) ∈ H)
    (hτ : IsInertiaMap R τ) {ρ : Q →* Q} (hρ : Continuous ρ) (hρO : O ≤ O.comap ρ)
    (hact : ∀ d : ProPGrothendieck.Ge M, ∃ d' : ProPGrothendieck.Ge M, (∀ z, d'.1 (τ z) = τ (d.1 z)) ∧ h d' = ρ (h d))
    (hH : SolvableBelow n O H) {u : ProPGrothendieck.Ge M} (hu : h u ∈ O) : (h u)⁻¹ * ρ (h u) ∈ H := by
  obtain ⟨d, hd, h₁, h₂⟩ := hdec _ (hH.inf_comap hH hO hρ hρO) u hu
  obtain ⟨d', hd', he⟩ := hact d
  obtain ⟨k, hk⟩ := hH.exists_exponent
  have hdO : h d ∈ O := by simpa [O.mul_mem_cancel_right hu] using hH.le_base h₁
  have h₃ : d⁻¹ * d' ∈ H.comap h := mem_of_inertia (n := n ^ k) hx hR (by simp [hn])
    ((hH.isOpen_of_base hO).preimage hh)
    (inertia_commutator (d := d.1.toRingEquiv) (d' := d'.1.toRingEquiv) hτ hd hd')
    (by simpa [he] using hk _ (O.mul_mem (O.inv_mem hdO) (hρO hdO)))
  simpa [he, mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem h₁) h₃) h₂

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
