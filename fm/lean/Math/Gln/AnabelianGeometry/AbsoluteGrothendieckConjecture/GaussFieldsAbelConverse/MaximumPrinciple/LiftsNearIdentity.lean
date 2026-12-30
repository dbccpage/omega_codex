import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.InertiaLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.FaithfulAction

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

def isIsometricLift (A : GaussFieldArithmeticForm S) (u : padicInertiaSubgroup p) (σ : CC ≃+* CC) : Prop :=
  (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ z, σ (A.io z) = A.io (u • z)) ∧ ∀ j, σ (S.y j) = S.y j

def isLiftContinuousAt (A : GaussFieldArithmeticForm S) (w : CC) : Prop :=
  ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : padicInertiaSubgroup p), ∀ σ, isIsometricLift A u σ → ‖σ w - w‖ < ε

theorem isLiftContinuousAt_of_fixed (A : GaussFieldArithmeticForm S) (w : CC) (h : ∀ σ : CC ≃+* CC, σ w = w) : isLiftContinuousAt A w :=
  fun ε hε => Eventually.of_forall fun u σ _ => by rw [h σ, sub_self, norm_zero]; exact hε

def liftContinuousSubfield (A : GaussFieldArithmeticForm S) : Subfield CC where
  carrier := {w | isLiftContinuousAt A w}
  zero_mem' := isLiftContinuousAt_of_fixed A 0 fun σ => map_zero σ
  one_mem' := isLiftContinuousAt_of_fixed A 1 fun σ => map_one σ
  add_mem' := fun {a b} ha hb ε hε => by
    have ha' : isLiftContinuousAt A a := ha
    have hb' : isLiftContinuousAt A b := hb
    filter_upwards [ha' ε hε, hb' ε hε] with u h1 h2 σ hσ
    rw [map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1 σ hσ) (h2 σ hσ))
  neg_mem' := fun {a} ha ε hε => by
    have ha' : isLiftContinuousAt A a := ha
    filter_upwards [ha' ε hε] with u h1 σ hσ
    rw [map_neg, show -σ a - -a = -(σ a - a) by ring, norm_neg]
    exact h1 σ hσ
  mul_mem' := fun {a b} ha hb ε hε => by
    have ha' : isLiftContinuousAt A a := ha
    have hb' : isLiftContinuousAt A b := hb
    filter_upwards [ha' (ε / (‖b‖ + 1)) (by positivity), hb' (ε / (‖a‖ + 1)) (by positivity)]
      with u h1 h2 σ hσ
    have e : σ (a * b) - a * b = (σ a - a) * σ b + a * (σ b - b) := by rw [map_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hσ.1]
      have k := h1 σ hσ
      rw [lt_div_iff₀ (by positivity)] at k
      nlinarith [norm_nonneg b, norm_nonneg (σ a - a)]
    · rw [norm_mul]
      have k := h2 σ hσ
      rw [lt_div_iff₀ (by positivity)] at k
      nlinarith [norm_nonneg a, norm_nonneg (σ b - b)]
  inv_mem' := fun a ha ε hε => by
    have ha' : isLiftContinuousAt A a := ha
    by_cases h0 : a = 0
    · subst h0; rw [inv_zero]; exact isLiftContinuousAt_of_fixed A 0 (fun σ => map_zero σ) ε hε
    have hpos : 0 < ‖a‖ := norm_pos_iff.2 h0
    filter_upwards [ha' (ε * ‖a‖ ^ 2) (by positivity)] with u h1 σ hσ
    have hσa : σ a ≠ 0 := by simpa using h0
    rw [map_inv₀, inv_sub_inv hσa h0, norm_div, norm_mul, hσ.1, norm_sub_rev,
      div_lt_iff₀ (mul_pos hpos hpos)]
    have k := h1 σ hσ
    rw [sq] at k
    exact k

theorem nearField_closed (A : GaussFieldArithmeticForm S) : IsClosed ((liftContinuousSubfield A : Subfield CC) : Set CC) := by
  refine isClosed_of_closure_subset fun c hc ε hε => ?_
  obtain ⟨w, hw, hcw⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hw' : isLiftContinuousAt A w := hw
  filter_upwards [hw' ε hε] with u h1 σ hσ
  have e : σ c - c = σ (c - w) + (σ w - w) + (w - c) := by rw [map_sub]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h1 σ hσ))) ?_)
  · rw [hσ.1, ← dist_eq_norm]; exact hcw
  · rw [← dist_eq_norm, dist_comm]; exact hcw

theorem near_io (A : GaussFieldArithmeticForm S) (z : ℂ_[p]) : isLiftContinuousAt A (A.io z) := by
  intro ε hε
  have ht := (sub_orbit_cont (H := padicInertiaSubgroup p) z).tendsto 1
  have h1 : (1 : padicInertiaSubgroup p) • z = z := by
    rw [AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.re_smul_coe, OneMemClass.coe_one]; exact one_smul _ z
  have ht' : Tendsto (fun h : padicInertiaSubgroup p => h • z) (𝓝 1) (𝓝 z) := by
    convert ht using 2; exact h1.symm
  filter_upwards [Metric.tendsto_nhds.1 ht' ε hε] with u hu σ hσ
  rw [hσ.2.1, ← map_sub, A.io_norm, ← dist_eq_norm]
  exact hu

theorem near_FF0 (A : GaussFieldArithmeticForm S) {a : CC} (ha : a ∈ S.FF0) : isLiftContinuousAt A a := by
  have hle : S.FF0 ≤ liftContinuousSubfield A :=
    AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.FF0_le _ (nearField_closed A)
      (fun c hc => by
        obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding c).1 hc
        exact near_io A z)
      (fun j ε hε => Eventually.of_forall fun u σ hσ => by
        rw [hσ.2.2 j, sub_self, norm_zero]; exact hε)
  exact hle ha

theorem fixes_H0_of_isIsometricLift (A : GaussFieldArithmeticForm S) (u : padicInertiaSubgroup p) (hu : u ∈ A.U) (σ : CC ≃+* CC)
    (hσ : isIsometricLift A u σ) : ∀ a ∈ A.H0, σ a = a := by
  have hc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ.1).continuous
  let T : Subfield CC := RingHom.eqLocusField σ.toRingHom (RingHom.id CC)
  have hT : IsClosed (T : Set CC) := isClosed_eq hc continuous_id
  have hle : A.H0 ≤ T := by
    change (A.H0 : Set CC) ⊆ T
    rw [A.H0_eq]
    refine closure_minimal (Subfield.closure_le.2 ?_) hT
    rintro _ (⟨z, hz, rfl⟩ | ⟨j, rfl⟩)
    · show σ (A.io z) = A.io z
      rw [hσ.2.1, hz u hu]
    · show σ (S.y j) = S.y j
      exact hσ.2.2 j
  exact fun a ha => hle ha

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
