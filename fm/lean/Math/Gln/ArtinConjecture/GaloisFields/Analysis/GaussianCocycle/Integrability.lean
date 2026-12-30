import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.ThetaBound
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.Stokes
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation
variable {J : Type} [Fintype J] [DecidableEq J] {I : Type} [Fintype I]

def T (H : I → Matrix J J ℂ) (t : I → ℝ) : Matrix J J ℂ := ∑ k, (t k : ℂ) • H k

theorem continuous_T (H : I → Matrix J J ℂ) : Continuous (T H) := by
  unfold T; fun_prop

theorem T_scale (H : I → Matrix J J ℂ) (t : I → ℝ) {r : ℝ} (hr : r ≠ 0) :
    (T H t : J → J → ℂ) = r • (T H (fun k => t k / r) : J → J → ℂ) := by
  ext a b
  simp only [T, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; field_simp

theorem simplex_mem {t : I → ℝ} (ht : ∀ k, 0 < t k) (hr : 0 < ∑ k, t k) : (fun k => t k / ∑ k, t k) ∈ stdSimplex ℝ I :=
  ⟨fun k => div_nonneg (ht k).le hr.le, by rw [← Finset.sum_div, div_self hr.ne']⟩

variable [Nonempty J]

theorem simplex_dom (H : I → Matrix J J ℂ) (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) :
    (fun τ => (T H τ : J → J → ℂ)) '' stdSimplex ℝ I ⊆ Dom J := by
  rintro _ ⟨τ, ⟨h0, h1⟩, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k, 0 < τ k := by
    by_contra hc; push_neg at hc
    have : ∑ k, τ k ≤ 0 := Finset.sum_nonpos fun k _ => hc k
    linarith
  exact dom_sum (fun k => (H k : J → J → ℂ)) hH τ h0 k0 hk0

theorem simplex_compact (H : I → Matrix J J ℂ) : IsCompact ((fun τ => (T H τ : J → J → ℂ)) '' stdSimplex ℝ I) :=
  (isCompact_stdSimplex ℝ I).image (continuous_T H)

theorem theta_cont (h1 : T1a) {α : Frac J} (hα : Good α) :
    ContinuousOn (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (Dom J ×ˢ Set.univ) :=
  (h1 J α hα).1.continuousOn

theorem term_bound (h1 : T1a) {α : Frac J} (hα : Good α) {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J) (cC : IsCompact C) :
    ∃ b : (J → ℂ) → ℝ, Summable b ∧ ∀ X ∈ C, ∀ V : J → J → J → ℂ, ∀ l : J → ℂ,
      ‖α l (Matrix.of X *ᵥ star l) * Complex.exp (-herm (Matrix.of X) l l) * (Matrix.of fun i => Matrix.of (V i) *ᵥ star l).det‖ ≤
        ((Fintype.card J).factorial * ((Fintype.card J) * ‖V‖) ^ Fintype.card J) * b l := by
  obtain ⟨b, hb, hb'⟩ := ((h1 J α hα).2 C hC cC).1
  refine ⟨b, hb, fun X hX V l => ?_⟩
  have hd := det_bound V ‖V‖ (fun i j k => (norm_le_pi_norm (V i j) k).trans ((norm_le_pi_norm (V i) j).trans (norm_le_pi_norm V i))) l
  have e := hb' X hX l
  have lp : ‖l‖ ^ Fintype.card J ≤ (1 + ‖l‖) ^ Fintype.card J := by gcongr; linarith
  rw [norm_mul]
  calc _ ≤ ‖α l (Matrix.of X *ᵥ star l) * Complex.exp (-herm (Matrix.of X) l l)‖ *
        ((Fintype.card J).factorial * ((Fintype.card J) * ‖V‖ * ‖l‖) ^ Fintype.card J) := by gcongr
    _ = ((Fintype.card J).factorial * ((Fintype.card J) * ‖V‖) ^ Fintype.card J) *
        (‖α l (Matrix.of X *ᵥ star l) * Complex.exp (-herm (Matrix.of X) l l)‖ * ‖l‖ ^ Fintype.card J) := by ring
    _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left lp (norm_nonneg _)).trans e

theorem orth_bound (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) [Nonempty I] (H : I → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (M : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (A : J → J → J → ℂ) (t : I → ℝ), (∀ k, 0 < t k) →
      ‖theta α (T H t) A‖ ≤ c * ‖A‖ ^ Fintype.card J * TwoSidedDecayWeight M (∑ k, t k) := by
  obtain ⟨c, c0, hc⟩ := kb h1 h2 hα (simplex_dom H hH) (simplex_compact H) M
  refine ⟨c, c0, fun A t ht => ?_⟩
  have hr : 0 < ∑ k, t k := Finset.sum_pos (fun k _ => ht k) Finset.univ_nonempty
  have := hc _ ⟨_, simplex_mem ht hr, rfl⟩ A _ hr
  convert this using 2
  exact congrArg (fun X : J → J → ℂ => theta α X A) (T_scale H t hr.ne')

theorem integrable_P [Nonempty I] : Integrable (fun t : I → ℝ => P t) := by
  have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) := integrable_one_add_norm (by norm_num)
  exact Integrable.fintype_prod (f := fun _ x => (1 + ‖x‖) ^ (-(2 : ℝ))) (μ := fun _ => volume) fun _ => this

theorem gaussAt_eq (H : J → Matrix J J ℂ) (α : Frac J) (t : J → ℝ) :
    gaussAt H α t = theta α (T H t) (fun i => (H i : J → J → ℂ)) := rfl

theorem part1 (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) (H : J → Matrix J J ℂ) (hH : ∀ i, (H i : J → J → ℂ) ∈ Dom J) :
    (∀ t : J → ℝ, (∀ i, 0 < t i) → Summable fun l : J → ℂ => α l ((∑ i, (t i : ℂ) • H i) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ i, (t i : ℂ) • H i) l l) * (Matrix.of fun i => H i *ᵥ star l).det) ∧
    IntegrableOn (ArtinSoluble.Z.K.gaussAt H α) {t : J → ℝ | ∀ i, 0 < t i} := by
  have hT : ∀ t : J → ℝ, (∀ i, 0 < t i) → (T H t : J → J → ℂ) ∈ Dom J := fun t ht =>
    dom_sum (fun k => (H k : J → J → ℂ)) hH t (fun k => (ht k).le) (Classical.arbitrary J) (ht _)
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨b, hb, hb'⟩ := term_bound h1 hα (C := {(T H t : J → J → ℂ)}) (Set.singleton_subset_iff.2 (hT t ht)) isCompact_singleton
    exact (hb.mul_left _).of_norm_bounded (fun l => hb' _ rfl (fun i => (H i : J → J → ℂ)) l)
  · obtain ⟨c, c0, hc⟩ := orth_bound h1 h2 hα H hH (2 * Fintype.card J + 1)
    set A0 : J → J → J → ℂ := fun i => (H i : J → J → ℂ) with hA0
    have ms : MeasurableSet {t : J → ℝ | ∀ i, 0 < t i} := ArtinSoluble.L.Op.Th.measurableSet_orth (I := J)
    have meas : ContinuousOn (fun t => theta α (T H t) A0) {t : J → ℝ | ∀ i, 0 < t i} :=
      (theta_cont h1 hα).comp (f := fun t : J → ℝ => ((T H t : J → J → ℂ), A0))
        ((continuous_T H).prodMk continuous_const).continuousOn fun t ht => ⟨hT t ht, Set.mem_univ _⟩
    have bnd : ∀ t ∈ {t : J → ℝ | ∀ i, 0 < t i}, ‖theta α (T H t) A0‖ ≤
        (c * ‖A0‖ ^ Fintype.card J * 4 ^ Fintype.card J) * P t := fun t ht => by
      refine (hc A0 t ht).trans ?_
      rw [mul_assoc _ (4 ^ Fintype.card J : ℝ)]
      gcongr
      exact (weight _ le_rfl t ht).1
    exact Integrable.mono' (integrable_P.const_mul _).integrableOn (meas.aestronglyMeasurable ms)
      (ae_restrict_of_forall_mem ms bnd)

end ArtinGaloisProofs.GaussianCocycleRelation
