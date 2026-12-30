import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open Matrix ProP.Family
open ProP.Count (Mat)

open Polynomial in
theorem dense_isAlgebraic (p : ℕ) [Fact p.Prime] : Dense {x : ℂ_[p] | IsAlgebraic ℚ x} := by
  refine .of_closure <| UniformSpace.Completion.denseRange_coe.mono <| Set.range_subset_iff.2 fun a =>
    Metric.mem_closure_iff.2 fun ε hε => ?_
  have ha := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a
  have hδ : 0 < (ε / max ‖a‖ 1) ^ (minpoly ℚ_[p] a).natDegree / ((minpoly ℚ_[p] a).natDegree + 1) := by positivity
  obtain ⟨P, hP, degree, near⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast p) (minpoly.monic ha) hδ
  obtain ⟨b, hb, lt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ (minpoly.aeval _ a) (minpoly.monic ha)
    (hP.map _) (by simp [degree]) near (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) (minpoly.natDegree_pos ha).ne',
    div_mul_cancel₀ _ (by positivity)] at lt
  have hb : IsAlgebraic ℚ b := ⟨P, hP.ne_zero, by simpa using (mem_aroots.1 hb).2⟩
  exact ⟨b, hb.algHom (algebraMap (PadicAlgCl p) ℂ_[p]).toRatAlgHom,
    by rwa [UniformSpace.Completion.dist_eq, dist_eq_norm]⟩

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω : Mat g ℂ} {f : (Fin (g + g) → ℂ) → ℂ}

theorem norm_two_lt_one (ι : ℂ ≃+* ℂ_[2]) : ‖ι 2‖ < 1 := by
  simpa only [map_natCast, PadicComplex.coe_natCast, ← Nat.cast_ofNat (R := ℂ) (n := 2)] using
    (PadicComplex.norm_extends' 2 (2 : ℕ)).trans_lt Padic.norm_p_lt_one

theorem exists_supLE_smul (H : HasCoordinates ι Ω) (hf : f ∈ ofDegree Ω k) :
    ∃ ε > 0, ∀ c : ℂ, ‖ι c‖ < ε → SupLE ι 1 (c • f) := by
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation k 3 (by decide)
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt one_pos (∑ i, ‖ι (f (labelPoint a (t i)))‖)
  refine ⟨ε, hε, fun c hc x => le_trans ?_ lt.le⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, map_mul, ← congrFun (sum f hf) (toComplex x), Finset.sum_apply, map_sum]
  exact norm_mul_le_of_le (norm_sum_le_of_le _ fun i _ => by
    simpa using mul_le_of_le_one_right (norm_nonneg (ι (f (labelPoint a (t i))))) ((he i).2 x)) hc.le

theorem exists_algebraic_form (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) {N c : ℂ} (hN : N ≠ 0) (hc : c ≠ 0)
    (s : Quarter g → ℂ) : ∃ t, SupLE ι 1 (thetaForm Ω t) ∧ ∀ β, IsAlgebraic ℚ ((s + c • t) β * N) := by
  have key (β) : ∃ t : ℂ, SupLE ι 1 (t • thetaGerm Ω 1 0 β) ∧ IsAlgebraic ℚ ((s β + c * t) * N) := by
    obtain ⟨ε, hε, small⟩ := exists_supLE_smul H (k := 1) (by simpa [ofDegree] using thetaGerm_mem hΩ β)
    have pos : 0 < ‖ι (c * N)‖ := norm_pos_iff.2 (by simp [hc, hN])
    obtain ⟨y, hy, lt⟩ := (dense_isAlgebraic 2).exists_dist_lt (ι (s β * N)) (mul_pos hε pos)
    refine ⟨(ι.symm y - s β * N) / (c * N), small _ ?_, ?_⟩
    · rwa [map_div₀, norm_div, div_lt_iff₀ pos, map_sub, ι.apply_symm_apply, ← dist_eq_norm']
    · rw [show (s β + c * ((ι.symm y - s β * N) / (c * N))) * N = ι.symm y by field_simp; ring]
      exact IsAlgebraic.algHom ι.symm.toRingHom.toRatAlgHom hy
  choose t ht algebraic using key
  exact ⟨t, Finset.sum_induction _ (SupLE ι 1) (fun _ _ => .add) (fun _ => by simp) fun β _ => ht β, algebraic⟩

open IsLocalRing Submodule in
theorem exists_algebraic_generators (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) {N : ℂ} (hN : N ≠ 0) :
    ∃ (n : ℕ) (s : Fin n → Quarter g → ℂ),
      (∀ i β, IsAlgebraic ℚ (s i β * N)) ∧ Generates ι Ω fun i => thetaForm Ω (s i) := by
  obtain ⟨n, s, hs⟩ := H.generators
  choose t ht algebraic using fun i => exists_algebraic_form hΩ H hN two_ne_zero (s i)
  refine ⟨n, _, algebraic, fun f => Iff.trans (SetLike.ext_iff.1 ?_ f) (hs f)⟩
  let two : Charts.integers ι := ⟨2, (norm_two_lt_one ι).le⟩
  have small (i) := smul_mem_smul ((residue_eq_zero_iff two).1 ((Charts.residue_eq_zero ι).2 (norm_two_lt_one ι)))
    ((hs _).2 ⟨thetaForm_mem hΩ _, ht i⟩)
  have e (i) : thetaForm Ω (s i + (2 : ℂ) • t i) = thetaForm Ω (s i) + two • thetaForm Ω (t i) := by
    rw [map_add, map_smul]
    rfl
  simp only [e]
  refine le_antisymm ?_ (le_of_le_smul_of_le_jacobson_bot (fg_span (Set.finite_range _))
    (maximalIdeal_le_jacobson _) ?_) <;> refine span_le.2 (Set.range_subset_iff.2 fun i => ?_)
  · exact add_mem (subset_span ⟨i, rfl⟩) (smul_le_right (small i))
  · exact (Submodule.add_mem_iff_left _ (mem_sup_right (small i))).1 (mem_sup_left (subset_span ⟨i, rfl⟩))

theorem generatorsAreAlgebraic (coordinates : CoordinatesExist ι) : GeneratorsAreAlgebraic ι :=
  fun g Ω hΩ good _ hβ => exists_algebraic_generators hΩ (coordinates g Ω hΩ good) hβ

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
