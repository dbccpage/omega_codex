import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PoleFunctionsSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Integrality.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open Polynomial AbsoluteGrothendieck.ReductionOfPlaces AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
open scoped IntermediateField

variable {κ : Type} [Field κ] [IsAlgClosed κ] {C : Cv κ}

theorem deg_nsmul (n : ℕ) (D : Dv κ C.F) : deg (n • D) = n * deg D := by
  rw [← natCast_zsmul, deg_smul]

theorem poles_pow_add {s y : C.F} {n N : ℕ} (hy : y ∈ LL (n • poleDivisor₇ κ s)) (h : n < N) :
    poleDivisor₇ κ (s ^ N + y) = N • poleDivisor₇ κ s := by
  ext P
  have hP := hy.imp_right (· P)
  simp only [Finsupp.smul_apply, poleDivisor_apply₅, nsmul_eq_mul] at hP ⊢
  rcases le_or_gt 0 (ord P s) with hs | hs
  · rw [max_eq_left (neg_nonpos.2 hs), mul_zero] at hP ⊢
    rw [max_eq_left_iff, neg_nonpos, ← mem_iff_ord]
    exact add_mem (pow_mem ((mem_iff_ord P s).2 hs) N)
      (hP.elim (· ▸ zero_mem _) (mem_iff_ord P y).2)
  · have hs0 : s ≠ 0 := fun e => by simp [e, ord_zero] at hs
    rw [max_eq_right (neg_nonneg.2 hs.le)] at hP ⊢
    zify at h
    rw [(ord_add_of_lt P (pow_ne_zero N hs0) (hP.imp_right fun _ => by rw [ord_pow]; nlinarith)).2,
      ord_pow, max_eq_right (by nlinarith), mul_neg]

theorem transcendental_iff_exists_pole {s : C.F} :
    Transcendental κ s ↔ ∃ P : Place κ C.F, 0 < poleDivisor₇ κ s P := by
  rw [Transcendental, not_iff_comm]
  simp only [not_exists, poleDivisor_apply₅, not_lt, max_le_iff, le_refl, true_and, neg_nonpos]
  refine ⟨fun h => ?_, fun h P => ?_⟩
  · obtain ⟨c, rfl⟩ := const_of_regular h
    exact isAlgebraic_algebraMap c
  · obtain ⟨c, rfl⟩ := const_of_algebraic h
    rw [ord_const]

theorem exists_ne_pow {p g : ℕ} (hp : 2 ≤ p) (hg : IsRiemannGenus κ C.F g) {s : C.F} (hs : Transcendental κ s) :
    ∃ y : C.F, (∀ h, h ^ p ≠ y) ∧ ∀ n > p * g, y ∈ LL (n • poleDivisor₇ κ s) := by
  classical
  obtain ⟨P, hP⟩ := transcendental_iff_exists_pole.1 hs
  zify at hp
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 <|
    show ¬ RiemannRochSubmodule₅ (.single P (p * g + 1 : ℤ)) ≤ RiemannRochSubmodule₅ (.single P (p * g : ℤ)) from fun h => by
      have := finiteDimensional_riemannRochSpace₂ (.single P (p * g : ℤ))
      have h0 := Submodule.finrank_mono h
      have h1 := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := .single P (p * g)) (by rw [deg_single]; nlinarith)
      have h2 := hg.1 (.single P (p * g + 1))
      rw [deg_single, riemannRochDim_eq_finrank] at h1 h2
      omega
  rw [mem_riemannRochSpace] at hy hy'
  refine ⟨y, ?_, fun n hn => hy.imp_right fun h Q => (neg_le_neg ?_).trans (h Q)⟩
  · rintro h rfl
    refine hy' (hy.imp_right fun H Q => ?_)
    have := H Q
    rw [Finsupp.single_apply, ord_pow] at this ⊢
    split_ifs at this ⊢
    · have : -(g : ℤ) ≤ ord Q h := by by_contra!; nlinarith
      nlinarith
    · exact this
  · rw [Finsupp.single_apply, Finsupp.smul_apply, nsmul_eq_mul]
    split_ifs with e
    · subst e
      zify at hn
      nlinarith
    · exact mul_nonneg n.cast_nonneg (poleDivisor_apply_nonneg₂ s Q)

theorem exists_clear_poles {s : C.F} (hs : Transcendental κ s) (f : C.F) :
    ∃ d : κ[X], aeval s d ≠ 0 ∧ Fn κ s (aeval s d * f) := by
  have := finiteDimensional_adjoin_of_transcendental₅ hs
  obtain ⟨a, ha, q, hq, h0⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (R := κ⟮s⟯) f)).exists_integral_multiple
  have poly (a : Algebra.adjoin κ {s}) : ∃ d : κ[X], aeval s d = a :=
    (Algebra.adjoin_singleton_eq_range_aeval κ s).le a.2
  obtain ⟨d, hd⟩ := poly a
  refine ⟨d, by simpa [hd] using ha, fun P hP => ?_⟩
  rw [eval2_monic_eq_pow_add_sum_range _ hq] at h0
  rw [hd]
  refine mem_valuationSubring_of_monic_relation₂ P.1 _ (fun i => ?_) h0
  obtain ⟨e, he⟩ := poly (q.coeff i)
  exact (congrArg (· ∈ P.1) he).mp (aeval_mem_place₁₀ P hP e)

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : Cv k} {R : ReductionValuationRing X C} {s : R.O}

theorem genus_le_of_regular (hs : R.KeepsDegree s) {g g' : ℕ} (hg : IsRiemannGenus k X.F g) (hg' : IsRiemannGenus κ C.F g') :
    g' ≤ g := by
  have hI := integrality_of_coordinates_of_bases R (reductionCoordinates_holds R) (existsBasisWithReducedBasis_holds R)
  have h0 : R.r s ≠ 0 := ne_zero_of_transcendental₄ hs.1
  have hi := on_inv R s h0
  have e := reduction_inv R h0 hi
  have hs' : R.KeepsDegree ⟨_, hi⟩ :=
    ⟨e ▸ fun h => hs.1 (by simpa using h.inv), by rw [e, deg_poleDivisor_inv, hs.2]; exact (deg_poleDivisor_inv _).symm⟩
  have h1 := (dm_le_dm_reduction_and_lift_of_ge R (on_on R s hs) ((2 * g') • poleDivisor₇ k s.1) ((2 * g') • poleDivisor₇ κ (R.r s))
    fun f hf => by
      rw [mem_LL_nsmul_poleDivisor_iff (on_ne R s h0)] at hf
      have := (hI ⟨_, hi⟩ (f * ⟨_, hi⟩ ^ (2 * g')) hs' hf.2).1
      rw [map_mul, map_pow, e] at this
      exact (mem_LL_nsmul_poleDivisor_iff h0 _ _).2 ⟨(hI s f hs hf.1).1, this⟩).1
  have h2 := riemannRoch_of_two_mul_genus_sub_one_le_deg hg' (D := (2 * g') • poleDivisor₇ κ (R.r s))
    (by rw [deg_nsmul]; push_cast; nlinarith [one_le_deg_poleDivisor_of_transcendental hs.1])
  have h3 := hg.1 ((2 * g') • poleDivisor₇ k s.1)
  rw [deg_nsmul, ← hs.2, ← deg_nsmul] at h3
  omega

theorem exists_regular_separating (p : ℕ) [hp : Fact p.Prime] [CharP κ p] (hR : R.Good) (hs : R.KeepsDegree s) :
    ∃ x : R.O, R.KeepsDegree x ∧ ∀ h, h ^ p ≠ R.r x := by
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  obtain ⟨-, -, m, hm⟩ := poleFunctions_reduction_surjective R (reductionCoordinates_holds R) (on_on R) (integrality_of_coordinates_of_bases R (reductionCoordinates_holds R) (existsBasisWithReducedBasis_holds R)) s hR hs
  obtain ⟨g, -, hg⟩ := hR
  obtain ⟨y, hy, hpoles⟩ := exists_ne_pow hp.out.two_le hg hs.1
  obtain ⟨n, hn, hn'⟩ : ∃ n, m ≤ n ∧ p * g < n := ⟨m + p * g + 1, by omega, by omega⟩
  obtain ⟨f, hf, rfl⟩ := hm n hn y (hpoles n hn')
  have hlt : n < n * p := lt_mul_of_one_lt_right (by omega) hp.out.one_lt
  have e := poles_pow_add (hpoles n hn') hlt
  refine ⟨s ^ (n * p) + f, ⟨?_, ?_⟩, fun h hh => hy (h - R.r s ^ n) ?_⟩
  · rw [map_add, map_pow, transcendental_iff_exists_pole, e]
    exact (transcendental_iff_exists_pole.1 hs.1).imp fun P hP => nsmul_pos hP (by omega)
  · rw [map_add, map_pow, e, deg_nsmul, hs.2, ← deg_nsmul, ← poles_pow_add hf hlt]
    rfl
  · rw [sub_pow_char, hh, map_add, map_pow, pow_mul, add_sub_cancel_left]

theorem inv_aeval_mem (hs : R.KeepsDegree s) {P : k[X]} (hP : P.Monic) :
    aeval s.1 P ≠ 0 ∧ (aeval s.1 P)⁻¹ ∈ R.O := by
  obtain ⟨ht, hc⟩ := transcendental_and_coeff_mem_of_aeval_mem R (reductionCoordinates_holds R) hs
  have h0 : aeval s.1 P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  obtain ⟨a, ha, hu⟩ := on_scale R s hs.1 P h0
  have ha0 : a ≠ 0 := fun e => on_ne R _ hu (by simp [e])
  refine ⟨h0, ?_⟩
  simpa [hP, ha0] using mul_mem (on_inv R _ hu) (hc _ ha P.natDegree)

theorem le_of_regular (hs : R.KeepsDegree s) {V : ValuationSubring X.F}
    (h : ∀ P : k[X], aeval s.1 P ∈ R.O → aeval s.1 P ∈ V)
    (h' : ∀ P : k[X], (aeval s.1 P)⁻¹ ∈ R.O → (aeval s.1 P)⁻¹ ∈ V) : R.O ≤ V := by
  intro f hf
  obtain ⟨d, hd, hpoles⟩ := exists_clear_poles (on_tr R s hs.1) f
  obtain ⟨a, ha, hu⟩ := on_scale R s hs.1 d hd
  obtain ⟨G, hG, hc, h0⟩ := monic_integrality R (reductionCoordinates_holds R) (existsBasisWithReducedBasis_holds R) s ⟨_, mul_mem ha hf⟩ hs fun Q hQ => by
    simpa [mul_assoc] using mul_mem (Q.2.1 a) (hpoles Q hQ)
  rw [eval2_monic_eq_pow_add_sum_range _ hG] at h0
  rw [← inv_mul_cancel_left₀ (on_ne R _ hu) f]
  exact mul_mem (h' _ (on_inv R _ hu)) (mem_valuationSubring_of_monic_relation₂ V _ (fun i => h _ (aeval_mem_valuationSubring_of_coeff_mem R.O s.2 (hc i))) h0)

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
