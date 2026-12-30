import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.GeneralClosedPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericArcClosure
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open LocalAtP (PlainUniversalRingEmpty uP)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

omit [Fact (7 ≤ p)] in
theorem pt_small {C : CompleteFieldOverPadicComplex p} {f : O →+* C} (hf : IsPoint f) : (∀ a, ‖f a‖ ≤ 1) ∧ ∀ a ∈ maximalIdeal O, ‖f a‖ < 1 := by
  obtain ⟨M, ρ, h0, h1, H⟩ := hf
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_contra! h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M h
    have := H 0 (a ^ m) (by simp)
    rw [map_pow, norm_pow, pow_zero, mul_one] at this
    linarith
  · have t : Filter.Tendsto (fun k => M * ρ ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M
    obtain ⟨k, hk⟩ := (t.eventually (eventually_lt_nhds (zero_lt_one' ℝ))).exists
    have := H k (a ^ k) (Ideal.pow_mem_pow ha k)
    rw [map_pow, norm_pow] at this
    by_contra! h
    linarith [one_le_pow₀ (n := k) h]

omit [Fact (7 ≤ p)] in
theorem int_norm_le {C : CompleteFieldOverPadicComplex p} [Algebra O C] (h : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) {x : C} (hx : IsIntegral O x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hm, hP⟩ := hx
  by_contra! h1
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hP
  have hlt : ‖∑ i ∈ Finset.range P.natDegree, algebraMap O C (P.coeff i) * x ^ i‖ < ‖x ^ P.natDegree‖ := by
    rcases Nat.eq_zero_or_pos P.natDegree with hz | hp
    · simp [hz]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := ‖x‖ ^ (P.natDegree - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (h _)).trans (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega))
    · rw [norm_pow]; exact pow_lt_pow_right₀ h1 (by omega)
  rw [eq_neg_of_add_eq_zero_left hP, norm_neg] at hlt
  exact lt_irrefl _ hlt

omit [Fact (7 ≤ p)] in
theorem num_norm {C : CompleteFieldOverPadicComplex p} [Algebra O C] (h : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) (h' : ∀ a ∈ maximalIdeal O, ‖algebraMap O C a‖ < 1)
    (N : LocalAtP.Num O (C : Type)) : (∀ x : N.Λ, ‖(x : C)‖ ≤ 1) ∧ ∀ x ∈ maximalIdeal N.Λ, ‖(x : C)‖ < 1 := by
  have le : ∀ x : N.Λ, ‖(x : C)‖ ≤ 1 := fun x => int_norm_le h ((Algebra.IsIntegral.isIntegral x).map N.Λ.val)
  refine ⟨le, fun x hx => ?_⟩
  have hr : x ∈ ((maximalIdeal O).map (algebraMap O N.Λ)).radical :=
    (radical_map_maximalIdeal (Algebra.IsIntegral.isIntegral (R := O) (A := N.Λ))).ge hx
  obtain ⟨m, hm⟩ := hr
  have key : ∀ y ∈ (maximalIdeal O).map (algebraMap O N.Λ), ‖(y : C)‖ < 1 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩; exact h' a ha
    · simp
    · intro a b _ _ ha hb
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
    · intro a b _ hb
      show ‖(a : C) * b‖ < 1
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (le a)) hb
  have hk := key _ hm
  rw [SubmonoidClass.coe_pow, norm_pow] at hk
  by_contra! h1
  linarith [one_le_pow₀ (n := m) h1]

theorem locus_point {𝔶 𝔓 : Ideal (PlainUniversalRingEmpty O D n)} {𝔠 : RankInduction₂.Cond D.K} (hL : LocalAtP.IsLocus 𝔶 𝔠 S 𝔓) (hp : ¬ 𝔠.modp)
    (C : CompleteFieldOverPadicComplex p) (f : O →+* C) (hf : IsPoint f) (T : Finset (PlainUniversalRingEmpty O D n)) (hT : ∀ h ∈ T, h ∉ 𝔓) :
    ∃ q : PlainUniversalRingEmpty O D n →+* C, 𝔓 ≤ RingHom.ker q ∧ (∀ h ∈ T, q h ≠ 0) ∧ q.comp (algebraMap O _) = f ∧
      (∀ j, j.1 ∈ 𝔠.zero → q ((uP O D Empty n).t j) = 0) ∧
      ((Ideal.Quotient.mk (RingHom.ker q)).comp (algebraMap O (PlainUniversalRingEmpty O D n))).Finite ∧
      (∀ r, ‖q r‖ ≤ 1) ∧ ∀ r ∈ maximalIdeal (PlainUniversalRingEmpty O D n), ‖q r‖ < 1 := by
  letI := f.toAlgebra
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (C : Type)).injective
  obtain ⟨h1, h2⟩ := pt_small hf
  have q𝔓 : 𝔓.IsPrime := hL.min.1.1
  have hpn : (p : PlainUniversalRingEmpty O D n) ∉ 𝔓 := fun h => hp (hL.p_mem.1 h)
  have hinj : Function.Injective (algebraMap O (C : Type)) :=
    LocalAtP.TripodSolutions.EqualComponents.inj_of_finite (p := p) (A := O) (O := O) inferInstance _ (NeZero.ne _)
  obtain ⟨N, z, hz, le, -, hX, -⟩ := LocalAtP.TripodSolutions.EqualComponents.exists_spread (p := p) (C := (C : Type)) q𝔓 (LocalAtP.RealPair.noeth hL) hpn (Algebra.ofId O _)
    (v₀ := Algebra.ofId O (C : Type)) (Module.Finite.of_surjective (Algebra.ofId O (C : Type)).rangeRestrict.toLinearMap (Algebra.ofId O (C : Type)).rangeRestrict_surjective)
    (by
      intro r hr
      have : r = 0 := hinj (by rw [map_zero]; exact hr)
      simp [this])
    (X := (T : Set (PlainUniversalRingEmpty O D n))) T.finite_toSet.countable (F := 1) Polynomial.monic_one q𝔓 le_rfl
    (fun B _ _ φ _ => by rw [Polynomial.map_one]; exact ⟨Polynomial.Splits.one, fun k _ => by simp⟩)
  refine ⟨(N.Λ.val.toRingHom).comp z.toRingHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    show ((z r : N.Λ) : C) = 0
    rw [show z r = 0 from le hr]; rfl
  · intro t ht h0
    exact hT t ht (hX t ht (Subtype.ext h0))
  · ext r
    show ((z (algebraMap O _ r) : N.Λ) : C) = f r
    rw [AlgHom.commutes]; rfl
  · intro j hj
    show ((z ((uP O D Empty n).t j) : N.Λ) : C) = 0
    rw [show z ((uP O D Empty n).t j) = 0 from le ((hL.t_mem j).2 hj)]; rfl
  · set I := RingHom.ker ((N.Λ.val.toRingHom).comp z.toRingHom)
    let g : (PlainUniversalRingEmpty O D n ⧸ I) →ₐ[O] N.Λ := Ideal.Quotient.liftₐ I z (fun a ha => Subtype.ext ha)
    have gi : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      show ((z r : N.Λ) : C) = 0
      rw [show z r = 0 from hx]; rfl
    have : Module.Finite O (PlainUniversalRingEmpty O D n ⧸ I) := Module.Finite.of_injective g.toLinearMap gi
    exact RingHom.finite_algebraMap.2 this
  · intro r
    exact (num_norm h1 h2 N).1 (z r)
  · intro r hr
    exact (num_norm h1 h2 N).2 (z r) (fun u => hr (hz.1 r u))

end ArtinAllFieldsProofs.ArcExistence
