import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open IsLocalRing LocalLiftingRing

variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem approx (R : CompleteNoetherianLocalAlgebra E) (s : Finset R.R) (hs : Submodule.span R.R (s : Set R.R) = maximalIdeal R.R) :
    ∀ (N : ℕ) (r : R.R), ∃ t ∈ Algebra.adjoin (OE E) (s : Set R.R), r - t ∈ maximalIdeal R.R ^ N := by
  set m := maximalIdeal R.R with hm
  set T := Algebra.adjoin (OE E) (s : Set R.R) with hT
  have hQ : ∀ N, ∀ z ∈ m ^ N, ∃ t ∈ T, t ∈ m ^ N ∧ z - t ∈ m ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      intro z _
      obtain ⟨o, ho⟩ := R.res z
      exact ⟨algebraMap _ _ o, Subalgebra.algebraMap_mem _ _, by simp, by rw [zero_add, pow_one]; exact ho⟩
    | succ N ih =>
      have hadd : ∀ a b, (∃ t ∈ T, t ∈ m ^ (N + 1) ∧ a - t ∈ m ^ (N + 1 + 1)) →
          (∃ t ∈ T, t ∈ m ^ (N + 1) ∧ b - t ∈ m ^ (N + 1 + 1)) →
          ∃ t ∈ T, t ∈ m ^ (N + 1) ∧ a + b - t ∈ m ^ (N + 1 + 1) := by
        rintro a b ⟨t, ht, htm, hat⟩ ⟨u, hu, hum, hbu⟩
        refine ⟨t + u, T.add_mem ht hu, Ideal.add_mem _ htm hum, ?_⟩
        rw [show a + b - (t + u) = (a - t) + (b - u) by ring]
        exact Ideal.add_mem _ hat hbu
      have hsmul : ∀ c a, (∃ t ∈ T, t ∈ m ^ (N + 1) ∧ a - t ∈ m ^ (N + 1 + 1)) →
          ∃ t ∈ T, t ∈ m ^ (N + 1) ∧ c * a - t ∈ m ^ (N + 1 + 1) := by
        rintro c a ⟨t, ht, htm, hat⟩
        obtain ⟨o, ho⟩ := R.res c
        refine ⟨algebraMap _ _ o * t, T.mul_mem (Subalgebra.algebraMap_mem _ _) ht,
          Ideal.mul_mem_left _ _ htm, ?_⟩
        rw [show c * a - algebraMap _ _ o * t = (c - algebraMap _ _ o) * t + c * (a - t) by ring]
        refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hat)
        rw [pow_succ' m (N + 1)]
        exact Ideal.mul_mem_mul ho htm
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => hadd x y hx hy)
      rw [← hs] at hb
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, ht, htm, hat⟩ := ih a ha
        have hym : y ∈ m := hs ▸ Submodule.subset_span hy
        refine ⟨t * y, T.mul_mem ht (Algebra.subset_adjoin hy), ?_, ?_⟩
        · rw [pow_succ]; exact Ideal.mul_mem_mul htm hym
        · rw [show a * y - t * y = (a - t) * y by ring, pow_succ]; exact Ideal.mul_mem_mul hat hym
      | zero => exact ⟨0, T.zero_mem, Ideal.zero_mem _, by simp⟩
      | add x y _ _ hx hy => rw [mul_add]; exact hadd _ _ hx hy
      | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact hsmul c _ hx
  intro N
  induction N with
  | zero => intro r; exact ⟨0, T.zero_mem, by simp⟩
  | succ N ih =>
    intro r
    obtain ⟨t, ht, hrt⟩ := ih r
    obtain ⟨u, hu, -, hu'⟩ := hQ N _ hrt
    exact ⟨t + u, T.add_mem ht hu, by rw [show r - (t + u) = r - t - u by ring]; exact hu'⟩

theorem pt_fin (R : CompleteNoetherianLocalAlgebra E) (x : R.R →ₐ[OE E] AutomorphyLiftingStatement.Ql p) :
    ∃ E' : LocalLiftingRing.Cf p, E ≤ E' ∧ ∀ [FiniteDimensional ℚ_[p] E], FiniteDimensional ℚ_[p] E' ∧ ∀ r, x r ∈ E' := by
  classical
  obtain ⟨s, hs⟩ := (maximalIdeal R.R).fg_of_isNoetherianRing
  set S : Set (AutomorphyLiftingStatement.Ql p) := x '' (s : Set R.R) with hS
  haveI : Finite S := (s.finite_toSet.image _).to_subtype
  haveI hfa : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] S, le_sup_left, fun {fdE} => ⟨inferInstance, fun r => ?_⟩⟩
  set E' := E ⊔ IntermediateField.adjoin ℚ_[p] S with hE'
  have hT : ∀ t ∈ Algebra.adjoin (OE E) (s : Set R.R), x t ∈ E' := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem y hy => exact (le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩)
    | algebraMap o => rw [x.commutes]; exact (le_sup_left : E ≤ E') (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1
    | add a b _ _ ha hb => rw [map_add]; exact E'.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact E'.mul_mem ha hb
  obtain ⟨c, hc1, hc0, hc⟩ := LocalLiftingRing.pt_pow R x
  choose t ht hrt using fun N => approx R s hs N r
  haveI : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule E'.toSubalgebra) := (inferInstance : FiniteDimensional ℚ_[p] E')
  have hcl : IsClosed ((Subalgebra.toSubmodule E'.toSubalgebra : Submodule ℚ_[p] (AutomorphyLiftingStatement.Ql p)) : Set (AutomorphyLiftingStatement.Ql p)) :=
    Submodule.closed_of_finiteDimensional _
  refine hcl.mem_of_tendsto (f := fun N => x (t N)) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun N => hT _ (ht N))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  rw [norm_sub_rev, ← map_sub]
  exact hc N _ (hrt N)

end ArtinGaloisProofs.UnramifiedQuotientOnComponent
