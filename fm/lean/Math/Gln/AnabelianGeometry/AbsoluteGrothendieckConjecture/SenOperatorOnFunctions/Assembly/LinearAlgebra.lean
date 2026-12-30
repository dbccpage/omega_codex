import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N)

theorem fallingFactorial_succ (n : ℕ) (f : N) : PP T (n + 1) f = T (PP T n f) - (n : K) • PP T n f := by
  simp [PP, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]

theorem fallingFactorial_comm (n : ℕ) (f : N) : PP T n (T f) = T (PP T n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fallingFactorial_succ, fallingFactorial_succ, ih, map_sub, map_smul]

theorem fallingFactorial_succ_right (n : ℕ) (f : N) : PP T (n + 1) f = PP T n (T f - (n : K) • f) := by
  rw [fallingFactorial_succ, map_sub, map_smul, fallingFactorial_comm]

theorem fallingFactorial_mem (S : Submodule K N) (hS : ∀ f ∈ S, T f ∈ S) (n : ℕ) : ∀ f ∈ S, PP T n f ∈ S := by
  intro f hf
  induction n with
  | zero => exact hf
  | succ n ih => rw [fallingFactorial_succ]; exact S.sub_mem (hS _ ih) (S.smul_mem _ ih)

theorem fallingFactorial_apply_eigenvector (n : ℕ) (c : K) (f : N) (hf : T f = c • f) :
    PP T n f = (∏ e ∈ Finset.range n, (c - (e : K))) • f := by
  induction n with
  | zero => simp [PP]
  | succ n ih =>
    rw [fallingFactorial_succ, ih, map_smul, hf, Finset.prod_range_succ, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring

theorem fallingFactorial_eq_zero_of_le {n m : ℕ} (h : n ≤ m) (f : N) (hf : PP T n f = 0) : PP T m f = 0 := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => rw [fallingFactorial_succ, ih, map_zero, smul_zero, sub_zero]

theorem fallingFactorial_eq_zero_of_sq_eq_zero (n : ℕ) (f : N) (hf : f ∈ IntegerEigenvectorSpan T Set.univ) (h : PP T n (PP T n f) = 0) : PP T n f = 0 := by
  classical
  have h1 : f ∈ ⨆ c : K, T.eigenspace c := by
    refine Submodule.span_le.2 ?_ hf
    rintro g ⟨-, k, hk⟩
    exact Submodule.mem_iSup_of_mem (k : K) (Module.End.mem_eigenspace_iff.2 hk)
  obtain ⟨s, hs, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  have he : ∀ c, PP T n (s c) = (∏ e ∈ Finset.range n, (c - (e : K))) • s c := fun c =>
    fallingFactorial_apply_eigenvector T n c _ (Module.End.mem_eigenspace_iff.1 (hs c))
  set P : K → K := fun c => ∏ e ∈ Finset.range n, (c - (e : K)) with hP
  have e1 : PP T n (s.sum fun _ x => x) = ∑ c ∈ s.support, P c • s c := by
    rw [Finsupp.sum, map_sum]; exact Finset.sum_congr rfl fun c _ => he c
  have e2 : ∑ c ∈ s.support, (P c * P c) • s c = 0 := by
    rw [← h, e1, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, he, smul_smul]
  have hind := T.eigenspaces_iSupIndep
  have hz : ∀ c ∈ s.support, (P c * P c) • s c = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind s.support (fun c => (P c * P c) • s c)
      (fun c _ => Submodule.smul_mem _ _ (hs c)) e2
  rw [e1]
  refine Finset.sum_eq_zero fun c hc => ?_
  rcases smul_eq_zero.1 (hz c hc) with h0 | h0
  · rw [mul_self_eq_zero.1 h0, zero_smul]
  · rw [h0, smul_zero]

theorem mem_integerEigenvectorSpan_of_fallingFactorial_eq_zero [CharZero K] (S : Submodule K N) (hS : ∀ f ∈ S, T f ∈ S) (n : ℕ) :
    ∀ f ∈ S, PP T n f = 0 → f ∈ IntegerEigenvectorSpan T (S : Set N) := by
  induction n with
  | zero => intro f _ h; have : f = 0 := h; rw [this]; exact Submodule.zero_mem _
  | succ n ih =>
    intro f hf h
    set c : K := ∏ e ∈ Finset.range n, ((n : K) - (e : K)) with hc
    have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun e he => sub_ne_zero.2 fun h0 =>
      (Finset.mem_range.1 he).ne' (Nat.cast_injective h0)
    have hg : T (PP T n f) = (n : K) • PP T n f := by rw [fallingFactorial_succ] at h; exact sub_eq_zero.1 h
    have hgS := fallingFactorial_mem T S hS n f hf
    have h2 : f - c⁻¹ • PP T n f ∈ IntegerEigenvectorSpan T (S : Set N) := by
      refine ih _ (S.sub_mem hf (S.smul_mem _ hgS)) ?_
      have h3 : ∀ m : ℕ, ∃ u ∈ S, PP T m f - (∏ e ∈ Finset.range m, ((n : K) - (e : K))) • f =
          T u - (n : K) • u ∧ PP T n (T u - (n : K) • u) = 0 := by
        intro m
        induction m with
        | zero => exact ⟨0, S.zero_mem, by simp [PP], by simp⟩
        | succ m ihm =>
          obtain ⟨u, hu, e, e0⟩ := ihm
          refine ⟨T u - (m : K) • u + (∏ e ∈ Finset.range m, ((n : K) - (e : K))) • f,
            S.add_mem (S.sub_mem (hS _ hu) (S.smul_mem _ hu)) (S.smul_mem _ hf), ?_, ?_⟩
          · rw [fallingFactorial_succ, eq_add_of_sub_eq e, Finset.prod_range_succ]
            simp only [map_add, map_sub, map_smul]
            module
          · have a1 : PP T n (T f - (n : K) • f) = 0 := by rw [← fallingFactorial_succ_right]; exact h
            have a2 : PP T n (T (T u - (n : K) • u)) = 0 := by rw [fallingFactorial_comm, e0, map_zero]
            have : T (T u - (m : K) • u + (∏ e ∈ Finset.range m, ((n : K) - (e : K))) • f) -
                (n : K) • (T u - (m : K) • u + (∏ e ∈ Finset.range m, ((n : K) - (e : K))) • f) =
                T (T u - (n : K) • u) - (m : K) • (T u - (n : K) • u) +
                  (∏ e ∈ Finset.range m, ((n : K) - (e : K))) • (T f - (n : K) • f) := by
              simp only [map_add, map_sub, map_smul]
              module
            rw [this, map_add, map_sub, map_smul, map_smul, a1, a2, e0]; simp
      obtain ⟨u, -, e, e0⟩ := h3 n
      have : f - c⁻¹ • PP T n f = (-c⁻¹) • (T u - (n : K) • u) := by
        rw [← e, ← hc, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc0]; module
      rw [this, map_smul, e0, smul_zero]
    have h4 : PP T n f ∈ IntegerEigenvectorSpan T (S : Set N) := Submodule.subset_span ⟨hgS, n, by simpa using hg⟩
    have := Submodule.add_mem _ h2 (Submodule.smul_mem _ c⁻¹ h4)
    simpa using this
end

theorem semisimpleFallingFactorialCriterion_holds : SemisimpleFallingFactorialCriterion := fun _ _ _ _ _ _ T n =>
  ⟨fallingFactorial_eq_zero_of_sq_eq_zero T n, fun S hS h f hf => mem_integerEigenvectorSpan_of_fallingFactorial_eq_zero T S hS n f hf (h f hf)⟩
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
