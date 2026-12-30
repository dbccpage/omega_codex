import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem frame_line {K : Type} [Field K] {R : ℕ} (Φ : MvPolynomial (Fin R) K) (z a : Fin R → K) (t : K) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (z i) + Polynomial.C (a i) * Polynomial.X) Φ) =
      MvPolynomial.eval (fun i => z i + t * a i) Φ := by
  rw [MvPolynomial.polynomial_eval_eval₂]
  show _ = MvPolynomial.eval₂ (RingHom.id K) _ Φ
  congr 1
  · ext c; show Polynomial.eval t (Polynomial.C c) = c; exact Polynomial.eval_C
  · funext i
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]; ring

theorem frame_zero_of_span {K : Type} [Field K] [CharZero K] {R : ℕ} (A : AddSubmonoid (Fin R → K))
    (hA : Submodule.span K (A : Set (Fin R → K)) = ⊤) (Φ : MvPolynomial (Fin R) K)
    (h : ∀ a ∈ A, MvPolynomial.eval a Φ = 0) : Φ = 0 := by
  have : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have key : ∀ s ∈ Submodule.span K (A : Set (Fin R → K)), ∀ c : K, ∀ z : Fin R → K,
      (∀ a ∈ A, MvPolynomial.eval (z + a) Φ = 0) → ∀ a ∈ A, MvPolynomial.eval (z + c • s + a) Φ = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      intro c z hz a ha
      have hP : MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C ((z + a) i) + Polynomial.C (s i) * Polynomial.X) Φ = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : K)) Nat.cast_injective
        intro n
        simp only [Polynomial.IsRoot, frame_line]
        show (MvPolynomial.eval fun i => (z + a) i + (n : K) * s i) Φ = 0
        have := hz (a + n • s) (A.add_mem ha (AddSubmonoid.nsmul_mem A hs n))
        convert this using 3
        funext i; simp [nsmul_eq_mul]; ring
      have := congrArg (Polynomial.eval c) hP
      rw [frame_line] at this
      simp only [Polynomial.eval_zero] at this
      convert this using 3; funext i; simp; ring
    | zero => intro c z hz a ha; simpa using hz a ha
    | add s t _ _ hs ht =>
      intro c z hz a ha
      have h2 := ht c (z + c • s) (hs c z hz) a ha
      convert h2 using 2; simp only [smul_add]; abel
    | smul d s _ hs =>
      intro c z hz a ha
      have := hs (c * d) z hz a ha
      convert this using 2; simp [smul_smul]
  apply MvPolynomial.funext
  intro z
  have := key z (by rw [hA]; trivial) 1 0 (fun a ha => by simpa using h a ha) 0 A.zero_mem
  simpa using this

theorem frame_span_vals {K V : Type} [Field K] {R : ℕ} (x : Fin R → V → K)
    (hx : LinearIndependent K x) :
    Submodule.span K (Set.range fun (v : V) (i : Fin R) => x i v) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have hsum : ∑ i, f (fun j => if i = j then 1 else 0) • x i = 0 := by
    funext v
    have := hf (Submodule.subset_span ⟨v, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [Finset.sum_apply, mul_comm] using this
  have hc := Fintype.linearIndependent_iff.mp hx _ hsum
  exact LinearMap.ext fun z => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [hc]
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
