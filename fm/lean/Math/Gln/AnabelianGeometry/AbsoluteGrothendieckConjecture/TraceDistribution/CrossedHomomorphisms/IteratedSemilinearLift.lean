import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LiftConstantModulo

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Alg
variable {h n r : ℕ}

theorem s2_sig_symm_sig (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (x : levelGroupRing p h n) :
    groupRingTwist₂ p A.symm (groupRingTwist₂ p A x) = x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_sig_single, s2_sig_single, AddEquiv.symm_apply_apply]
  | add x y hx hy =>
    rw [← s2_sigR_apply p A, map_add, s2_sigR_apply, s2_sigR_apply, ← s2_sigR_apply p A.symm,
      map_add, s2_sigR_apply, s2_sigR_apply, hx, hy]
  | smul c x hx =>
    rw [s2_sig_smul, s2_sig_smul, hx]

theorem s2_sig_iter_single (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (k : ℕ) (q : levelQuotientGroup₂ p h n) (c : ℤ_[p]) :
    (groupRingTwist₂ p B)^[k] (AddMonoidAlgebra.single q c) = AddMonoidAlgebra.single ((⇑B)^[k] q) c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, s2_sig_single, Function.iterate_succ_apply']

theorem s2_sig_iter_add (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (k : ℕ) (x y : levelGroupRing p h n) :
    (groupRingTwist₂ p B)^[k] (x + y) = (groupRingTwist₂ p B)^[k] x + (groupRingTwist₂ p B)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← s2_sigR_apply, map_add, s2_sigR_apply,
      s2_sigR_apply, Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem s2_sig_iter_smul (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (k : ℕ) (c : ℤ_[p]) (x : levelGroupRing p h n) :
    (groupRingTwist₂ p B)^[k] (c • x) = c • (groupRingTwist₂ p B)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, s2_sig_smul, Function.iterate_succ_apply']

theorem s2_sig_iter_id (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (K : ℕ) (hK : ∀ q, (⇑B)^[K] q = q)
    (x : levelGroupRing p h n) : (groupRingTwist₂ p B)^[K] x = x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_sig_iter_single, hK]
  | add x y hx hy =>
    rw [s2_sig_iter_add, hx, hy]
  | smul c x hx =>
    rw [s2_sig_iter_smul, hx]

theorem s2_sig_sum (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) {ι : Type} (s : Finset ι)
    (f : ι → levelGroupRing p h n) : groupRingTwist₂ p B (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingTwist₂ p B (f i) :=
  map_sum (groupRingMapDomainRingHom p B) f s

theorem s2_sig_mul (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (x y : levelGroupRing p h n) :
    groupRingTwist₂ p B (x * y) = groupRingTwist₂ p B x * groupRingTwist₂ p B y :=
  map_mul (groupRingMapDomainRingHom p B) x y

theorem s2_lift_one (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n)
    (U : Fin r → Fin r → levelGroupRing p h n) (ρ : Fin r → levelGroupRing p h n) (E0 : ℤ_[p])
    (hU : ∀ j, ∑ i, groupRingTwist₂ p A (ρ i) * U i j = E0 • ρ j) (v : Fin r → levelGroupRing p h n) :
    groupRingDot₂ p ρ (semilinearLift p A U v) = E0 • groupRingTwist₂ p A.symm (groupRingDot₂ p ρ v) := by
  have e1 : groupRingDot₂ p ρ (semilinearLift p A U v) =
      groupRingTwist₂ p A.symm (∑ i, groupRingTwist₂ p A (ρ i) * ∑ j, U i j * v j) := by
    simp only [groupRingDot₂, semilinearLift, s2_sig_sum, s2_sig_mul, s2_sig_symm_sig]
  have e2 : ∑ i, groupRingTwist₂ p A (ρ i) * ∑ j, U i j * v j = ∑ j, E0 • (ρ j * v j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_mul_assoc, ← hU j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2, ← Finset.smul_sum, s2_sig_smul]
  rfl

theorem s2_lift_iter (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n)
    (U : Fin r → Fin r → levelGroupRing p h n) (ρ : Fin r → levelGroupRing p h n) (E0 : ℤ_[p])
    (hU : ∀ j, ∑ i, groupRingTwist₂ p A (ρ i) * U i j = E0 • ρ j) (K : ℕ) (hK : ∀ q, (⇑A)^[K] q = q)
    (v : Fin r → levelGroupRing p h n) :
    groupRingDot₂ p ρ ((semilinearLift p A U)^[K] v) = E0 ^ K • groupRingDot₂ p ρ v := by
  have hk : ∀ k, groupRingDot₂ p ρ ((semilinearLift p A U)^[k] v) =
      E0 ^ k • (groupRingTwist₂ p A.symm)^[k] (groupRingDot₂ p ρ v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', s2_lift_one p A U ρ E0 hU, ih, s2_sig_smul,
        Function.iterate_succ_apply', smul_smul, pow_succ, mul_comm E0]
  have hK' : ∀ q, (⇑A.symm)^[K] q = q := by
    intro q
    have e := (Function.LeftInverse.iterate (f := ⇑A) (g := ⇑A.symm)
      (fun x => A.symm_apply_apply x) K) q
    rwa [hK q] at e
  rw [hk K, s2_sig_iter_id p A.symm K hK']

end Alg

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
