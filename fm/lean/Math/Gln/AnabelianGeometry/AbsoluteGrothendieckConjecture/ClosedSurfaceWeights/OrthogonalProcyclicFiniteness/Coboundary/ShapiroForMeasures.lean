import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem locallyConstant_finset_sum_apply₂ {X ι : Type} [TopologicalSpace X] (s : Finset ι) (φ : ι → locallyConstantModP p X)
    (x : X) : (∑ i ∈ s, φ i) x = ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LocallyConstant.add_apply, ih]

theorem shapiroForMeasures_holds : coboundaryShapiroLemma p := by
  intro F _ _ _ _ _ _ C u hu V V' hle hV' hCV' f f' hf hf'
  classical
  have hinv : ∀ x ∈ V, LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) x) f = f := by
    intro x hx
    ext q
    induction q using QuotientGroup.induction_on with
    | H w =>
      show f (x • (w : F ⧸ C)) = f w
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, hf, hf]
      simp [V.mul_mem_cancel_left hx]
  refine ⟨⟨(hu.2 f).comp_continuous continuous_subtype_val, fun x hx y _ => ?_⟩, ?_⟩
  · show u (x * y) f = u x f + u y f
    rw [hu.1 x y, LinearMap.add_apply]
    congr 1
    exact congrArg (u y) (hinv x hx)
  · intro _ ϕ hϕ h
    let fib : F ⧸ V' → locallyConstantModP p (F ⧸ C) := fun q =>
      LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) (q.out)⁻¹) f'
    have exists_place_above₆ : ∀ (q : F ⧸ V') (w : F), fib q (w : F ⧸ C) = if (w : F ⧸ V') = q then 1 else 0 := by
      intro q w
      show f' ((q.out)⁻¹ • (w : F ⧸ C)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, hf']
      have e : q.out⁻¹ * w ∈ V' ↔ (w : F ⧸ V') = q := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
      simp only [e]
    have hcomap : ∀ (g : F) (q : F ⧸ V'),
        LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) (fib q) = fib (g⁻¹ • q) := by
      intro g q
      ext e
      induction e using QuotientGroup.induction_on with
      | H w =>
        show fib q (g • (w : F ⧸ C)) = fib (g⁻¹ • q) w
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, exists_place_above₆, exists_place_above₆]
        have e : ((g * w : F) : F ⧸ V') = q ↔ (w : F ⧸ V') = g⁻¹ • q := by
          rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, eq_inv_smul_iff]
        simp only [e]
    let uu : F → F ⧸ V' → ZMod p := fun g q => u g (fib q)
    have huu : isCosetCrossedMap p V' uu := ⟨fun q => hu.2 (fib q), fun g h' => by
      funext q
      simp only [uu, Pi.add_apply]
      rw [hu.1 g h', LinearMap.add_apply]
      congr 1
      exact congrArg (u h') (hcomap g q)⟩
    obtain ⟨-, hsc⟩ := shapiroTransfer_holds (p := p) F V' V hle hV' uu huu
    have hfib1 : fib ((1 : F) : F ⧸ V') = f' := by
      ext e
      induction e using QuotientGroup.induction_on with
      | H w => rw [exists_place_above₆, hf']; simp only [quotient_mk_eq_mk_one_iff_mem]
    have key := hsc ϕ (fun x => by rw [hϕ x]; simp only [uu, hfib1]) h
    rw [← key]
    have : Finite (F ⧸ V') := V'.quotient_finite_of_isOpen hV'
    let _ : Fintype (F ⧸ V') := Fintype.ofFinite _
    rw [cosetPushforward_eq_sum_fiber]
    have hsum : f = ∑ q' : F ⧸ V',
        if Subgroup.quotientMapOfLE hle q' = ((1 : F) : F ⧸ V) then fib q' else 0 := by
      ext e
      induction e using QuotientGroup.induction_on with
      | H w =>
        rw [locallyConstant_finset_sum_apply₂, Finset.sum_eq_single ((w : F ⧸ V'))]
        · simp only [hf, Subgroup.quotientMapOfLE_apply_mk, quotient_mk_eq_mk_one_iff_mem]
          split_ifs with h1 <;> simp [exists_place_above₆]
        · intro q' _ hq'
          split_ifs
          · rw [exists_place_above₆, if_neg (Ne.symm hq')]
          · rfl
        · intro h'; exact absurd (Finset.mem_univ _) h'
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    split_ifs <;> simp [uu]

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
