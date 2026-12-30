import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem linearIndependent_of_algebraicIndependent_succ {k k' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] {n : ℕ} (θ : Fin (n + 1) → k')
    (h0 : θ 0 = 1) (hθ : AlgebraicIndependent k (fun i : Fin n => θ i.succ)) : LinearIndependent k θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set P : MvPolynomial (Fin n) k :=
    MvPolynomial.C (g 0) + ∑ j : Fin n, MvPolynomial.C (g j.succ) * MvPolynomial.X j with hPdef
  have hP : MvPolynomial.aeval (fun i : Fin n => θ i.succ) P = 0 := by
    rw [Fin.sum_univ_succ, h0] at hg
    rw [← hg, hPdef]
    simp [Algebra.smul_def, mul_comm]
  have hP0 : P = 0 := hθ (by rw [hP, map_zero])
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := congrArg (MvPolynomial.coeff 0) hP0
    simp only [hPdef, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_C_mul,
      CompatibilityTheory.MvPolynomial.coeff_X, CompatibilityTheory.MvPolynomial.coeff_C, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    simpa [Finsupp.single_ne_zero] using this
  · have := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) hP0
    simp only [hPdef, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_C_mul,
      CompatibilityTheory.MvPolynomial.coeff_X, CompatibilityTheory.MvPolynomial.coeff_C, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    simpa [Finsupp.single_left_inj, eq_comm (a := (0 : Fin n →₀ ℕ)), Finset.sum_ite_eq'] using this

theorem algebraicIndependent_exchange_key {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (K : IntermediateField k k') {c : k'}
    (hcK : c ∈ K) (hK : ∀ y ∈ K, IsAlgebraic (IntermediateField.adjoin k {c}) y) {ι : Type*}
    (T : ι → k') (a : k') (hind : AlgebraicIndependent k (fun o : Option ι => o.elim a T))
    (ha : a ∈ IntermediateField.adjoin K (Set.range T)) : AlgebraicIndependent K T := by
  obtain ⟨hT, htr⟩ := AlgebraicIndependent.option_iff.1 hind
  have hc : Transcendental (Algebra.adjoin k (Set.range T)) c := by
    intro hcal
    rw [← IntermediateField.isAlgebraic_adjoin_iff] at hcal
    apply htr
    rw [← IntermediateField.isAlgebraic_adjoin_iff]
    set E0 := IntermediateField.adjoin k (Set.range T)
    let C := algebraicClosure E0 k'
    let C' := C.restrictScalars k
    have hmem : ∀ x : k', IsAlgebraic C'.toSubalgebra x → x ∈ C' := by
      intro x hx
      have hx' : IsIntegral C x := hx.isIntegral
      exact isIntegral_trans x hx'
    have hE0 : E0 ≤ C' := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E0))
    have hcC : c ∈ C' := mem_algebraicClosure_iff.2 hcal
    have hkc : IntermediateField.adjoin k {c} ≤ C' :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hcC)
    have hKC : K ≤ C' := fun y hy =>
      hmem y (IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin k {c}).toSubalgebra)
        hkc (hK y hy))
    have hKT : (IntermediateField.adjoin K (Set.range T)).restrictScalars k ≤ C' := by
      rw [IntermediateField.restrictScalars_adjoin]
      exact IntermediateField.adjoin_le_iff.2
        (Set.union_subset hKC (fun x hx => hE0 (IntermediateField.subset_adjoin k _ hx)))
    exact mem_algebraicClosure_iff.1 (hKT ha)
  have hcT : AlgebraicIndependent k (fun o : Option ι => o.elim c T) :=
    AlgebraicIndependent.option_iff.2 ⟨hT, hc⟩
  have hs : AlgebraicIndependent k (Sum.elim T (fun _ : Unit => c)) := by
    have := hcT.comp (Sum.elim some (fun _ : Unit => (none : Option ι))) (by
      rintro (x | x) (y | y) h <;> simp_all <;> exact Subsingleton.elim _ _)
    convert this using 1
    funext z; rcases z with z | z <;> rfl
  have hA : AlgebraicIndependent (Algebra.adjoin k {c}) T := by
    have := (AlgebraicIndependent.sumElim_iff.1 hs).2
    rwa [Set.range_const] at this
  rw [← IntermediateField.algebraicIndependent_adjoin_iff] at hA
  set A := IntermediateField.adjoin k {c}
  have hle : A ≤ K := IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hcK)
  let _ : Algebra A K := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower A K k' := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic A K := ⟨fun y => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A K k') Subtype.val_injective]
    exact hK y y.2⟩
  exact hA.extendScalars K

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
