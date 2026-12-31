import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.S
theorem is_rel {p : ℕ} [Fact p.Prime] {A : Type} [Field A] (e e' : A →+* PadicAlgCl p) (h : ∀ x, ‖e x‖ ≤ 1 → ‖e' x‖ ≤ 1) (s : Finset A) (a : A → ℚ_[p])
    (z : ∑ y ∈ s, a y • e y = 0) : ∑ y ∈ s, a y • e' y = 0 := by
  by_contra n
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖∑ y ∈ s, a y • e' y‖⁻¹
  have k : ∀ (f : A →+* PadicAlgCl p) (q : A → ℚ), ∑ y ∈ s, (q y : ℚ_[p]) • f y = f (∑ y ∈ s, q y * y) := fun f q => by
    simp only [map_sum, map_mul, map_ratCast, Algebra.smul_def]
  obtain ⟨q, q1, q2⟩ := (DenseRange.piMap fun _ : A => Padic.denseRange_ratCast p).exists_mem_open (s := {b | ‖∑ y ∈ s, b y • e y‖ < 1} ∩ {b | 1 < ‖∑ y ∈ s, b y • e' y‖})
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))) ⟨c • a, by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, z, smul_zero, norm_zero, norm_smul]
      exact ⟨one_pos, (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 n)).1 hc⟩⟩
  exact ((congrArg norm (k e' q)).trans_le (h _ ((congrArg norm (k e q)).symm.trans_lt q1).le)).not_gt q2
theorem is_holds : IS := by
  intro p _ A _ e e' h
  let f := MonoidAlgebra.lift ℚ_[p] (PadicAlgCl p) A e.toMonoidHom
  let f' := MonoidAlgebra.lift ℚ_[p] (PadicAlgCl p) A e'.toMonoidHom
  let K := f.range.toIntermediateField fun x m => f.range.inv_mem_of_algebraic (x := ⟨x, m⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let u : MonoidAlgebra ℚ_[p] A →ₐ[ℚ_[p]] K := f.rangeRestrict
  have us : Function.Surjective u := f.rangeRestrict_surjective
  have H : RingHom.ker u.toRingHom ≤ RingHom.ker f'.toRingHom := fun z m =>
    (MonoidAlgebra.lift_apply _ z).trans (is_rel e e' h _ _ ((MonoidAlgebra.lift_apply _ z).symm.trans (congrArg Subtype.val m)))
  let g := (u.liftOfSurjective us f' H).liftNormal (PadicAlgCl p)
  refine ⟨.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), fun x => ?_⟩
  have := (u.liftOfSurjective us f' H).liftNormal_commutes (PadicAlgCl p) (u (.of _ _ x))
  rw [AlgHom.liftOfSurjective_apply] at this
  exact (congrArg g (MonoidAlgebra.lift_of _ x).symm).trans (this.trans (MonoidAlgebra.lift_of _ x))
end ProPGrothendieck.GrothendieckReductions.S
