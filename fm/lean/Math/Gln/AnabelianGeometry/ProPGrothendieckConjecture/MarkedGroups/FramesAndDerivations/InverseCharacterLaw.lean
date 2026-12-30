import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomomorphismAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part04

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom extendedHom_map_one isZeroExtendedHom_pow ho_conj_eq_of_mem)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (N : FrameMarks X)
theorem hom_conj_mark_eq_inv_character_mul {O : Subgroup X.Q} (o : IsOpenStableSubgroup₂ O) {f : X.Q → ℚ_[p]} (h : IsZeroExtendedHom O f) (c) (s : ℤ_[p]) (q : X.Q) (m : N.v c (.ofAdd s) ∈ O) :
    ∀ᶠ g in nhds (1 : X.E), f (X.κ g⁻¹ (q * N.v c (.ofAdd s) * q⁻¹)) = ((X.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) * f (q * N.v c (.ofAdd s) * q⁻¹) := by
  have n := normal_of_stable_of_isFibreMap N.fu o
  have := Subgroup.quotient_finite_of_isOpen O o.1
  have l : ∀ t (u : ℤ_[p]), f (t * N.v c (.ofAdd (u * s)) * t⁻¹) = (u : ℚ_[p]) * f (t * N.v c (.ofAdd s) * t⁻¹) := fun t u =>
    PadicInt.denseRange_natCast.induction_on u (isClosed_eq (h.1.comp ((continuous_const.mul
      ((N.con c).comp (f := fun u : ℤ_[p] => Multiplicative.ofAdd (u * s)) (by fun_prop))).mul continuous_const))
      (continuous_subtype_val.mul continuous_const)) fun k => by
        rw [PadicInt.coe_natCast, ← nsmul_eq_mul, ← nsmul_eq_mul, ← isZeroExtendedHom_pow h (n.conj_mem _ m t), conj_pow, ofAdd_nsmul, map_pow]
  set x := N.v c (.ofAdd s)
  let S := Set.range fun t : X.Q ⧸ O => f (t.out * x * t.out⁻¹)
  have hS : ∀ t, f (t * x * t⁻¹) ∈ S := fun t => ⟨t, by
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul O t
    rw [← ho_conj_eq_of_mem h (n.conj_mem _ r.2 t) (t * x * t⁻¹)]
    beta_reduce
    rw [hr]; congr 1; group⟩
  have c1 : Continuous fun g : X.E => ((X.χ g : ℤ_[p]) : ℚ_[p]) * f (X.κ g⁻¹ (q * x * q⁻¹)) :=
    ((continuous_characterMatrixRep X.con.2.1).matrix_elem () ()).mul (h.1.comp (X.con.2.2.comp (continuous_inv.prodMk continuous_const)))
  have op : IsOpen (S \ {f (q * x * q⁻¹)})ᶜ := ((Set.finite_range _).subset Set.sdiff_subset).isClosed.isOpen_compl
  filter_upwards [c1.continuousAt.eventually_mem (x := 1) (op.mem_nhds (by simp))] with g u
  obtain ⟨r, hr⟩ := N.sm g⁻¹
  obtain ⟨τ, -, hτ⟩ := hr c
  have e : f (X.κ g⁻¹ (q * x * q⁻¹)) = ((X.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) * f ((X.κ g⁻¹ q * (r * τ)) * x * (X.κ g⁻¹ q * (r * τ))⁻¹) := by
    rw [← l, map_mul, map_mul, hτ, map_inv (X.κ g⁻¹), MonoidHom.inv_apply, ← map_inv X.χ]
    congr 1; group
  have i : ((X.χ g : ℤ_[p]) : ℚ_[p]) * ((X.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel]; rfl
  rw [e, ← mul_assoc, i, one_mul] at u
  rw [e, show f _ = f (q * x * q⁻¹) from by_contra fun v => u ⟨hS _, v⟩]
theorem inverseCharacterLaw_CW_holds : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MarksHaveWeightOne := by
  intro p _ X N Θ T O F c s q nt op o h
  obtain ⟨d, ρ, φ, tf, hm⟩ := exists_homomorphismBasis_transformsBy unipotentFunctions_PB_holds o
  obtain ⟨x, rfl⟩ := (exists_comb_iff_extendedHom hm F).2 h
  rw [op _ ρ φ tf]
  by_cases m : N.v c s ∈ O
  · have := tensorDerivation_intertwine nt tf.1 (continuous_characterMatrixRep_inv X.con.2.1) (of fun _ i => φ i (q * N.v c s * q⁻¹))
      ((eventually_all.2 fun i => hom_conj_mark_eq_inv_character_mul N o (extendedHom_of_isHomomorphismBasis hm i) c s.toAdd q m).mono fun g u => Matrix.ext fun _ i => by
        have := (u i).symm.trans ((tf.2 i).2 g _)
        simpa [mul_apply, characterMatrixRep, mul_comm] using this.symm)
    have := congrFun (congrArg (· *ᵥ x) this) ()
    rw [← mulVec_mulVec, ← mulVec_mulVec] at this
    generalize Θ _ ρ *ᵥ x = y at this ⊢
    simpa [cb, (tensorDerivation_characterMatrixRep nt X.con.2.1).2, mulVec, dotProduct, Algebra.smul_def] using this
  · have z : q * N.v c s * q⁻¹ ∉ O := fun a => m (by simpa [mul_assoc] using (normal_of_stable_of_isFibreMap N.fu o).conj_mem' _ a q)
    rw [h.2.1 _ z, ((exists_comb_iff_extendedHom hm _).1 ⟨_, rfl⟩).2.1 _ z, neg_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
