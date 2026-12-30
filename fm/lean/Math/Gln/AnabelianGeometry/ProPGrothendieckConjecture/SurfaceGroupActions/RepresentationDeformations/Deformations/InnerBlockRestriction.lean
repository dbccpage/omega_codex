import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.PartialCoefficientProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.ScalarModuloMaximalIdeal

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries M
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem continuous_of_isIntegralResiduallyTrivial {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) : Continuous ρ := continuous_pi fun k => continuous_pi fun l => continuous_pi fun I => (f k l I).1
theorem exists_evaluation_at_extra_variable (ek : PowerSeriesEvaluationSubalgebra) [Finite σ] {u : ℂ_[p]} (h : ∀ i, ‖Sum.elim (0 : σ → _) (fun _ : Unit => u) i‖ < 1) : ∃ e : s3O p (σ ⊕ Unit) →+* ℂ_[p],
    (∀ f, HasSum (fun I : σ ⊕ Unit →₀ ℕ => f.1 I * I.prod fun i m => Sum.elim (0 : σ → _) (fun _ : Unit => u) i ^ m) (e f)) ∧ (∀ f h, f.1 = rename Sum.inl h → e f = constantCoeff h) ∧
    e ⟨_, s3_X (.inr ())⟩ = u := by
  classical
  obtain ⟨A, e, a, b⟩ := ek.1 p (σ ⊕ Unit)
  have le : s3O p (σ ⊕ Unit) ≤ A.toSubring := fun f c => (a f).2 fun r r1 r0 => ⟨1, fun I => (c I).trans (by
    rw [one_mul]; exact one_le_pow₀ ((one_le_inv₀ r0).2 r1.le))⟩
  have c := fun f => ((b _ h).1 (Subring.inclusion le f)).1
  refine ⟨(e _).toRingHom.comp (Subring.inclusion le), c, fun f g w => ((c f).unique (hasSum_single 0 fun I o => ?_)).trans ?_,
    ((c _).unique (hasSum_single (.single (.inr ()) 1) fun I o => mul_eq_zero_of_left ((coeff_X _ _).trans (if_neg o)) _)).trans ?_⟩
  · by_contra v
    obtain ⟨J, rfl⟩ := not_not.1 fun t => left_ne_zero_of_mul v ((congrFun w I).trans (coeff_rename_eq_zero _ g t))
    obtain ⟨i, t⟩ := Finsupp.support_nonempty_iff.2 o
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support t)
    exact right_ne_zero_of_mul v (Finset.prod_eq_zero t (zero_pow (Finsupp.mem_support_iff.1 t)))
  · rw [← constantCoeff_rename (f := (.inl : _ → σ ⊕ Unit)), ← w]; exact mul_one _
  · exact (congrArg (· * _) (coeff_index_single_self_X _)).trans (by simp)
theorem exists_conjugate_family_with_generators (rp : FamiliesDerivationsFromGenerators) {ρ : X.Q →* Matrix n n (PS p Empty)} (f : IsIntegralResiduallyTrivial ρ) {d : n → ℂ_[p]} (d0 : ∀ k, d k ≠ 0) {Y : X.I → Matrix n n ℂ_[p]} (y : ∀ i k l, ‖Y i k l‖ < 1)
    (h : ∀ i k l, d k * ρ (X.z i) k l 0 = (1 + Y i) k l * d l) : ∃ ρ', IsIntegralResiduallyTrivial ρ' ∧ AreConjugateRepresentations ρ ρ' ∧ ∀ i k l, (ρ' (X.z i) - 1) k l 0 = Y i k l := by
  obtain ⟨P, e⟩ : IsUnit (diagonal fun k => (C (d k) : PS p Empty)) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (d0 k).isUnit.map C)
  let u : X.Q →* GL n (PS p Empty) := (MulAut.conj P).toMonoidHom.comp ρ.toHomUnits
  have u1 : ∀ q, (u q).1 = P.1 * ρ q * P⁻¹.1 := fun _ => rfl
  have ue : ∀ i, Sum.elim (u ∘ X.a) (u ∘ X.b) i = u (X.z i) := by rintro (_ | _) <;> rfl
  have k0 : ∀ i k l, constantCoeff ((u (X.z i)).1 k l) = (1 + Y i) k l := fun i k l => mul_right_cancel₀ (d0 l) (by
    have := congrFun₂ ((Units.eq_mul_inv_iff_mul_eq P).1 (u1 (X.z i))) k l
    rw [e, mul_diagonal, diagonal_mul] at this
    refine .trans (b := d k * constantCoeff (ρ (X.z i) k l)) ?_ (h i k l)
    simpa using congrArg constantCoeff this)
  have k1 : ∀ i k l, constantCoeff (((u (X.z i)).1 - 1) k l) = Y i k l := fun i k l => by
    simp [k0, one_apply, apply_ite constantCoeff]
  obtain ⟨ρ', ⟨f', v⟩, -⟩ := rp.1 p X Empty n (u ∘ X.a) (u ∘ X.b) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]) fun i k l I => by
    obtain rfl : I = 0 := Subsingleton.elim _ _
    rw [ue]
    refine ⟨(congrArg _ (k0 i k l)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (y i k l).le)), (congrArg _ (k1 i k l)).trans_lt (y i k l)⟩
    rw [one_apply]; split_ifs <;> simp
  refine ⟨ρ', f', ⟨P⁻¹, intertwine_of_intertwine_generators _ _ (continuous_of_isIntegralResiduallyTrivial f) (continuous_of_isIntegralResiduallyTrivial f') _ fun i => ?_⟩, fun i k l => by rw [v, ue]; exact k1 i k l⟩
  rw [v, ue, u1]
  simp [mul_assoc]
theorem isInnerUpToScalar_block_restriction [Finite σ] {τ : Type} [Finite τ] {ρ : X.Q →* Matrix (n ⊕ m) (n ⊕ m) (PS p (σ ⊕ τ))} {si : X.Q →* Matrix n n (PS p σ)}
    (h1 : ∀ q k l, ρ q (.inl k) (.inl l) = rename Sum.inl (si q k l)) (h2 : ∀ q k l, ρ q (.inr k) (.inl l) = 0) {y c} (h3 : ∀ k l, ρ y (.inr k) (.inr l) = diagonal c k l)
    (h4 : ∀ j, ((si y).map (rename Sum.inl) - scalar n (c j)).det ≠ 0) (T : X.F →ₗ[ℂ_[p]] X.F) (h : IsInnerUpToScalar ρ (cw T ρ)) : IsInnerUpToScalar si (cw T si) := by
  obtain ⟨s, Z, s0, w⟩ := h
  have a1 : ∀ f I J, (rename Sum.inl f : PS p (σ ⊕ τ)) (Finsupp.sumElim I J) = (1 : PS p τ) J * f I := fun f I J => by rw [mul_comm, ← rename_inl_mul_rename_inr_apply_sumElim, map_one, mul_one]
  have a2 : ∀ q k l, cw T ρ q (.inl k) (.inl l) = rename Sum.inl (cw T si q k l) := fun q k l => funext fun K => by
    rw [← Finsupp.comapDomain_sumElim_comapDomain K, a1]
    exact congrFun ((congrArg T (funext fun y => (congrFun (h1 y k l) _).trans (a1 _ _ _))).trans (T.map_smul _ fun y => si y k l _)) q
  have a3 : ∀ q k l, cw T ρ q (.inr k) (.inl l) = 0 := fun q k l => funext fun K =>
    congrFun ((congrArg T (funext fun y => congrFun (h2 y k l) K)).trans T.map_zero) q
  have a4 : ∀ k l, Z (.inr k) (.inl l) = 0 := fun k => congrFun (eq_zero_of_vecMul_eq_zero (h4 k) (funext fun l => by
    simpa [mul_apply, h1, h2, h3, a3, diagonal_apply, vecMul, dotProduct, mul_sub, mul_comm (c k)] using (congrFun₂ (w y) (.inr k) (.inl l)).symm))
  obtain ⟨K, o⟩ := Function.ne_iff.1 s0
  rw [← Finsupp.comapDomain_sumElim_comapDomain K] at o
  generalize K.comapDomain Sum.inr _ = J at o
  refine ⟨partialCoeff J s, of fun k l => partialCoeff J (Z (.inl k) (.inl l)), fun e => o (congrFun e _), fun q => Matrix.ext fun k l => ?_⟩
  simpa [mul_apply, h1, h2, a2, a4, partialCoeff_mul_rename_inl, mul_comm (rename Sum.inl _), mul_comm (si q _ _)] using congrArg (partialCoeff J) (congrFun₂ (w q) (.inl k) (.inl l))
end ProPGrothendieck.SurfaceGroupOuterActions.B
