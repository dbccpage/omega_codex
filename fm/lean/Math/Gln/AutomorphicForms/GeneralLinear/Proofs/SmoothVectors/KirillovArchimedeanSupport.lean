import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.KirillovArchimedeanPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {l n : ℕ}
  (X : Dat k k')

def J (h : l ≤ n) : GL (Fin l) (EE k) →* GL (Fin n) (EE k') := (up h).comp (GeneralLinearGroup.map X.ιE.toRingHom)
omit [AdeleTopologyProperties k] [AdeleTopologyProperties k'] in
theorem jJ (hc : St_cmp) (hm : St_mat) (h : l ≤ n) (g) : X.j h (jE g) = jE (J X h g) := (hc k' n).ext _ _ (by
    rw [((hc k' n).jE _).1]
    refine (((hm _ n).map _ pinf).2.1 l h _).trans (congrArg (up h) ?_)
    conv_rhs => rw [← ((hc k l).jE g).1]
    exact Units.ext (Matrix.ext fun a b => X.inf _)) fun w => by
  rw [((hc k' n).jE _).2]
  refine (((hm _ n).map _ (pv w)).2.1 l h _).trans ?_
  rw [← map_one (up h), ← map_one (GeneralLinearGroup.map (X.loc w _ rfl)), ← ((hc k l).jE g).2]
  exact congrArg (up h) (Units.ext (Matrix.ext fun a b => X.fin w _ rfl _))
def Loc (φ : AdelicBoundedContinuous k' n) (ε : ℝ) (F : GL (Fin l) (EE k) → G k' n → ℂ) : Prop := (∀ y, glInfiniteComponent y = 1 → F 1 y = co X.c 0 φ y) ∧
  ∀ g, (∀ y, glInfiniteComponent y = 1 → F g y = 0) ∨ ∃ u σ, ∃ r : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ g = u * σ ∧ 0 ≤ r ∧
    ∀ y, glInfiniteComponent y = 1 → F σ y = r * co X.c 0 φ y

theorem stepB (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (h : l < n)
    (V : Submodule ℂ (AdelicBoundedContinuous k' n)) (cl : IsClosed (V : Set (AdelicBoundedContinuous k' n))) (iv : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V) {w} (hw : w ∈ V)
    (s : IsSmoothVector₃ w) {b : (Fin l → EE k) → ℂ} {τ} (B : SmoothVectorOrbitMap.Bump b τ) : ∃ w' ∈ V, IsSmoothVector₃ w' ∧ ∀ p < l, ∀ g y, glInfiniteComponent y = 1 →
      co X.c p w' (jE (J X h.le g) * y) = co X.c p (b (lastRow₄ g) • orb w (τ (lastRow₄ g))) (jE (J X h.le g) * y) := by
  let θ := mixedEmbedding k' X.θ
  let L : (Fin l → EE k) →ₗ[ℝ] Matrix (Fin n) (Fin n) (EE k') :=
    { toFun := fun u => blk (i := l) fun p => if p.1.2.val = l then θ * X.ιE (u ⟨p.1.1, p.2.1⟩) else 0
      map_add' := fun u u' => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp [mul_add]
      map_smul' := fun r u => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp }
  obtain ⟨Lc, K, K0, hK⟩ := lin L
  have o0 := norm_nonneg (1 : Matrix (Fin n) (Fin n) (EE k'))
  obtain ⟨w', a1, a2⟩ := SmoothVectorOrbitMap.ki' (K := 1 + 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k'))‖ + 2 * K)
    (c := fun u => RankinSelbergDefinitions.col l fun i => θ * X.ιE (u i))
    (LinearMap.mk₂ ℝ (fun u x : Fin l → EE k => Algebra.trace ℝ (EE k) (u ⬝ᵥ x)) (fun _ _ _ => by rw [add_dotProduct, map_add])
      (fun _ _ _ => by rw [smul_dotProduct, map_smul]) (fun _ _ _ => by rw [dotProduct_add, map_add])
      fun _ _ _ => by rw [dotProduct_smul, map_smul])
    (.ofSeparatingLeft fun u e => funext fun i => eq_zero_of_trace_mul_eq_zero₄ fun y => by simpa using e (Pi.single i y)) translateDifference_auxiliary_condition
    (Units.continuous_iff.2 ⟨continuous_const.add (Lc 0).continuous, continuous_const.sub (Lc 0).continuous⟩) (by linarith) (fun u => by
      show 1 + ‖1 + L u‖ + ‖1 - L u‖ ≤ _
      nlinarith [norm_add_le 1 (L u), norm_sub_le 1 (L u), hK u, norm_nonneg u]) B (smooth_iff_orbit_smooth.1 s)
  obtain ⟨a2, a3⟩ := a2 V cl (fun g v hv => (iv v hv).2 g) hw
  refine ⟨w', a2, smooth_iff_orbit_smooth.2 a1, fun p hp' g y hy => ?_⟩
  obtain ⟨T, -, hT⟩ := (h1 k' n X.c).clm p
  rw [← hT, ← hT, map_smul]
  refine a3 ((BoundedContinuousFunction.evalCLM ℂ _).comp T) (lastRow₄ g) fun u v hv => ?_
  show T _ _ = _ • T _ _
  obtain ⟨c1, c2⟩ := (hm _ n).cj l h.le (GeneralLinearGroup.map X.ιE.toRingHom g) fun i => θ * X.ιE (u i)
  obtain ⟨d1, -, d2⟩ := (hm _ n).col l (infiniteInclusion ∘ ((GeneralLinearGroup.map X.ιE.toRingHom g).val *ᵥ fun i => θ * X.ιE (u i))) 0
  rw [hT, hT, show co X.c p (pE k' n _ v) _ = _ from coefficient_rightTranslate (h1 k' n X.c) p _ v _, mul_assoc, comm (hc k' n) hy, ← mul_assoc, ← map_mul,
    show J X h.le g * _ = _ * J X h.le g from c1, map_mul, jE_col_eq_col_einf, mul_assoc,
    (h2 k' n X.c v (iv v hv).1 p).2.1 _ _ ⟨d1.1, fun a b e => d1.2 a b (by omega)⟩, d2, if_pos ⟨hp', h⟩, last_comp_addHom, c2,
    (((hm _ l).map _ _).2.2.2 g).1, Circle.smul_def, smul_eq_mul, LinearMap.mk₂_apply, ← archimedeanCharacter_eq_fourierChar_trace, ← psi_archimedean_inclusion (hb k) hp, ← X.hψ]
  congr 2
  refine (hb k').ext _ _ ?_ fun v => by simp [((hb k').infiniteEmbeddingComponents _).2, X.fin v _ rfl, ((hb k).infiniteEmbeddingComponents _).2]
  simp only [map_mul, ((hb k').infiniteEmbeddingComponents _).1, X.inf, ((hb k).infiniteEmbeddingComponents _).1, ((hb k').alg _).1, dotProduct, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [θ, Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring

end GeneralLinearForms.Proofs₂.KirillovArchimedeanPlaces
