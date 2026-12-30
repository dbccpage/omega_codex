import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.StepProperties

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpFunctionInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {l : ℕ}

def Rep (χ : EE k → ℂ) (l : ℕ) (a : GL (Fin l) (EE k) → ℂ) : Prop := ∀ (n : ℕ) (h : l < n) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
  [CompleteSpace B] (ρ : GL (Fin n) (EE k) →* (B →L[ℂ] B)) (φ : B), SmoothVectorOrbitMap.Mod ρ → SmoothVectorOrbitMap.IsSmoothVector₂ ρ φ → ∃ φ', SmoothVectorOrbitMap.IsSmoothVector₂ ρ φ' ∧
    ∀ Λ : B →L[ℂ] ℂ, (∀ u w, Uni u → Λ (ρ u w) = χ (sup 0 u) * Λ w) → ∀ g, Λ (ρ (up h.le g) φ') = a g * Λ φ

theorem sup_col {n : ℕ} (h : l < n) (y : Fin l → EE k) : sup 0 (RankinSelbergDefinitions.col l y : GL (Fin n) (EE k)) = lastEntry y := by
  rw [((mt _ n).col l y 0).2.2]
  rcases Nat.eq_zero_or_pos l with rfl | h'
  · simp [lastEntry]
  · simp [h, h']

theorem rep_step {χ : EE k → ℂ} (hχ : Chi χ) {ε : ℝ} (β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k)) (hd : Rad (k := k) l ε β.rOut)
    {a : GL (Fin l) (EE k) → ℂ} (ha : Rep χ l a) : Rep χ (l + 1) (stp χ β a) := by
  intro n h B _ _ _ ρ φ md sm
  obtain ⟨w, w1, w2⟩ := ha n (by omega) B ρ φ md sm
  obtain ⟨θ, hθ⟩ := hχ.tr
  let e : Fin (l + 1) → EE k := lastRow₄ 1
  let L : (Fin (l + 1) → EE k) →ₗ[ℝ] Matrix (Fin n) (Fin n) (EE k) :=
    { toFun := fun d => inc (EE k) n (l + 1) * vecMulVec e d * (inc (EE k) n (l + 1))ᵀ
      map_add' := fun u u' => by rw [vecMulVec_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r u => by rw [vecMulVec_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have Js : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → (up h.le s).val = 1 + L (x - e) := fun {x s} a => by
    show 1 + inc (EE k) n (l + 1) * (s.val - 1) * (inc (EE k) n (l + 1))ᵀ = _
    rw [a, sg, add_sub_cancel_left]; rfl
  have iv : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → Ring.inverse (1 + L (x - e)) = ((up h.le s)⁻¹).val := fun a => by
    rw [← Js a, Ring.inverse_unit]
  have Lc : ∀ r : ℕ, ContDiff ℝ r fun x => 1 + L (x - e) := fun r => contDiff_const.add (((lin L).1 r).comp (contDiff_id.sub contDiff_const))
  have := FiniteDimensional.complete ℝ (Matrix (Fin n) (Fin n) (EE k))
  have τc : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = sg x → ∀ r : ℕ, ContDiffAt ℝ r (fun x => Ring.inverse (1 + L (x - e))) x :=
    fun {x s} a r => ContDiffAt.comp (g := Ring.inverse) x (Js a ▸ contDiffAt_ringInverse ℝ (up h.le s)) (Lc r).contDiffAt
  have Bp : SmoothVectorOrbitMap.Bump (fun x => (β x : ℂ)) fun x => Ring.inverse (1 + L (x - e)) :=
    ⟨ofRealCLM.contDiff.comp β.contDiff, β.hasCompactSupport.comp_left ofReal_zero, fun x a => by
      have hs := val_Sx_eq_sg_of_isUnit (bump_unit β hd (tsupport_comp_subset ofReal_zero _ a))
      exact ⟨⟨_, (iv hs).symm⟩, τc hs⟩⟩
  let L2 : (Fin (l + 1) → EE k) →ₗ[ℝ] Matrix (Fin n) (Fin n) (EE k) :=
    { toFun := fun u => blk (i := l + 1) fun p => if p.1.2.val = l + 1 then θ * u ⟨p.1.1, p.2.1⟩ else 0
      map_add' := fun u u' => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp [mul_add]
      map_smul' := fun r u => Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp }
  obtain ⟨Lc2, K, K0, hK⟩ := lin L2
  have o0 := norm_nonneg (1 : Matrix (Fin n) (Fin n) (EE k))
  obtain ⟨w', b1, b2⟩ := SmoothVectorOrbitMap.ki' (π := ρ) (K := 1 + 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 2 * K)
    (c := fun u => RankinSelbergDefinitions.col (l + 1) fun i => θ * u i)
    (LinearMap.mk₂ ℝ (fun u x : Fin (l + 1) → EE k => Algebra.trace ℝ (EE k) (u ⬝ᵥ x)) (fun _ _ _ => by rw [add_dotProduct, map_add])
      (fun _ _ _ => by rw [smul_dotProduct, map_smul]) (fun _ _ _ => by rw [dotProduct_add, map_add])
      fun _ _ _ => by rw [dotProduct_smul, map_smul])
    (.ofSeparatingLeft fun u e => funext fun i => eq_zero_of_trace_mul_eq_zero₄ fun y => by simpa using e (Pi.single i y)) md
    (Units.continuous_iff.2 ⟨continuous_const.add (Lc2 0).continuous, continuous_const.sub (Lc2 0).continuous⟩) (by linarith) (fun u => by
      show 1 + ‖1 + L2 u‖ + ‖1 - L2 u‖ ≤ _
      nlinarith [norm_add_le 1 (L2 u), norm_sub_le 1 (L2 u), hK u, norm_nonneg u]) Bp w1
  obtain ⟨-, b3⟩ := b2 ⊤ isClosed_univ (fun _ _ _ => trivial) trivial
  refine ⟨w', b1, fun Λ hΛ g => ?_⟩
  have key := b3 (Λ.comp (ρ (up h.le g))) (lastRow₄ g) fun u v _ => by
    obtain ⟨c1, c2⟩ := (mt _ n).cj (l + 1) h.le g fun i => θ * u i
    show Λ (ρ _ (ρ _ v)) = _ • Λ (ρ _ v)
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, c1, map_mul, ContinuousLinearMap.mul_apply, hΛ _ _ (GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.columnUnipotent_col _ _).1,
      sup_col h, c2, Circle.smul_def, smul_eq_mul, LinearMap.mk₂_apply, ← hθ]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  replace key : Λ (ρ (up h.le g) w') = (β (lastRow₄ g) : ℂ) * Λ (ρ (up h.le g) (SmoothVectorOrbitMap.orb ρ w (Ring.inverse (1 + L (lastRow₄ g - e))))) := key
  rw [key]
  by_cases hb : β (lastRow₄ g) = 0
  · simp [stp, hb]
  have hx := bump_unit β hd (subset_tsupport _ hb)
  obtain ⟨-, y, t, eg⟩ := nf g hx
  generalize lastRow₄ g = x at eg hx
  subst eg
  rw [stepFunction_col_mul_up_mul_Sx _ _ _ _ _ hx, iv (val_Sx_eq_sg_of_isUnit hx), SmoothVectorOrbitMap.orb_unit, ← ContinuousLinearMap.mul_apply, ← map_mul, ← map_inv, ← map_mul, mul_inv_cancel_right,
    map_mul, (((mt _ n).reductionTheoryField1.2 l _ l.le_succ h.le).2 l.lt_succ_self y), (((mt _ n).reductionTheoryField1.2 l _ l.le_succ h.le).1 t), map_mul,
    ContinuousLinearMap.mul_apply, hΛ _ _ (GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.columnUnipotent_col _ _).1, sup_col (by omega), w2 Λ hΛ]
  ring

end GeneralLinearForms.Proofs₂.BumpFunctionInduction
