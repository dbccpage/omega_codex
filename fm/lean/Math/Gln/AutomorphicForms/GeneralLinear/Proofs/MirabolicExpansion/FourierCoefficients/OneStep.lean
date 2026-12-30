import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientOneStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem scalarMatrix_mul_comm₁₁ {A : Type} [CommRing A] (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  simp [blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

theorem cont_blk (p : ℕ) : Continuous fun x : Fin p → Ad k =>
    (blk (i := p) fun q => if q.1.2.val = p then x ⟨q.1.1, q.2.1⟩ else 0 : Matrix (Fin n) (Fin n) (Ad k)) := by
  refine continuous_matrix fun a b => ?_
  simp only [blk, of_apply]
  by_cases h : a.val < p ∧ p ≤ b.val
  · simp only [dif_pos h]
    by_cases h2 : b.val = p
    · simp only [if_pos h2]; exact continuous_apply _
    · simp only [if_neg h2]; exact continuous_const
  · simp only [dif_neg h]; exact continuous_const

theorem cont_col (p : ℕ) : Continuous (RankinSelbergDefinitions.col p : (Fin p → Ad k) → G k n) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_const.add (cont_blk p), continuous_const.sub (cont_blk p)⟩

theorem continuous_lastEntry (p : ℕ) : Continuous (lastEntry : (Fin p → Ad k) → Ad k) := by
  unfold lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : a.val + 1 = p
  · simp only [if_pos h]; exact continuous_apply _
  · simp only [if_neg h]; exact continuous_const

theorem cont_int (hp : St_psi) (c : k) (p : ℕ) (φ : G k n → ℂ) (hφ : Continuous φ) :
    Continuous (Function.uncurry fun (g : G k n) (x : Fin p → Ad k) => φ (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))) := by
  refine (hφ.comp (((cont_col p).comp continuous_snd).mul continuous_fst)).mul ?_
  exact continuous_conj.comp ((hp k).2.2.1.comp (continuous_const.mul ((continuous_lastEntry p).comp continuous_snd)))

variable [AdeleTopologyProperties k]

theorem step_cont (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : Continuous (step c p φ) :=
  (ha k (Fin p)).cont (G k n) _ (cont_int hp c p φ φ.continuous)

theorem step_bd (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) (g : G k n) : ‖step c p φ g‖ ≤ ‖φ‖ :=
  (ha k (Fin p)).le _ _ fun x => by
    rw [norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one]
    exact φ.norm_coe_le_norm _

theorem int_x (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ : G k n → ℂ) (hφ : Continuous φ) (g : G k n) :
    Integrable (fun x : Fin p → Ad k => φ (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x)))
      ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) := by
  refine (ha k (Fin p)).int _ ?_
  refine (hφ.comp ((cont_col p).mul continuous_const)).mul ?_
  exact continuous_conj.comp ((hp k).2.2.1.comp (continuous_const.mul (continuous_lastEntry p)))

theorem step_add (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ φ' : G k n → ℂ) (h : Continuous φ) (h' : Continuous φ') :
    step c p (φ + φ') = step c p φ + step c p φ' := by
  funext g
  have e := integral_add (int_x hp ha c p φ h g) (int_x hp ha c p φ' h' g)
  rw [Pi.add_apply]
  unfold step avg
  rw [← e]
  congr 1
  funext x
  exact add_mul _ _ _

theorem step_smul (c : k) (p : ℕ) (a : ℂ) (φ : G k n → ℂ) : step c p (a • φ) = a • step c p φ := by
  funext g
  rw [Pi.smul_apply, smul_eq_mul]
  unfold step avg
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

def sB (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (step c p φ) (step_cont hp ha c p φ) ‖φ‖ (step_bd hp ha c p φ)

theorem coe_sB_eq_step (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : ⇑(sB hp ha c p φ) = step c p φ := rfl

def sL (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) : AdelicBoundedContinuous k n →ₗ[ℂ] AdelicBoundedContinuous k n where
  toFun := sB hp ha c p
  map_add' φ φ' := by
    apply DFunLike.coe_injective
    rw [BoundedContinuousFunction.coe_add, coe_sB_eq_step, coe_sB_eq_step, coe_sB_eq_step, BoundedContinuousFunction.coe_add,
      step_add hp ha c p _ _ φ.continuous φ'.continuous]
  map_smul' a φ := by
    apply DFunLike.coe_injective
    have e1 : ∀ ψ : AdelicBoundedContinuous k n, ⇑(a • ψ) = a • ⇑ψ := fun ψ => rfl
    rw [RingHom.id_apply, e1, coe_sB_eq_step, coe_sB_eq_step, e1, step_smul]

theorem step_clm (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) :
    ∃ L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n, ‖L‖ ≤ 1 ∧ ∀ φ : AdelicBoundedContinuous k n, ⇑(L φ) = step c p φ := by
  refine ⟨(sL hp ha c p).mkContinuous 1 fun φ => ?_, (sL hp ha c p).mkContinuous_norm_le zero_le_one _, fun φ => ?_⟩
  · rw [one_mul]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) (step_bd hp ha c p φ)
  · rw [LinearMap.mkContinuous_apply]
    exact coe_sB_eq_step hp ha c p φ

theorem exists_contraction_eq_fourierCoefficient (hp : St_psi) (ha : St_avg) (c : k) (j : ℕ) :
    ∃ L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n, ‖L‖ ≤ 1 ∧ ∀ φ : AdelicBoundedContinuous k n, ⇑(L φ) = coF c φ j := by
  induction j with
  | zero => exact ⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.norm_id_le, fun φ => rfl⟩
  | succ j ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨S, hS, h'⟩ := step_clm (n := n) hp ha c (n - 1 - j)
    refine ⟨S.comp L, (S.opNorm_comp_le L).trans (mul_le_one₀ hS (norm_nonneg _) hL), fun φ => ?_⟩
    change ⇑(S (L φ)) = step c (n - 1 - j) (coF c φ j)
    rw [h', h]

theorem fourierCoefficient_rightTranslate₂ (c : k) (φ : G k n → ℂ) (y : G k n) (j : ℕ) : coF c (fun x => φ (x * y)) j = fun g => coF c φ j (g * y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step c (n - 1 - j) (coF c (fun x => φ (x * y)) j) = fun g => step c (n - 1 - j) (coF c φ j) (g * y)
    rw [ih]
    funext g
    simp only [step, mul_assoc]

theorem fourierCoefficient_central_mul (c : k) (φ : G k n → ℂ) (z : (Ad k)ˣ) (e : ℂ) (h : ∀ g, φ (blockScalarDiagonal n z * g) = e * φ g) (j : ℕ) :
    ∀ g, coF c φ j (blockScalarDiagonal n z * g) = e * coF c φ j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g
    change step c (n - 1 - j) (coF c φ j) (blockScalarDiagonal n z * g) = e * step c (n - 1 - j) (coF c φ j) g
    unfold step avg
    rw [← integral_const_mul]
    congr 1
    funext x
    have e1 : RankinSelbergDefinitions.col (n - 1 - j) x * (blockScalarDiagonal n z * g) = blockScalarDiagonal n z * (RankinSelbergDefinitions.col (n - 1 - j) x * g) := by
      rw [← mul_assoc, ← scalarMatrix_mul_comm₁₁, mul_assoc]
    change _ * _ = _
    rw [e1, ih, mul_assoc]

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → St_co1 := by
  intro hp ha _ k _ _ _ n c
  refine ⟨fun p φ h => ?_, fun p φ h0 h1 => ?_, fun p => exists_contraction_eq_fourierCoefficient hp ha c _, fun p φ y g => ?_, fun p φ z e h g => fourierCoefficient_central_mul c φ z e h _ g⟩
  · have : n - 1 - p = 0 := by omega
    simp only [co, this]; rfl
  · have e1 : n - 1 - (p - 1) = (n - 1 - p) + 1 := by omega
    have e2 : n - 1 - (n - 1 - p) = p := by omega
    simp only [co, e1]
    change step c (n - 1 - (n - 1 - p)) _ = _
    rw [e2]
  · simp only [co]
    rw [fourierCoefficient_rightTranslate₂]

end GeneralLinearForms.Proofs₂.FourierCoefficientOneStep
