import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.AdelicPhase

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem glu_bl_ThV_eq_Ph_sub (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (T : Finset (Pl k)) (L Ms a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (hMs : IsModulus₂ {v} Ms)
    (hv : v ∉ T) (ha : ∀ u ∉ T, ‖pv u a.val‖ ≤ 1) (hN : IsIntegralAdele₂ (L * Ms).val) (x₀ : Mx n (v.adicCompletion k)) (x : Fin (n * n) → Ad k) :
    gluing₂ v (bl x₀ ‖pv v (L * Ms).val‖) (ThV v T L a b) x = MatrixZetaIntegrals.AdelicMatrixTestFunction (L * Ms) a b (x - LocalMatrixAdeleVector v (m1 x₀)) := by
  unfold gluing₂ bl ThV MatrixZetaIntegrals.AdelicMatrixTestFunction
  by_cases h : ∀ i, IsIntegralAdele₂ (((L * Ms)⁻¹).val * ((x - LocalMatrixAdeleVector v (m1 x₀)) i - MatrixZetaIntegrals.vec 1 i))
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := (cond_iff B v L Ms hMs x₀ x).1 h
    rw [if_pos h1, if_pos h2, one_mul, phase B hp v T (L * Ms) a hv ha hN x _ (fun u hu i => component_sub_embed_of_ne B v _ x i hu)
      (fun i u => (integral_inv_mul_iff_norm_le₂ _ _).1 (h i) u)]
    have : pinf ∘ (x - LocalMatrixAdeleVector v (m1 x₀)) = pinf ∘ x := by
      funext i; simp [LocalMatrixAdeleVector, (B.ev v _).1]
    rw [this]
  · rw [if_neg h]
    have h' := mt (cond_iff B v L Ms hMs x₀ x).2 h
    by_cases h1 : ∀ a b, ‖mv v x a b - x₀ a b‖ ≤ ‖pv v (L * Ms).val‖
    · rw [if_pos h1, if_neg (fun h2 => h' ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem ft_translate_eq_conj_psi_mul [AdeleTopologyProperties k] {m : ℕ} (hh : (muP k (Fin m)).IsAddHaarMeasure) (hadd : ∀ x y : Ad k, psi (x + y) = psi x * psi y)
    (F : (Fin m → Ad k) → ℂ) (w y : Fin m → Ad k) : ft (fun x => F (x - w)) y = conj (psi (w ⬝ᵥ y)) * ft F y := by
  simp only [ft]
  have := integral_sub_right_eq_self (μ := muP k (Fin m)) (fun x => F x * conj (psi ((x + w) ⬝ᵥ y))) w
  simp only [sub_add_cancel] at this
  rw [this, ← integral_const_mul]
  congr 1; funext x
  rw [add_dotProduct, hadd, map_mul]; ring

def finitePartAway (v : Pl k) (s : Ad k) : Ad k := fn s - ev v (pv v s)
def Cv (v : Pl k) (L D a : (Ad k)ˣ) (y : Fin (n * n) → Ad k) : Prop := ∀ u ≠ v, ∀ i, ‖pv u ((L * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))‖ ≤ 1
def Th' (v : Pl k) (κ : ℂ) (L D a : (Ad k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ) (y : Fin (n * n) → Ad k) : ℂ :=
  if Cv v L D a y then κ * conj (psi (finitePartAway v (y ⬝ᵥ MatrixZetaIntegrals.vec 1))) * b' (pinf ∘ y) else 0
def BallIndicatorTransform₂ (v : Pl k) (D : (Ad k)ˣ) (x₀ : Mx n (v.adicCompletion k)) (t : v.adicCompletion k) (m : ℝ) (y : Mx n (v.adicCompletion k)) : ℂ :=
  conj (psi (ev v (∑ a, ∑ b, x₀ a b * y a b))) * (if ∀ a b, ‖t * pv v (D⁻¹).val * y a b‖ ≤ 1 then (((‖t‖ * m) ^ (n * n) : ℝ) : ℂ) else 0)

theorem norm_add_le_one_iff (B : AdeleComponentProperties k) (v : Pl k) {p q : v.adicCompletion k} (hq : ‖q‖ ≤ 1) : ‖p + q‖ ≤ 1 ↔ ‖p‖ ≤ 1 := by
  constructor
  · intro h
    have : p = (p + q) + (-q) := by ring
    rw [this]; exact (um B v _ _).trans (max_le h (by rwa [norm_neg]))
  · intro h; exact (um B v _ _).trans (max_le h hq)

theorem cond2_iff (B : AdeleComponentProperties k) (v : Pl k) (L Ms D a : (Ad k)ˣ) (hMs : IsModulus₂ {v} Ms) (hN : IsIntegralAdele₂ (L * Ms).val) (hD : IsIntegralAdele₂ (D⁻¹).val)
    (ha : ‖pv v a.val‖ ≤ 1) (y : Fin (n * n) → Ad k) :
    (∀ i, IsIntegralAdele₂ ((L * Ms * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))) ↔
      (∀ a b, ‖pv v (L * Ms).val * pv v (D⁻¹).val * mv v y a b‖ ≤ 1) ∧ Cv v L D a y := by
  have e1 : ∀ (u : Pl k) (z : Ad k), ‖pv u ((L * Ms * D⁻¹).val * z)‖ = ‖pv u Ms.val‖ * ‖pv u ((L * D⁻¹).val * z)‖ := fun u z => by
    simp only [Units.val_mul, map_mul, norm_mul]; ring
  have e2 : ∀ i, ‖pv v ((L * Ms * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))‖ ≤ 1 ↔
      ‖pv v (L * Ms).val * pv v (D⁻¹).val * mv v y i.divNat i.modNat‖ ≤ 1 := fun i => by
    rw [mv_i, Units.val_mul, map_mul, map_mul, map_add, mul_add]
    refine norm_add_le_one_iff B v ?_
    rw [map_mul, norm_mul, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hN v) (norm_nonneg _) (hD v)) (by positivity)
      (mul_le_one₀ ha (norm_nonneg _) (integralAdele_one_entry (k := k) i.divNat i.modNat v))
  rw [all_ab]
  constructor
  · intro h
    refine ⟨fun i => (e2 i).1 (h i v), fun u hu i => ?_⟩
    have := h i u
    rwa [e1, hMs.2.2 u (by simpa using hu), one_mul] at this
  · rintro ⟨h1, h2⟩ i u
    by_cases hu : u = v
    · subst hu; exact (e2 i).2 (h1 i)
    · rw [e1, hMs.2.2 u (by simpa using hu), one_mul]; exact h2 u hu i

theorem phase2 (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (x₀ : Mx n (v.adicCompletion k)) (y : Fin (n * n) → Ad k) :
    psi (LocalMatrixAdeleVector v (m1 x₀) ⬝ᵥ y) * psi (fn (y ⬝ᵥ MatrixZetaIntegrals.vec 1)) = psi (ev v (∑ a, ∑ b, x₀ a b * mv v y a b)) * psi (finitePartAway v (y ⬝ᵥ MatrixZetaIntegrals.vec 1)) := by
  rw [← (hp k).1, ← (hp k).1]
  congr 1
  refine B.ext _ _ ?_ fun u => ?_
  · simp [dotProduct, map_sum, map_mul, LocalMatrixAdeleVector, (B.ev v _).1, pinf_fn_eq_zero B, finitePartAway]
  · by_cases hu : u = v
    · subst hu
      rw [map_add, map_add, component_finitePart B, (B.ev u _).2.1, finitePartAway, map_sub, component_finitePart B, (B.ev u _).2.1, sub_self, add_zero, sum_ab]
      simp only [dotProduct, map_sum, map_mul, LocalMatrixAdeleVector, (B.ev u _).2.1, mv_i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [m1, MatrixZetaIntegrals.vec, component_one_entry]; ring
    · simp [dotProduct, map_sum, map_mul, LocalMatrixAdeleVector, (B.ev v _).2.2 u hu, component_finitePart B, finitePartAway]

theorem ft_Ph_sub_eq_glu_Fl [AdeleTopologyProperties k] (B : AdeleComponentProperties k) (hp : St_psi) (hh : (muP k (Fin (n * n))).IsAddHaarMeasure) (v : Pl k) (L Ms D a : (Ad k)ˣ)
    (b : (Fin (n * n) → EE k) → ℝ) (b' : (Fin (n * n) → EE k) → ℂ) (hMs : IsModulus₂ {v} Ms) (hN : IsIntegralAdele₂ (L * Ms).val) (hD : IsIntegralAdele₂ (D⁻¹).val)
    (ha : ‖pv v a.val‖ ≤ 1) (m : ℝ) (κ : ℂ) (hκ : ((Real.exp (n * n * ln (L * Ms)) : ℝ) : ℂ) = (((‖pv v (L * Ms).val‖ * m) ^ (n * n) : ℝ) : ℂ) * κ)
    (hft : ∀ y, ft (MatrixZetaIntegrals.AdelicMatrixTestFunction (L * Ms) a b) y = if ∀ i, IsIntegralAdele₂ ((L * Ms * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))
      then Real.exp (n * n * ln (L * Ms)) * conj (psi (fn (y ⬝ᵥ MatrixZetaIntegrals.vec 1))) * b' (pinf ∘ y) else 0)
    (x₀ : Mx n (v.adicCompletion k)) (y : Fin (n * n) → Ad k) :
    ft (fun x => MatrixZetaIntegrals.AdelicMatrixTestFunction (L * Ms) a b (x - LocalMatrixAdeleVector v (m1 x₀))) y = gluing₂ v (BallIndicatorTransform₂ v D x₀ (pv v (L * Ms).val) m) (Th' v κ L D a b') y := by
  rw [ft_translate_eq_conj_psi_mul hh (hp k).1, hft]
  unfold gluing₂ BallIndicatorTransform₂ Th'
  have ph : conj (psi (LocalMatrixAdeleVector v (m1 x₀) ⬝ᵥ y)) * conj (psi (fn (y ⬝ᵥ MatrixZetaIntegrals.vec 1))) =
      conj (psi (ev v (∑ a, ∑ b, x₀ a b * mv v y a b))) * conj (psi (finitePartAway v (y ⬝ᵥ MatrixZetaIntegrals.vec 1))) := by
    rw [← map_mul, ← map_mul, phase2 B hp]
  by_cases h : ∀ i, IsIntegralAdele₂ ((L * Ms * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i))
  · obtain ⟨h1, h2⟩ := (cond2_iff B v L Ms D a hMs hN hD ha y).1 h
    rw [if_pos h, if_pos h1, if_pos h2, hκ]
    linear_combination ((((‖pv v (L * Ms).val‖ * m) ^ (n * n) : ℝ) : ℂ) * κ * b' (pinf ∘ y)) * ph
  · rw [if_neg h]
    have h' := mt (cond2_iff B v L Ms D a hMs hN hD ha y).2 h
    by_cases h1 : ∀ a b, ‖pv v (L * Ms).val * pv v (D⁻¹).val * mv v y a b‖ ≤ 1
    · rw [if_neg (fun h2 => h' ⟨h1, h2⟩)]; simp
    · rw [if_neg h1]; simp

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
