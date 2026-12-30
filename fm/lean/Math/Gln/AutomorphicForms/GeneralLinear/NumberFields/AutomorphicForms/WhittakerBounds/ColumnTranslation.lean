import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RowEigenfunctionals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem norm_mul_mul_apply_le₇ {K : Type} [NormedField K] [IsUltrametricDist K] {A Y B : Matrix (Fin n) (Fin n) K} {β ν : ℝ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (hβ : 0 ≤ β) (hν : 0 ≤ ν)
    (hA : ∀ a c, ‖A a c‖ * τ c ≤ β * τ a) (hY : ∀ a b, ‖Y a b‖ ≤ ν * τ a) (hB : ∀ a b, ‖B a b‖ ≤ β) (a b) : ‖(A * Y * B) a b‖ ≤ β * β * ν * τ a := by
  have := hτ a
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
  rw [norm_mul, show β * β * ν * τ a = ν * (β * τ a) * β by ring, mul_apply]
  refine mul_le_mul (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_) (hB c b) (norm_nonneg _) (by positivity)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hY d c) (norm_nonneg _)).trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hA a d) hν)

theorem hasAnalyticLevel_columnTranslate {N N₁ t : (Ad k)ˣ} (hN : IsIntegralAdele₂ N.val) (h1 : IsIntegralAdele₂ N₁.val) (ht : IsIntegralAdele₂ t.val) {φ : G k (m + 1) → ℂ} (h : HasAnalyticLevel N t φ) {p} (hp : n ≤ p) (hm : n ≤ m) {z : Fin n → Ad k}
    (hz : ∀ a, IsIntegralAdele₂ (N₁.val * z a)) : HasAnalyticLevel (N * N₁ * N₁) t fun g => φ (g * el (cl p z)) := fun κ g a b => by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  show φ _ = φ _
  rw [← h ((el (cl p z))⁻¹ * κ * el (cl p z)) (g * el (cl p z)) (by simp [a]) fun v => ?_]
  · congr 1; group
  obtain ⟨b1, b2⟩ := b v
  rw [C.ko] at b1
  have n0 : 0 < ‖pv v N₁.val‖ := norm_pos_iff.2 (N₁.isUnit.map (pv v)).ne_zero
  have β1 : 1 ≤ ‖pv v N₁.val‖⁻¹ := (one_le_inv₀ n0).2 (h1 v)
  set τ : Fin (m + 1) → ℝ := fun a => if a = Fin.last m then ‖pv v t.val‖ else 1 with hτ
  have τ0 : ∀ a, 0 ≤ τ a := fun a => by simp only [hτ]; split_ifs <;> positivity
  have τ1 : ∀ a, τ a ≤ 1 := fun a => by simp only [hτ]; split_ifs; exacts [ht v, le_rfl]
  set Z : Matrix (Fin (m + 1)) (Fin (m + 1)) _ := cl p (pv v ∘ z) with hZ
  have z1 : ∀ a b, ‖Z a b‖ ≤ ‖pv v N₁.val‖⁻¹ := fun a b => by
    rw [hZ, cl_ap]; split_ifs
    · rw [← mul_one (_⁻¹), le_inv_mul_iff₀ n0, ← norm_mul, Function.comp, ← map_mul]; exact hz _ v
    · simp
  have z2 := one_add_le β1 z1
  have z3 := one_add_le (Z := -Z) β1 (by simpa only [Matrix.neg_apply, norm_neg] using z1)
  have sq : Z * Z = 0 := cl_sq hp _
  have e : ∀ x : GL _ _, ((el Z)⁻¹ * x * el Z).val = 1 + (1 + -Z) * (x.val - 1) * (1 + Z) := fun x => by
    rw [Units.val_mul, Units.val_mul, ← Units.inv_eq_val_inv, onePlus_inv sq, onePlus_val sq, mul_sub, sub_mul (_ * _), mul_one, show (1 + -Z) * (1 + Z) = 1 by simp [add_mul, mul_add, sq], add_sub_cancel, sub_eq_add_neg]
  have e0 : ‖pv v N₁.val‖⁻¹ * ‖pv v N₁.val‖⁻¹ * ‖pv v (N * N₁ * N₁).val‖ = ‖pv v N.val‖ := by
    simp only [Units.val_mul, map_mul, norm_mul]; field_simp
  have c1 := norm_mul_mul_apply_le₇ (A := 1 + -Z) τ0 (zero_le_one.trans β1) (norm_nonneg _) (fun a c => by
    by_cases d : a = Fin.last m
    · rw [Matrix.add_apply, Matrix.neg_apply, hZ, supported_columnMatrix p _ a c (by rw [d, Fin.val_last]; omega), neg_zero, add_zero, one_apply]
      split_ifs with e
      · rw [e, norm_one]; exact mul_le_mul_of_nonneg_right β1 (τ0 c)
      · rw [norm_zero, zero_mul]; exact mul_nonneg (zero_le_one.trans β1) (τ0 a)
    · rw [show τ a = 1 from if_neg d]; exact mul_le_mul (z3 a c) (τ1 c) (τ0 c) (zero_le_one.trans β1)) b2 z2
  have c2 := norm_mul_mul_apply_le₇ (A := -(gv v κ).inv) (B := 1 + 0) (τ := fun _ => 1) (by simp) zero_le_one (norm_nonneg _) (fun a c => by simpa using (b1 a c).2)
    (fun a b => (b2 a b).trans (mul_le_mul_of_nonneg_left (τ1 a) (norm_nonneg _))) (one_add_le le_rfl (by simp))
  rw [add_zero, mul_one, one_mul, one_mul, neg_mul, mul_sub, (gv v κ).inv_val, mul_one, neg_sub] at c2
  have c3 := norm_mul_mul_apply_le₇ (A := 1 + -Z) (τ := fun _ => 1) (by simp) (zero_le_one.trans β1) (norm_nonneg _) (by simpa only [mul_one] using z3) c2 z2
  rw [e0] at c1 c3
  rw [map_mul, map_mul, map_inv, show gv v (el (cl p z)) = el Z by rw [gv, onePlus_map _ (cl_sq hp _), cl_map], C.ko, Units.inv_eq_val_inv,
    show ((el Z)⁻¹ * gv v κ * el Z)⁻¹ = (el Z)⁻¹ * (gv v κ)⁻¹ * el Z by group, e, e, add_sub_cancel_left]
  exact ⟨fun a b => ⟨one_add_le le_rfl (fun a b => (c1 a b).trans (mul_le_one₀ (hN v) (τ0 a) (τ1 a))) a b,
    one_add_le le_rfl (fun a b => (c3 a b).trans (by rw [mul_one]; exact hN v)) a b⟩, c1⟩

theorem norm_onePlus_column_le {p} (hp : n ≤ p) (z : Fin n → EE k) : nm (el (cl p z) : GL (Fin (m + 1)) (EE k)) ≤ 4 * ∏ a, (1 + ‖z a‖) := by
  have h0 : 1 ≤ ∏ a, (1 + ‖z a‖) := Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => by simp
  have h1 : ‖(cl p z : ArchimedeanMatrix₂ k (m + 1))‖ ≤ ∏ a, (1 + ‖z a‖) := by
    rw [linfty_opNorm_def]
    refine (NNReal.coe_le_coe (r₂ := ∏ a, (1 + ‖z a‖₊))).2 ?_ |>.trans (by simp)
    refine Finset.sup_le fun b _ => ?_
    by_cases c : p < m + 1
    · rw [Finset.sum_eq_single ⟨p, c⟩ (fun d _ e => by rw [supported_columnMatrix p z b d fun f => e (Fin.ext f.1), nnnorm_zero]) (by simp), cl_ap]
      split_ifs
      · exact le_add_self.trans (Finset.single_le_prod' (f := fun a => 1 + ‖z a‖₊) (fun _ _ => le_self_add) (Finset.mem_univ _))
      · simp
    · rw [Finset.sum_eq_zero fun d _ => by rw [supported_columnMatrix p z b d (by omega), nnnorm_zero]]; exact zero_le
  rw [nm, onePlus_val (cl_sq hp _), onePlus_inv (cl_sq hp _)]
  have h2 : ‖(1 : ArchimedeanMatrix₂ k (m + 1))‖ ≤ 1 := by
    rw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ => norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp), (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)⟩
  linarith [norm_add_le (1 : ArchimedeanMatrix₂ k (m + 1)) (cl p z), norm_sub_le (1 : ArchimedeanMatrix₂ k (m + 1)) (cl p z)]

theorem move [AdeleTopologyProperties k] (H : St_lie k) (H' : SobolevNormRules k) {N N₁ t : (Ad k)ˣ} (hN : IsIntegralAdele₂ N.val) (h1 : IsIntegralAdele₂ N₁.val) {φ : AdelicBoundedContinuous k (m + 1)} (h : IsSmoothCuspidalOfLevel N t φ) {p} (hp : n ≤ p) (hm : n ≤ m)
    {z : Fin n → Ad k} (hz : ∀ a, IsIntegralAdele₂ (N₁.val * z a)) {r A} (hA : IsSobolevNormLe r (pinf t.val) A φ) :
    IsSmoothCuspidalOfLevel (N * N₁ * N₁) t (RightTranslationOperator₂ (el (cl p z)) φ) ∧ IsSobolevNormLe r (pinf t.val) ((4 * ∏ a, (1 + ‖pinf (z a)‖)) ^ (2 * r) * A) (RightTranslationOperator₂ (el (cl p z)) φ) := by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  set s : G k (m + 1) := el (cl p z) with hs
  obtain ⟨ψ, e, s1, n1⟩ := H'.map m r (pinf t.val) A φ (Finsupp.single ((jE (glInfiniteComponent s))⁻¹ * s) 1) (fun y hy => by
    rw [(Finsupp.mem_support_single _ _ _).1 hy |>.1, map_mul, map_inv, (C.jE _).1, inv_mul_cancel]) h.2.1
  have e1 : RightTranslationOperator₂ s φ = RightTranslationOperator₂ (jE (glInfiniteComponent s)) ψ := by
    ext g
    show φ (g * s) = ψ (g * _)
    rw [e, WhittakerRays.act, Finsupp.sum_single_index (by simp)]; simp
  have e2 : glInfiniteComponent s = el (cl p (pinf ∘ z)) := by rw [hs, glInfiniteComponent, onePlus_map _ (cl_sq hp _), cl_map]
  refine ⟨⟨ConvolutionSpectralDecomposition.cuspidal_comp_mul_right h.1 s, e1 ▸ (H.sm _ ψ s1).2.1 _, h.2.2.1, hasAnalyticLevel_columnTranslate hN h1 h.2.2.1.2 h.2.2.2 hp hm hz⟩, ?_⟩
  rw [e1, e2]
  refine DerivativeWords.wordNormBound_mono (H'.mv m r _ _ ψ _ s1 h.2.2.1.1 (.inl (qs_el_of_row_lt (ab_cl hp) (supported_columnMatrix p _) (by omega))) (n1 hA)) le_rfl ?_
  rw [Finsupp.sum_single_index (by simp), norm_one, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_onePlus_column_le hp _) _) (DerivativeWords.nonneg_of_sobolevBound hA)

end RootExchange₄
end GeneralLinearForms.Growth
