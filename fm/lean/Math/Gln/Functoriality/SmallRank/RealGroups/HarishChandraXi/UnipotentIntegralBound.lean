import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {n : ℕ}
theorem dhalf_nonneg (g : Sp n ℝ) : 0 ≤ dhalf g := Finset.prod_nonneg fun j _ => Real.rpow_nonneg
  ((by simpa using posSemidef_self_mul_conjTranspose g.val.toRows₂ :
    (g.val.toRows₂ * g.val.toRows₂ᵀ).PosSemidef).submatrix _).det_nonneg _
theorem xi_nonneg (g : Sp n ℝ) : 0 ≤ HarishChandraXi g := integral_nonneg fun _ => dhalf_nonneg _
theorem coe_realDiagonalTorus (T : Fin n → ℝ) : (dgR T).val =
    fromBlocks (diagonal fun i => Real.exp (T i)) 0 0 (diagonal fun i => Real.exp (-T i)) := by
  rw [dgR, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val]; simp [Real.exp_neg]
theorem modulusHalf_realDiagonalTorus (T : Fin n → ℝ) : dhalf (dgR T) = ∏ i : Fin n, Real.exp (T i) ^ (n - (i : ℕ)) := by
  have e : (dgR T).val.toRows₂ * (dgR T).val.toRows₂ᵀ = diagonal fun i => Real.exp (-2 * T i) := by
    rw [coe_realDiagonalTorus, ← fromRows_fromCols_eq_fromBlocks, toRows₂_fromRows, transpose_fromCols,
      fromCols_mul_fromRows]
    simp [← Real.exp_add]; intro i; ring
  have e2 : ∀ j : Fin n, ((diagonal fun i => Real.exp (-2 * T i)).submatrix
      (fun i : {i : Fin n // i ≤ j} => i.1) (fun i : {i : Fin n // i ≤ j} => i.1)).det ^ (-1 / 2 : ℝ) =
      ∏ i ∈ Finset.univ.filter (· ≤ j), Real.exp (T i) := fun j => by
    rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
    simp only [Function.comp]
    rw [← Real.finsetProd_rpow _ _
      (fun _ _ => (Real.exp_pos _).le), Finset.prod_subtype (p := (· ≤ j)) (F := inferInstance) _ (by simp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.exp_mul]; congr 1; ring
  simp only [dhalf, e, e2]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => Finset.Ici i) (by simp)]
  simp
theorem hull_le {T H : Fin n → ℝ} (hH : ∀ i, 0 ≤ H i) (h : T ∈ convexHull ℝ
    {T' | ∃ (π : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ), T' = fun i => ((e i : ℤ) : ℝ) * H (π i)}) :
    ∑ i, |T i| ≤ ∑ i, H i := by
  refine convexHull_min (t := {T | ∑ i, |T i| ≤ ∑ i, H i}) ?_ ?_ h
  · rintro _ ⟨π, e, rfl⟩
    refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp π H))
    rcases Int.units_eq_one_or (e i) with h | h <;> simp [h, abs_of_nonneg (hH _)]
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    calc _ ≤ ∑ i, (a * |x i| + b * |y i|) := Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * ∑ i, H i + b * ∑ i, H i := by gcongr
      _ = _ := by rw [← add_mul, hab, one_mul]
theorem poly_exp (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → (1 + x) ^ d ≤ C * Real.exp (ε * x) := by
  refine ⟨d.factorial * Real.exp ε / ε ^ d, by positivity, fun x hx => ?_⟩
  have := Real.pow_div_factorial_le_exp (ε * (1 + x)) (by positivity) d
  rw [mul_pow, mul_add, Real.exp_add, mul_one, div_le_iff₀ (by positivity)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
theorem K_bdd (n : ℕ) : ∃ c, 0 ≤ c ∧ ∀ k ∈ Kre n, matrixEntrySupNorm k.val ≤ c := by
  have hc : Continuous fun k : Sp n ℝ => matrixEntrySupNorm k.val :=
    mnorm_cont.comp (continuous_subtype_val (p := fun g => g ∈ Sp n ℝ))
  obtain ⟨c, h⟩ := (Kre_compact (n := n)).bddAbove_image hc.continuousOn
  exact ⟨max c 0, le_max_right _ _, fun k hk => (h ⟨k, hk, rfl⟩).trans (le_max_left _ _)⟩
theorem one_le_σR (g : Sp n ℝ) : 1 ≤ σR g :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (mnorm_nonneg' _)))
theorem σR_le (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ k ∈ Kre n, ∀ k' ∈ Kre n, ∀ H, σR (k * dgR H * k') ≤ C * (1 + ‖H‖) := by
  obtain ⟨c, hc, h⟩ := K_bdd n
  set m : ℝ := (Fintype.card (Fin n ⊕ Fin n) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hl : 0 ≤ Real.log (1 + m * (m * c * c)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨1 + Real.log (1 + m * (m * c * c)), by positivity, fun k hk k' hk' H => ?_⟩
  have h1 : matrixEntrySupNorm (dgR H).val ≤ Real.exp ‖H‖ := (mnorm_le_iff (Real.exp_pos _).le).2 fun i j => by
    have a1 := fun i => (abs_le.1 (show |H i| ≤ ‖H‖ from norm_le_pi_norm H i))
    rcases i with i | i <;> rcases j with j | j <;> simp [coe_realDiagonalTorus, diagonal_apply, (Real.exp_pos _).le] <;>
      split_ifs <;> simp [(Real.exp_pos _).le, a1, neg_le.1 (a1 _).1]
  have h0 := mnorm_nonneg' (dgR H).val
  have h2 : matrixEntrySupNorm (k * dgR H * k').val ≤ m * (m * c * c) * Real.exp ‖H‖ := by
    have := mnorm_nonneg' k.val
    have := mnorm_nonneg' k'.val
    calc _ ≤ m * (matrixEntrySupNorm (k.val * (dgR H).val) * matrixEntrySupNorm k'.val) := mnorm_mul_le _ _
      _ ≤ m * ((m * (c * Real.exp ‖H‖)) * c) := by
        gcongr
        · exact (mnorm_mul_le _ _).trans (by gcongr; exact h k hk)
        · exact h k' hk'
      _ = _ := by ring
  have h3 : Real.log (1 + matrixEntrySupNorm (k * dgR H * k').val) ≤ Real.log (1 + m * (m * c * c)) + ‖H‖ := by
    rw [Real.log_le_iff_le_exp (by linarith [mnorm_nonneg' (k * dgR H * k').val]), Real.exp_add,
      Real.exp_log (by positivity)]
    nlinarith [Real.one_le_exp (norm_nonneg H)]
  unfold σR; nlinarith [norm_nonneg H]
theorem xi_pow (hk : KostantConvexity n) (hx : InXi n) {κ κ' : ℝ} (h0 : 0 ≤ κ') (h : κ' < κ) (d₁ : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ unipotentRadicalSp (wtB n) ℝ, ∀ T, HarishChandraXi (x * dgR T) ^ κ * σR (x * dgR T) ^ d₁ ≤
      C * Real.exp (-κ' * ∑ i, |T i|) := by
  have hκ : 0 < κ := h0.trans_lt h
  obtain ⟨⟨C, d, hC⟩, -, -, -, hb, -⟩ := hx
  obtain ⟨C1, p1, h1⟩ := poly_exp d (ε := (κ - κ') / 2 / κ) (by have := sub_pos.2 h; positivity)
  obtain ⟨C2, p2, h2⟩ := poly_exp d₁ (ε := (κ - κ') / 2) (by have := sub_pos.2 h; positivity)
  obtain ⟨C3, p3, h3⟩ := σR_le n
  refine ⟨(|C| * C1) ^ κ * (C3 ^ d₁ * C2), by positivity, fun x hx T => ?_⟩
  obtain ⟨k, hk1, k', hk2, H, a, p, e⟩ := hk.1 (x * dgR T)
  have hT := hull_le p (hk.2 x hx T H k hk1 k' hk2 e)
  set S := ∑ i, H i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => p i
  have hN : ‖H‖ ≤ S := (pi_norm_le_iff_of_nonneg hS).2 fun i => by
    rw [Real.norm_of_nonneg (p i)]; exact Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i)
  have hρ : S ≤ ∑ i : Fin n, ((n : ℝ) - i) * H i := Finset.sum_le_sum fun i _ => by
    have : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast i.2
    nlinarith [p i]
  have b1 : HarishChandraXi (x * dgR T) ≤ |C| * C1 * Real.exp (((κ - κ') / 2 / κ - 1) * S) := by
    rw [e, hb k hk1 k' hk2]
    calc _ ≤ _ := hC H a p
      _ ≤ |C| * Real.exp (-S) * (1 + S) ^ d := by gcongr; exact le_abs_self _
      _ ≤ |C| * Real.exp (-S) * (C1 * Real.exp ((κ - κ') / 2 / κ * S)) := by gcongr; exact h1 S hS
      _ = _ := by rw [sub_mul _ 1, Real.exp_sub, one_mul, Real.exp_neg]; ring
  have b2 : σR (x * dgR T) ^ d₁ ≤ C3 ^ d₁ * C2 * Real.exp ((κ - κ') / 2 * S) := by
    have := one_le_σR (x * dgR T)
    calc _ ≤ (C3 * (1 + S)) ^ d₁ := by
          gcongr; rw [e]; exact (h3 k hk1 k' hk2 H).trans (by gcongr)
      _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact h2 S hS
  have := xi_nonneg (x * dgR T)
  have := one_le_σR (x * dgR T)
  calc _ ≤ (|C| * C1 * Real.exp (((κ - κ') / 2 / κ - 1) * S)) ^ κ *
        (C3 ^ d₁ * C2 * Real.exp ((κ - κ') / 2 * S)) := by gcongr
    _ = (|C| * C1) ^ κ * (C3 ^ d₁ * C2) * Real.exp (-κ' * S) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
          show -κ' * S = ((κ - κ') / 2 / κ - 1) * S * κ + (κ - κ') / 2 * S by field_simp; ring, Real.exp_add]
        ring
    _ ≤ _ := by gcongr _ * Real.exp ?_; nlinarith
theorem xi_int (hk : KostantConvexity n) (hx : InXi n) {κ κ' : ℝ} (h0 : 0 ≤ κ') (h : κ' < κ)
    (ν : Measure (unipotentRadicalSp (wtB n) ℝ)) [hν : ν.IsHaarMeasure] : ∃ C, 0 ≤ C ∧ ∀ T,
    Integrable (fun x : unipotentRadicalSp (wtB n) ℝ => HarishChandraXi (x.1 * dgR T) ^ (1 + κ)) ν ∧
    ∫ x, HarishChandraXi (x.1 * dgR T) ^ (1 + κ) ∂ν ≤ C * (dhalf (dgR T) * Real.exp (-κ' * ∑ i, |T i|)) := by
  have hκ : 0 < κ := h0.trans_lt h
  obtain ⟨C, d, hC⟩ := hx.2.1 ν hν
  obtain ⟨C1, p1, h1⟩ := xi_pow hk hx h0 h d
  refine ⟨C1 * |C|, by positivity, fun T => ?_⟩
  have hd := dhalf_nonneg (dgR T)
  have hp : ∀ x : unipotentRadicalSp (wtB n) ℝ, 0 ≤ HarishChandraXi (x.1 * dgR T) ^ (1 + κ) := fun x => Real.rpow_nonneg (xi_nonneg _) _
  have hc : Continuous fun x : unipotentRadicalSp (wtB n) ℝ => HarishChandraXi (x.1 * dgR T) ^ (1 + κ) :=
    (hx.2.2.2.1.comp (continuous_subtype_val.mul continuous_const)).rpow_const fun _ => Or.inr (by linarith)
  have key : ∫⁻ x, ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) ^ (1 + κ)) ∂ν ≤
      ENNReal.ofReal (C1 * |C| * (dhalf (dgR T) * Real.exp (-κ' * ∑ i, |T i|))) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (C1 * Real.exp (-κ' * ∑ i, |T i|)) *
          ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) / σR (x.1 * dgR T) ^ d) ∂ν := by
          refine lintegral_mono fun x => ?_
          have := xi_nonneg (x.1 * dgR T)
          have := one_le_σR (x.1 * dgR T)
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add' ‹_› (by linarith), Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity),
            mul_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_right (h1 x.1 x.2 T) (xi_nonneg _)
      _ ≤ ENNReal.ofReal (C1 * Real.exp (-κ' * ∑ i, |T i|)) * ENNReal.ofReal (|C| * dhalf (dgR T)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact (hC T).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine ⟨⟨hc.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hc.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) key
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {σ : URep H} {N : Subgroup H}
theorem co_cont (u u' : σ.E) : Continuous (σ.co u u') := continuous_const.inner (σ.cont u)
theorem co_mul (u u' : σ.E) (g k : H) : σ.co u u' (g * k) = σ.co (σ.ρ k u) u' g := by
  simp [URep.co]
structure IsUnitaryCharacter (χ : N → ℂ) : Prop where
  cont : Continuous χ
  mul : ∀ a b, χ (a * b) = χ a * χ b
  norm : ∀ a, ‖χ a‖ = 1
theorem IsUnitaryCharacter.ne {χ : N → ℂ} (h : IsUnitaryCharacter χ) (a) : χ a ≠ 0 := fun e => by simpa [e] using h.norm a
def FF (χ : N → ℂ) (u u' : σ.E) (g : H) (a : N) : ℂ := starRingEnd ℂ (σ.co u u' (a.1 * g)) * (χ a)⁻¹
def MatrixCoefficientWhittakerIntegral (ν : Measure N) (χ : N → ℂ) (u u' : σ.E) (g : H) : ℂ := ∫ a, FF χ u u' g a ∂ν
variable {χ : N → ℂ} {ν : Measure N}
theorem norm_ff_eq_norm_co (h : IsUnitaryCharacter χ) (u u' : σ.E) (g a) : ‖FF χ u u' g a‖ = ‖σ.co u u' (a.1 * g)‖ := by
  simp [FF, h.norm]
theorem continuous_twistedMatrixCoefficient (h : IsUnitaryCharacter χ) (u u' : σ.E) {X : Type} [TopologicalSpace X] {f : X → H} {f' : X → N}
    (hf : Continuous f) (hf' : Continuous f') : Continuous fun p => FF χ u u' (f p) (f' p) :=
  (Complex.continuous_conj.comp ((co_cont u u').comp
    ((continuous_subtype_val.comp hf').mul hf))).mul ((h.cont.comp hf').inv₀ fun _ => h.ne _)
theorem continuous_ff (h : IsUnitaryCharacter χ) (u u' : σ.E) (g : H) : Continuous (FF χ u u' g) :=
  continuous_twistedMatrixCoefficient h u u' continuous_const continuous_id
theorem twistedMatrixCoefficient_mul_left (h : IsUnitaryCharacter χ) (u u' : σ.E) (x : N) (g a) :
    FF χ u u' (x.1 * g) a = χ x * FF χ u u' g (a * x) := by
  have := h.ne x; have := h.ne a
  simp only [FF, h.mul, Subgroup.coe_mul, mul_assoc]; field_simp
theorem twistedMatrixCoefficient_mul_right (u u' : σ.E) (g k a) : FF χ u u' (g * k) a = FF χ (σ.ρ k u) u' g a := by
  simp only [FF, ← mul_assoc, co_mul]
theorem WF_right (u u' : σ.E) (g k) : MatrixCoefficientWhittakerIntegral ν χ u u' (g * k) = MatrixCoefficientWhittakerIntegral ν χ (σ.ρ k u) u' g := by
  simp only [MatrixCoefficientWhittakerIntegral, twistedMatrixCoefficient_mul_right]
theorem twistedMatrixCoefficient_sum_smul {ι : Type} [Fintype ι] (c : ι → ℝ) (x : ι → σ.E) (u' g a) :
    FF χ (∑ i, c i • x i) u' g a = ∑ i, (c i : ℂ) * FF χ (x i) u' g a := by
  simp only [FF, URep.co, map_sum, inner_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show c i • x i = (c i : ℂ) • x i from rfl, map_smul, inner_smul_right]
  simp [mul_assoc]
theorem WF_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (x : ι → σ.E) (u' g)
    (h : ∀ i, Integrable (FF χ (x i) u' g) ν) : Integrable (FF χ (∑ i, c i • x i) u' g) ν ∧
    ‖MatrixCoefficientWhittakerIntegral ν χ (∑ i, c i • x i) u' g‖ ≤ ∑ i, |c i| * ‖MatrixCoefficientWhittakerIntegral ν χ (x i) u' g‖ := by
  have e : FF χ (∑ i, c i • x i) u' g = fun a => ∑ i, (c i : ℂ) * FF χ (x i) u' g a :=
    funext fun a => twistedMatrixCoefficient_sum_smul c x u' g a
  refine ⟨by rw [e]; exact integrable_finsetSum _ fun i _ => (h i).const_mul _, ?_⟩
  rw [MatrixCoefficientWhittakerIntegral, e, integral_finsetSum _ fun i _ => (h i).const_mul _]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, MatrixCoefficientWhittakerIntegral]
variable [ν.IsMulRightInvariant]
theorem WF_left (h : IsUnitaryCharacter χ) (u u' : σ.E) (x : N) (g) :
    MatrixCoefficientWhittakerIntegral ν χ u u' (x.1 * g) = χ x * MatrixCoefficientWhittakerIntegral ν χ u u' g := by
  simp only [MatrixCoefficientWhittakerIntegral, twistedMatrixCoefficient_mul_left h, integral_const_mul]
  rw [integral_mul_right_eq_self (FF χ u u' g) x]
theorem integrable_ff_mul_left (h : IsUnitaryCharacter χ) {u u' : σ.E} (x : N) {g} (hi : Integrable (FF χ u u' g) ν) :
    Integrable (FF χ u u' (x.1 * g)) ν := by
  rw [show FF χ u u' (x.1 * g) = _ from funext (twistedMatrixCoefficient_mul_left h u u' x g)]
  exact (hi.comp_mul_right x).const_mul _
theorem WF_step [SFinite ν] (h : IsUnitaryCharacter χ) {u u' v : σ.E} {g : H} {γ : ℝ → H} {η : ℝ → N}
    (hγ : Continuous γ) (h0 : γ 0 = 1) (e : ∀ r, g * γ r = (η r).1 * g)
    (hd : ∀ r, HasDerivAt (fun r => σ.ρ (γ r) u) (σ.ρ (γ r) v) r)
    (iu : Integrable (FF χ u u' g) ν) (iv : Integrable (FF χ v u' g) ν) {s : ℝ} (hs : χ (η s) = -1) :
    ‖MatrixCoefficientWhittakerIntegral ν χ u u' g‖ ≤ |s| * ‖MatrixCoefficientWhittakerIntegral ν χ v u' g‖ := by
  have c2 : Continuous fun p : ℝ × N => FF χ v u' (g * γ p.1) p.2 :=
    continuous_twistedMatrixCoefficient h v u' (continuous_const.mul (hγ.comp continuous_fst)) continuous_snd
  have k1 : ∀ a, ∫ r in (0 : ℝ)..s, FF χ v u' (g * γ r) a = FF χ u u' (g * γ s) a - FF χ u u' g a := by
    intro a
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := fun r => FF χ u u' (g * γ r) a) (f' := fun r => FF χ v u' (g * γ r) a) (fun r _ => ?_)
      ((continuous_twistedMatrixCoefficient h v u' (continuous_const.mul hγ) continuous_const).intervalIntegrable _ _)
    · simpa [h0] using this
    simp only [twistedMatrixCoefficient_mul_right]
    refine HasDerivAt.mul_const ?_ _
    let l : σ.E →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L
      (((innerSL ℂ u') ∘L (σ.ρ (a.1 * g)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ)
    exact l.hasFDerivAt.comp_hasDerivAt r (hd r)
  have k2 : Integrable (Function.uncurry fun r a => FF χ v u' (g * γ r) a)
      ((volume.restrict (Set.uIoc 0 s)).prod ν) := by
    refine (integrable_prod_iff c2.aestronglyMeasurable).2 ⟨Eventually.of_forall fun r => ?_, ?_⟩
    · simp only [e]; exact integrable_ff_mul_left h _ iv
    · have : ∀ r, ∫ a, ‖FF χ v u' (g * γ r) a‖ ∂ν = ∫ a, ‖FF χ v u' g a‖ ∂ν := fun r => by
        simp only [e, twistedMatrixCoefficient_mul_left h, norm_mul, h.norm, one_mul]
        exact integral_mul_right_eq_self (fun a => ‖FF χ v u' g a‖) _
      simp only [this]
      exact integrableOn_const (by simp [Set.uIoc])
  have k3 := intervalIntegral_integral_swap k2
  simp only [k1] at k3
  rw [integral_sub (by rw [e]; exact integrable_ff_mul_left h _ iu) iu] at k3
  change ∫ r in (0 : ℝ)..s, MatrixCoefficientWhittakerIntegral ν χ v u' (g * γ r) = MatrixCoefficientWhittakerIntegral ν χ u u' (g * γ s) - MatrixCoefficientWhittakerIntegral ν χ u u' g at k3
  simp only [e, WF_left h, hs] at k3
  have k4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun r => χ (η r) * MatrixCoefficientWhittakerIntegral ν χ v u' g) (C := ‖MatrixCoefficientWhittakerIntegral ν χ v u' g‖) fun r _ => by simp [h.norm]
  rw [k3, show -1 * MatrixCoefficientWhittakerIntegral ν χ u u' g - MatrixCoefficientWhittakerIntegral ν χ u u' g = -(2 * MatrixCoefficientWhittakerIntegral ν χ u u' g) by ring] at k4
  simp only [norm_neg, norm_mul, Complex.norm_ofNat, sub_zero] at k4
  nlinarith [norm_nonneg (MatrixCoefficientWhittakerIntegral ν χ u u' g)]
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {n : ℕ}
theorem diag_ne {R : Type} [Field R] {t : GL (Fin n) R} (ht : IsDiag' t) (i) : t.val i i ≠ 0 := fun h => by
  have := congrFun (congrFun t.mul_inv i) i
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => by rw [ht i j hj.symm, zero_mul]) (by simp), h] at this
  simp at this
theorem diag_eq {R : Type} [Field R] {t : GL (Fin n) R} (ht : IsDiag' t) :
    t = dg fun i => Units.mk0 (t.val i i) (diag_ne ht i) := by
  ext i j; by_cases h : i = j
  · simp [diagonalGL_val, h]
  · simp [diagonalGL_val, h, ht i j h]
theorem exists_iwasawa_of_isDiag {t : GL (Fin n) ℝ} (ht : IsDiag' t) : ∃ T, ∃ ε ∈ Kre n, mS t = dgR T * ε ∧
    ∀ i, |t.val i i| = Real.exp (T i) := by
  have h0 := diag_ne ht
  have e : ∀ i, Real.exp (Real.log |t.val i i|) = |t.val i i| := fun i => Real.exp_log (abs_pos.2 (h0 i))
  refine ⟨fun i => Real.log |t.val i i|, mS (dg fun i => Units.mk0 (t.val i i / |t.val i i|)
    (div_ne_zero (h0 i) (abs_ne_zero.2 (h0 i)))), ?_, ?_, fun i => (e i).symm⟩
  · rw [mem_Kre, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    have : ∀ i, |t.val i i| * |t.val i i| = t.val i i * t.val i i := fun i => abs_mul_abs_self _
    simp only [diagonal_transpose, diagonal_mul_diagonal, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← diagonal_one]
    congr 2 <;> ext i <;> simp [div_mul_div_comm, this, h0]
  · rw [dgR, ← siegelLevi_mul, ← diagonalGL_mul₂]; congr 1
    refine (diag_eq ht).trans ?_
    congr 1; ext i
    have := abs_ne_zero.2 (h0 i)
    simp only [Units.val_mk0, Pi.mul_apply, Units.val_mul, e]; field_simp
theorem iwasawa_decomposition_sp_real (g : Sp n ℝ) : ∃ x : unipotentRadicalSp (wtB n) ℝ, ∃ T, ∃ k ∈ Kre n, g = x.1 * (dgR T * k) := by
  obtain ⟨ν, t, k, h1, h2, h3, h4⟩ := iwasawa_real g.2
  obtain ⟨x, hx, e⟩ := borel_of_rows g.2 h3.1 ν t h1 h4
  obtain ⟨y, hy, rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hx
  obtain ⟨T, ε, hε, e', -⟩ := exists_iwasawa_of_isDiag h2
  refine ⟨⟨y, hy⟩, T, ε * ⟨k, h3.1⟩, mul_mem hε (inRealMaxCompactSp_iff.1 h3), ?_⟩
  rw [← mul_assoc (dgR T), ← e', ← mul_assoc]; exact Subtype.ext e
def BB (κ' : ℝ) (T : Fin n → ℝ) : ℝ := dhalf (dgR T) * Real.exp (-κ' * ∑ i, |T i|)
theorem zero_le_bb (κ' : ℝ) (T : Fin n → ℝ) : 0 ≤ BB κ' T := mul_nonneg (dhalf_nonneg _) (Real.exp_pos _).le
def Dec (σ : URep (Sp n ℝ)) (κ : ℝ) : Prop := ∀ u u', σ.IsKFiniteVector (Kre n) u → σ.IsKFiniteVector (Kre n) u' →
  ∃ C, ∀ g, ‖σ.co u u' g‖ ≤ C * HarishChandraXi g ^ (1 + κ)
variable {σ : URep (Sp n ℝ)} {κ κ' : ℝ} {ν : Measure (unipotentRadicalSp (wtB n) ℝ)} [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {χ : unipotentRadicalSp (wtB n) ℝ → ℂ} {u u' : σ.E}
theorem xi_K (hx : InXi n) (g : Sp n ℝ) {k} (hk : k ∈ Kre n) : HarishChandraXi (g * k) = HarishChandraXi g := by
  simpa using hx.2.2.2.2.1 1 (one_mem _) k hk g
theorem xi_int' (hk : KostantConvexity n) (hx : InXi n) (h : 0 < κ) (g : Sp n ℝ) :
    Integrable (fun a : unipotentRadicalSp (wtB n) ℝ => HarishChandraXi (a.1 * g) ^ (1 + κ)) ν := by
  obtain ⟨x, T, k, hk', rfl⟩ := iwasawa_decomposition_sp_real g
  obtain ⟨C, -, hC⟩ := xi_int hk hx le_rfl h ν
  refine ((hC T).1.comp_mul_right x).congr (Eventually.of_forall fun a => ?_)
  simp only [← mul_assoc, xi_K hx _ hk', Subgroup.coe_mul]
theorem integrable_twistedMatrixCoefficient (hk : KostantConvexity n) (hx : InXi n) (h : 0 < κ) (hd : Dec σ κ) (hχ : IsUnitaryCharacter χ)
    (hu : σ.IsKFiniteVector (Kre n) u) (hu' : σ.IsKFiniteVector (Kre n) u') (g) : Integrable (FF χ u u' g) ν := by
  obtain ⟨C, hC⟩ := hd u u' hu hu'
  exact ((xi_int' hk hx h g).const_mul C).mono' (continuous_ff hχ u u' g).aestronglyMeasurable
    (Eventually.of_forall fun a => by rw [norm_ff_eq_norm_co hχ]; exact hC _)
theorem WF_cont (hk : KostantConvexity n) (hx : InXi n) (h : 0 < κ) (hd : Dec σ κ) (hχ : IsUnitaryCharacter χ)
    (hu : σ.IsKFiniteVector (Kre n) u) (hu' : σ.IsKFiniteVector (Kre n) u') : Continuous (MatrixCoefficientWhittakerIntegral ν χ u u') := by
  obtain ⟨C, hC⟩ := hd u u' hu hu'
  obtain ⟨Ω, hΩ, h1⟩ := exists_compact_mem_nhds (1 : Sp n ℝ)
  obtain ⟨C', hC'⟩ := hx.2.2.2.2.2 Ω hΩ
  refine continuous_iff_continuousAt.2 fun g₀ => continuousAt_of_dominated
    (bound := fun a => |C| * |C'| ^ (1 + κ) * HarishChandraXi (a.1 * g₀) ^ (1 + κ))
    (Eventually.of_forall fun g => (continuous_ff hχ u u' g).aestronglyMeasurable) ?_
    ((xi_int' hk hx h g₀).const_mul _) (Eventually.of_forall fun a =>
      (continuous_twistedMatrixCoefficient hχ u u' continuous_id continuous_const).continuousAt)
  have : ∀ᶠ g in 𝓝 g₀, g₀⁻¹ * g ∈ Ω :=
    (continuous_const_mul g₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using h1)
  refine this.mono fun g hg => Eventually.of_forall fun a => ?_
  have h2 := hC' (a.1 * g₀) _ hg
  rw [mul_assoc, mul_inv_cancel_left] at h2
  have := xi_nonneg (a.1 * g); have := xi_nonneg (a.1 * g₀)
  rw [norm_ff_eq_norm_co hχ, mul_assoc, ← Real.mul_rpow (abs_nonneg _) this]
  refine (hC _).trans ?_
  gcongr
  · exact le_abs_self _
  · exact h2.trans (by gcongr; exact le_abs_self _)
theorem norm_matrixCoefficientWhittakerIntegral_le (hk : KostantConvexity n) (hx : InXi n) (h0 : 0 ≤ κ') (h : κ' < κ) (hd : Dec σ κ) (hχ : IsUnitaryCharacter χ)
    (hu : σ.IsKFiniteVector (Kre n) u) (hu' : σ.IsKFiniteVector (Kre n) u') :
    ∃ C, 0 ≤ C ∧ ∀ T, ∀ k ∈ Kre n, ‖MatrixCoefficientWhittakerIntegral ν χ u u' (dgR T * k)‖ ≤ C * BB κ' T := by
  obtain ⟨C, hC⟩ := hd u u' hu hu'
  obtain ⟨C', p, hC'⟩ := xi_int hk hx h0 h ν
  refine ⟨|C| * C', by positivity, fun T k hk' => ?_⟩
  refine (norm_integral_le_of_norm_le ((hC' T).1.const_mul |C|) (Eventually.of_forall fun a => ?_)).trans ?_
  · rw [norm_ff_eq_norm_co hχ, ← xi_K hx _ hk', mul_assoc]
    exact (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (xi_nonneg _) _))
  · rw [integral_const_mul, mul_assoc]; gcongr; exact (hC' T).2
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {m : ℕ}
def LastDiagonalSymMatrix (m : ℕ) (r : ℝ) : Sym (m + 1) ℝ := ⟨diagonal (Pi.single (Fin.last m) r), isSymm_diagonal _⟩
theorem es_map_add (r s : ℝ) : LastDiagonalSymMatrix m (r + s) = LastDiagonalSymMatrix m r + LastDiagonalSymMatrix m s := Subtype.ext (by
  simp [LastDiagonalSymMatrix, Pi.single_add, diagonal_add])
def ZZ (m : ℕ) : Mat (m + 1) ℝ := fromBlocks 0 (LastDiagonalSymMatrix m 1).1 0 0
theorem nS_es_val (r : ℝ) : (nS (LastDiagonalSymMatrix m r)).val = 1 + r • ZZ m := by
  rw [siegelUnipotent_val, ← fromBlocks_one, ZZ, fromBlocks_smul, fromBlocks_add]
  simp [LastDiagonalSymMatrix, ← diagonal_smul, ← Pi.single_smul]
theorem diagonal_mul_unipotent_lastDiagonalSymMatrix (T : Fin (m + 1) → ℝ) (r : ℝ) :
    dgR T * nS (LastDiagonalSymMatrix m r) = nS (LastDiagonalSymMatrix m (r * Real.exp (T (Fin.last m)) ^ 2)) * dgR T := by
  rw [dgR, siegelLevi_mul_siegelUnipotent]; congr 2
  refine Subtype.ext ?_
  simp only [symCongruence, LastDiagonalSymMatrix, diagonalGL_val, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; ext i; by_cases h : i = Fin.last m
  · simp [h]; ring
  · simp [h]
theorem characterArgument_lastDiagonalSymMatrix (r : ℝ) : genericCharacterArg 2⁻¹ (nS (LastDiagonalSymMatrix m r)) = r / 2 := by
  rw [genericCharacterArg_siegelUnipotent, eA_succ_eq_single_last]; simp [LastDiagonalSymMatrix]; ring
def realUnipotentCharacter {n : ℕ} (α : ℝ) (a : unipotentRadicalSp (wtB n) ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α * genericCharacterArg 2⁻¹ a.1 : ℝ))
theorem realUnipotentCharacter_universalChar {n : ℕ} (α : ℝ) : IsUnitaryCharacter (realUnipotentCharacter (n := n) α) where
  cont := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_genericCharacterArg _).comp continuous_subtype_val))))
  mul a b := by
    simp only [realUnipotentCharacter, Subgroup.coe_mul, genericCharacterArg_mul _ a.2 b.2, ← Complex.exp_add]; congr 1; push_cast; ring
  norm a := by simp [realUnipotentCharacter, Complex.norm_exp]
variable {σ : URep (Sp (m + 1) ℝ)} {κ κ' α : ℝ} {ν : Measure (unipotentRadicalSp (wtB (m + 1)) ℝ)} [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {u u' : σ.E}
theorem WF_bd (hk : KostantConvexity (m + 1)) (hx : InXi (m + 1)) (hf : InKFin (m + 1)) (h0 : 0 ≤ κ') (h : κ' < κ)
    (hd : Dec σ κ) (hα : α ≠ 0) (hu' : σ.IsKFiniteVector (Kre (m + 1)) u') (j : ℕ) : ∀ u, σ.IsKFiniteVector (Kre (m + 1)) u →
    ∃ C, 0 ≤ C ∧ ∀ T, ∀ k ∈ Kre (m + 1), Real.exp (T (Fin.last m)) ^ (2 * j) *
      ‖MatrixCoefficientWhittakerIntegral ν (realUnipotentCharacter α) u u' (dgR T * k)‖ ≤ C * BB κ' T := by
  have hχ := realUnipotentCharacter_universalChar (n := m + 1) α
  have hκ := h0.trans_lt h
  induction j with
  | zero => intro u hu; simpa using norm_matrixCoefficientWhittakerIntegral_le hk hx h0 h hd hχ hu hu'
  | succ j ih =>
  intro u hu
  obtain ⟨⟨D, hD, hD'⟩, -⟩ := hf σ u hu
  let ι := Fin (m + 1) ⊕ Fin (m + 1)
  let b : ι × ι → ι → ι → ℝ := fun p => Pi.single p.1 (Pi.single p.2 1)
  choose C p hC using fun q : ι × ι => ih (D (b q)) (hD _)
  obtain ⟨c, hc, hK⟩ := K_bdd (m + 1)
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hZ := mnorm_nonneg' (ZZ m)
  have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => p q
  refine ⟨|α|⁻¹ * (M * (M * (c * matrixEntrySupNorm (ZZ m)) * c) * ∑ q, C q), by positivity, fun T k hk' => ?_⟩
  set y := Real.exp (T (Fin.last m))
  have hy : 0 < y := Real.exp_pos _
  let X : Mat (m + 1) ℝ := (k⁻¹).val * ZZ m * k.val
  let γ : ℝ → Sp (m + 1) ℝ := fun r => k⁻¹ * nS (LastDiagonalSymMatrix m r) * k
  have g0 : γ 0 = 1 := by simp [γ, show LastDiagonalSymMatrix m 0 = 0 from Subtype.ext (by simp [LastDiagonalSymMatrix])]
  have gv : ∀ r, (γ r).val = 1 + r • X := fun r => by
    have : (k⁻¹).val * k.val = 1 := by rw [← Submonoid.coe_mul]; simp
    simp only [γ, X, Submonoid.coe_mul, nS_es_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, this,
      Matrix.mul_smul, Matrix.smul_mul]
  have gc : Continuous γ := continuous_symplectic_of_entries fun i j => by simp only [gv, Matrix.add_apply, Matrix.smul_apply]; fun_prop
  have ga : ∀ r s, γ (r + s) = γ r * γ s := fun r s => by simp [γ, es_map_add, siegelUnipotent_add₂, mul_assoc]
  have d0 := hD' γ (fun i j => X i j) g0 (by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    simp only [gv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X i j)).const_add ((1 : Mat (m + 1) ℝ) i j))
  have d1 : ∀ r, HasDerivAt (fun r => σ.ρ (γ r) u) (σ.ρ (γ r) (D fun i j => X i j)) r := fun r => by
    have a1 : HasDerivAt (fun s => σ.ρ (γ (s - r)) u) (D fun i j => X i j) r :=
      HasDerivAt.comp_sub_const r r (by simpa using d0)
    have a2 := ((σ.ρ (γ r)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt r a1
    have a3 : (fun s => σ.ρ (γ s) u) = fun s => σ.ρ (γ r) (σ.ρ (γ (s - r)) u) := funext fun s => by
      change _ = (σ.ρ (γ r) * σ.ρ (γ (s - r))) u
      rw [← map_mul, ← ga]; simp
    rw [a3]; exact a2
  have eX : (D fun i j => X i j) = ∑ q : ι × ι, X q.1 q.2 • D (b q) := by
    simp only [← map_smul, ← map_sum]; congr 1
    ext i j
    simp [b, Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, ite_apply]
  have bX : ∀ i j, |X i j| ≤ M * (M * (c * matrixEntrySupNorm (ZZ m)) * c) := fun i j => by
    have := mnorm_nonneg' k.val
    have := mnorm_nonneg' (k⁻¹).val
    refine (le_mnorm X i j).trans ((mnorm_mul_le _ _).trans ?_)
    gcongr
    · exact (mnorm_mul_le _ _).trans (by gcongr; exact hK _ (inv_mem hk'))
    · exact hK _ hk'
  have st := WF_step (ν := ν) hχ (u' := u') (g := dgR T * k) (η := fun r => ⟨nS (LastDiagonalSymMatrix m (r * y ^ 2)), siegelUnipotent_mem_unipotentRadical_wtB _⟩)
    gc g0 (fun r => by simp only [γ, ← mul_assoc, mul_inv_cancel_right, diagonal_mul_unipotent_lastDiagonalSymMatrix]; rfl) d1
    (integrable_twistedMatrixCoefficient hk hx hκ hd hχ hu hu' _) (integrable_twistedMatrixCoefficient hk hx hκ hd hχ (hD _) hu' _) (s := (α * y ^ 2)⁻¹) (by
      rw [realUnipotentCharacter, characterArgument_lastDiagonalSymMatrix, show α * ((α * y ^ 2)⁻¹ * y ^ 2 / 2) = 1 / 2 by field_simp,
        ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring)
  have sm := (WF_sum (ν := ν) (χ := realUnipotentCharacter α) (fun q : ι × ι => X q.1 q.2) (fun q => D (b q)) u' (dgR T * k)
    fun q => integrable_twistedMatrixCoefficient hk hx hκ hd hχ (hD _) hu' _).2
  rw [← eX] at sm
  calc _ ≤ y ^ (2 * (j + 1)) * (|(α * y ^ 2)⁻¹| * ∑ q : ι × ι, |X q.1 q.2| *
        ‖MatrixCoefficientWhittakerIntegral ν (realUnipotentCharacter α) (D (b q)) u' (dgR T * k)‖) := by gcongr; exact st.trans (by gcongr)
    _ = |α|⁻¹ * ∑ q : ι × ι, |X q.1 q.2| * (y ^ (2 * j) * ‖MatrixCoefficientWhittakerIntegral ν (realUnipotentCharacter α) (D (b q)) u' (dgR T * k)‖) := by
      have := abs_pos.2 hα
      rw [abs_inv, abs_mul, abs_of_pos (pow_pos hy 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp; ring
    _ ≤ |α|⁻¹ * ∑ q : ι × ι, M * (M * (c * matrixEntrySupNorm (ZZ m)) * c) * (C q * BB κ' T) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
      exact mul_le_mul (bX _ _) (hC q T k hk') (by positivity) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
open Classical in
theorem realTorusDecayBound_of_whittakerIntegral (hk : KostantConvexity (m + 1)) (hx : InXi (m + 1)) (hf : InKFin (m + 1)) (hκ : 0 < κ)
    (hd : Dec σ κ) (hα : α ≠ 0) (hu : σ.IsKFiniteVector (Kre (m + 1)) u) (hu' : σ.IsKFiniteVector (Kre (m + 1)) u')
    {w : Mat (m + 1) ℝ → ℂ} (hw : ∀ g : Sp (m + 1) ℝ, w g.val = MatrixCoefficientWhittakerIntegral ν (realUnipotentCharacter α) u u' g) : RealTorusDecayBound w κ := by
  have hχ := realUnipotentCharacter_universalChar (n := m + 1) α
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    ((WF_cont (ν := ν) hk hx hκ hd hχ hu hu').congr fun g => (hw g).symm), fun κ' h A' => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (A' / 2)
  obtain ⟨C0, p0, h0⟩ := norm_matrixCoefficientWhittakerIntegral_le (ν := ν) hk hx (le_max_right κ' 0) (max_lt h hκ) hd hχ hu hu'
  obtain ⟨C, p, h1⟩ := WF_bd (ν := ν) hk hx hf (le_max_right κ' 0) (max_lt h hκ) hd hα hu' j u hu
  refine ⟨2 ^ (2 * j - 1) * (C0 + C), fun x t k hx' ht hk' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hx'
  obtain ⟨T, ε, hε, e, et⟩ := exists_iwasawa_of_isDiag ht
  have hk2 : ε * ⟨k, hk'.1⟩ ∈ Kre (m + 1) := mul_mem hε (inRealMaxCompactSp_iff.1 hk')
  have e1 : y.val * siegelLeviBlockMatrix t * k = ((⟨y, hy⟩ : unipotentRadicalSp _ ℝ).1 * (dgR T * (ε * ⟨k, hk'.1⟩))).val := by
    rw [← mul_assoc (dgR T), ← e, ← mul_assoc]; rfl
  have e2 : ‖lastBasisVector (m + 1) ℝ ᵥ* t.val‖ = Real.exp (T (Fin.last m)) := by
    have : lastBasisVector (m + 1) ℝ ᵥ* t.val = Pi.single (Fin.last m) (t.val (Fin.last m) (Fin.last m)) := by
      rw [eVec_eq, eA_succ_eq_single_last]; ext i
      by_cases h : i = Fin.last m
      · simp [h]
      · simp [h, ht _ _ (Ne.symm h)]
    rw [this, Pi.norm_single, Real.norm_eq_abs, et]
  have e3 : BB (max κ' 0) T ≤ (∏ i : Fin (m + 1), |t.val i i| ^ (m + 1 - (i : ℕ))) *
      ∏ i, min |t.val i i| |t.val i i|⁻¹ ^ κ' := by
    simp only [et, BB, ← modulusHalf_realDiagonalTorus]
    refine mul_le_mul_of_nonneg_left ?_ (dhalf_nonneg _)
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [← Real.exp_neg, ← Real.exp_monotone.map_min, ← Real.exp_mul, Real.exp_le_exp,
      show min (T i) (-T i) = -|T i| by rw [abs_eq_max_neg, ← min_neg_neg, neg_neg, min_comm]]
    nlinarith [abs_nonneg (T i), le_max_left κ' 0]
  rw [e1, hw, WF_left hχ, norm_mul, hχ.norm, one_mul, e2, mul_assoc (_ * (C0 + C))]
  have h0 := h0 T _ hk2; have h1 := h1 T _ hk2
  set z := Real.exp (T (Fin.last m))
  have hz : 0 < z := Real.exp_pos _
  have := zero_le_bb (max κ' 0) T
  set W := ‖MatrixCoefficientWhittakerIntegral ν (realUnipotentCharacter α) u u' (dgR T * (ε * ⟨k, hk'.1⟩))‖
  have hW : 0 ≤ W := norm_nonneg _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc W * (1 + z) ^ A' ≤ W * (1 + z) ^ (2 * j) := by
        rw [← Real.rpow_natCast]; gcongr
        · linarith
        · push_cast; linarith
    _ ≤ W * (2 ^ (2 * j - 1) * (1 ^ (2 * j) + z ^ (2 * j))) := by gcongr; exact add_pow_le zero_le_one hz.le _
    _ = 2 ^ (2 * j - 1) * (W + z ^ (2 * j) * W) := by ring
    _ ≤ 2 ^ (2 * j - 1) * (C0 * BB (max κ' 0) T + C * BB (max κ' 0) T) := by gcongr
    _ = 2 ^ (2 * j - 1) * (C0 + C) * BB (max κ' 0) T := by ring
    _ ≤ _ := by gcongr
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] {σ : URep H}
  {N : Subgroup H} {χ : N → ℂ} {ν : Measure N} [IsFiniteMeasureOnCompacts ν] {u u' : σ.E}
theorem WF_cont_cpt (hN : IsClosed (N : Set H)) (hχ : IsUnitaryCharacter χ) (hs : HasCompactSupport (σ.co u u')) :
    Continuous (MatrixCoefficientWhittakerIntegral ν χ u u') := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨Ω, hΩ, h1⟩ := exists_compact_mem_nhds g₀
  have hK : IsCompact (Subtype.val ⁻¹' ((fun p : H × H => p.1 * p.2⁻¹) '' (tsupport (σ.co u u') ×ˢ Ω)) : Set N) :=
    hN.isClosedEmbedding_subtypeVal.isCompact_preimage ((hs.isCompact.prod hΩ).image (by fun_prop))
  refine (continuousOn_integral_of_compact_support (μ := ν) (f := fun g a => FF χ u u' g a) (s := Ω) hK
    (continuous_twistedMatrixCoefficient hχ u u' continuous_fst continuous_snd).continuousOn fun g a hg ha => ?_).continuousAt h1
  rw [← norm_eq_zero, norm_ff_eq_norm_co hχ, norm_eq_zero]
  by_contra h
  exact ha ⟨(a.1 * g, g), ⟨subset_tsupport _ h, hg⟩, by simp⟩
theorem WF_ne (hχ : IsUnitaryCharacter χ) {g} (h : MatrixCoefficientWhittakerIntegral ν χ u u' g ≠ 0) : ∃ a : N, a.1 * g ∈ tsupport (σ.co u u') := by
  by_contra h'
  refine h (integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_))
  rw [Pi.zero_apply, ← norm_eq_zero, norm_ff_eq_norm_co hχ, norm_eq_zero]
  by_contra h
  exact h' ⟨a, subset_tsupport _ h⟩
end gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {σ : URep (Sp n (Fv F v))}
  {χ : unipotentRadicalSp (wtB n) (Fv F v) → ℂ} {ν : Measure (unipotentRadicalSp (wtB n) (Fv F v))} [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {u u' : σ.E}
theorem w2fin (hχ : IsUnitaryCharacter χ) (hs : HasCompactSupport (σ.co u u')) {w : Mat n (Fv F v) → ℂ}
    (hw : ∀ g : Sp n (Fv F v), w g.val = MatrixCoefficientWhittakerIntegral ν χ u u' g) : LocalWhittakerBound w := by
  have hc : Continuous (MatrixCoefficientWhittakerIntegral ν χ u u') := WF_cont_cpt (unipotentRadicalSp_closed _) hχ hs
  refine ⟨continuousOn_iff_continuous_domRestrict.2 (hc.congr fun g => (hw g).symm), ?_⟩
  have hm : Continuous fun k : Sp n (Fv F v) => matrixEntrySupNorm k.val :=
    mnorm_cont.comp (continuous_subtype_val (p := fun g => g ∈ Sp n (Fv F v)))
  obtain ⟨c, hb⟩ := ((hs.isCompact.prod (isCompact_integralSp (n := n) (v := v))).image
    (f := fun p => p.1 * p.2⁻¹) (by fun_prop)).bddAbove_image hm.continuousOn
  have hK : IsCompact {g : Sp n (Fv F v) | matrixEntrySupNorm g.val ≤ |c|} := by
    have h := (isClosedEmbedding_symplectic_val (n := n) (A := Fv F v)).isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : Fv F v) |c|)
    refine h.of_isClosed_subset (isClosed_le hm continuous_const) fun k hk i _ j _ => ?_
    exact mem_closedBall_zero_iff.2 ((le_mnorm _ i j).trans hk)
  obtain ⟨c', hb'⟩ := ((hK.prod (isCompact_integralSp (n := n) (v := v))).image
    (f := fun p => p.1 * p.2) (by fun_prop)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max |c| |c'|, fun x t k hx ht hk => ?_⟩
  obtain ⟨y, hy, rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hx
  have hk2 : (⟨k, hk.1⟩ : Sp n (Fv F v)) ∈ Kv n v := mem_integralSp_iff.2 hk.2
  have e1 : y.val * siegelLeviBlockMatrix t * k = ((⟨y, hy⟩ : unipotentRadicalSp _ (Fv F v)).1 * (mS t * ⟨k, hk.1⟩)).val := by
    rw [← mul_assoc]; rfl
  rw [e1, hw, WF_left hχ, norm_mul, hχ.norm, one_mul]
  have key : MatrixCoefficientWhittakerIntegral ν χ u u' (mS t * ⟨k, hk.1⟩) ≠ 0 → ∀ i, ‖t.val i i‖ ≤ |c| ∧ ‖t.val i i‖⁻¹ ≤ |c| := fun h i => by
    obtain ⟨a, ha⟩ := WF_ne hχ h
    have h1 : matrixEntrySupNorm (a.1 * mS t).val ≤ |c| :=
      (hb ⟨_, ⟨(_, _), ⟨ha, hk2⟩, by simp [mul_assoc]⟩, rfl⟩).trans (le_abs_self _)
    have h2 := mem_unipotentRadicalSp.1 a.2
    rw [diag_eq ht, Submonoid.coe_mul, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose,
      fromBlocks_diagonal] at h1
    constructor
    · simpa [h2 _ _ le_rfl] using (le_mnorm _ (Sum.inl i) (Sum.inl i)).trans h1
    · simpa [h2 _ _ le_rfl] using (le_mnorm _ (Sum.inr i) (Sum.inr i)).trans h1
  refine ⟨?_, fun h i => ⟨(key (right_ne_zero_of_mul h) i).1.trans (le_max_left _ _),
    (key (right_ne_zero_of_mul h) i).2.trans (le_max_left _ _)⟩⟩
  by_cases h : MatrixCoefficientWhittakerIntegral ν χ u u' (mS t * ⟨k, hk.1⟩) = 0
  · rw [h, norm_zero]; positivity
  refine ((hb' _ ⟨(mS t, _), ⟨?_, hk2⟩, rfl⟩).trans (le_abs_self _)).trans (le_max_right _ _)
  refine (mnorm_le_iff (abs_nonneg _)).2 fun i j => ?_
  rw [diag_eq ht, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose, fromBlocks_diagonal, diagonal_apply]
  split_ifs
  · rcases i with i | i
    · simpa using (key h i).1
    · simpa using (key h i).2
  · simp
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open NumberField MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics HeightCountXiIntegral
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ}
def HeightCountXiIntegral.localUnipotentCharacter (ψ : GlobalAddCharacter F S0) (n : ℕ) (v : S0) (a : unipotentRadicalSp (wtB n) (Fv F v.1)) : ℂ := ψ.ψS v (genericCharacterArg 2⁻¹ a.1)
theorem HeightCountXiIntegral.localUnipotentCharacter_universalChar (v : S0) : IsUnitaryCharacter (localUnipotentCharacter ψ n v) where
  cont := continuous_subtype_val.comp ((ψ.cont v).comp ((continuous_genericCharacterArg _).comp continuous_subtype_val))
  mul a b := by
    simp only [localUnipotentCharacter, Subgroup.coe_mul, genericCharacterArg_mul _ a.2 b.2, AddChar.map_add_eq_mul, Circle.coe_mul]
  norm a := Circle.norm_coe _
theorem HeightCountXiIntegral.realWhittaker_eq_matrixCoefficientWhittakerIntegral (t : TestVec σ0) (w) (g : Sp n ℝ) :
    t.wre ψ w g.val = MatrixCoefficientWhittakerIntegral (haarAny _) (realUnipotentCharacter (ψ.α w)) (t.u w) (t.u' w) g := dif_pos g.2
theorem HeightCountXiIntegral.wS_eq_wf (t : TestVec σ0) (v) (g : Sp n (Fv F v.1)) :
    t.wS ψ v g.val = MatrixCoefficientWhittakerIntegral (haarAny _) (localUnipotentCharacter ψ n v) (t.x v) (t.x' v) g := dif_pos g.2
theorem HeightCountXiIntegral.exists_haar_eq_smul_pi_prod_pi (n : ℕ) : ∃ c : NNReal, haarAny (SAdicSymplecticGroup F S0 n) =
    c • (Measure.pi fun _ => haarAny _).prod (Measure.pi fun _ => haarAny _) :=
  let ⟨c, _, e⟩ := haar_localProductGroup_eq_smul_prod (haarAny (SAdicSymplecticGroup F S0 n)) (fun _ => haarAny _) (fun _ => haarAny _); ⟨c, e⟩
theorem HeightCountXiIntegral.integrable_mR (hx : InXi n) (h1 : 1 < κ) (t : TestVec σ0) :
    Integrable t.mR (haarAny (SAdicSymplecticGroup F S0 n)) := by
  obtain ⟨c, e⟩ := exists_haar_eq_smul_pi_prod_pi (F := F) (S0 := S0) n
  have a1 : ∀ w, Integrable ((σ0.re w).co (t.u w) (t.u' w)) (haarAny _) := fun w => by
    obtain ⟨C, hC⟩ := σ0.decay w _ _ (t.hu w).1 (t.hu w).2
    refine ((hx.2.2.1 _ inferInstance (κ - 1) (by linarith)).const_mul C).mono'
      (co_cont _ _).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [show 2 + (κ - 1) = 1 + κ by ring]; exact hC g
  have a2 : ∀ v, Integrable ((σ0.fin v).co (t.x v) (t.x' v)) (haarAny _) := fun v =>
    (co_cont _ _).integrable_of_hasCompactSupport (σ0.sc v _ _ (t.hx v).1 (t.hx v).2)
  have a3 := (Integrable.fintype_prod_dep a1).mul_prod (Integrable.fintype_prod_dep a2)
  have a4 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp a3
  rw [e]
  refine Integrable.smul_measure_nnreal (a4.congr (Eventually.of_forall fun g => ?_))
  simp [TestVec.mR]
theorem testWhittakerDecay_holds : TestWhittakerDecayObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I _ hκ t
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 < κ := lt_of_le_of_lt (by exact_mod_cast hn) hκ
  have h0 : 0 < κ := by linarith
  have i1 := I.meas.2.2.2.2.2.1 (wtB (n + 1)) (haarAny _) inferInstance
  have i2 := fun v : S0 => I.meas.2.2.2.2.2.2.1 (wtB (n + 1)) v.1 (haarAny _) inferInstance
  refine ⟨fun w => realTorusDecayBound_of_whittakerIntegral I.kostant I.xi I.kFinite₂ h0 (σ0.decay w) (ψ.neR w) (t.hu w).1 (t.hu w).2 (realWhittaker_eq_matrixCoefficientWhittakerIntegral t w),
    fun v => w2fin (localUnipotentCharacter_universalChar v) (σ0.sc v _ _ (t.hx v).1 (t.hx v).2) (wS_eq_wf t v), ?_, ?_, fun x hx g => ?_⟩
  · unfold semilocalProductFunction
    simp only [realWhittaker_eq_matrixCoefficientWhittakerIntegral, wS_eq_wf]
    refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun v _ => ?_)
    · exact (WF_cont I.kostant I.xi h0 (σ0.decay w) (realUnipotentCharacter_universalChar _) (t.hu w).1 (t.hu w).2).comp
        ((continuous_apply w).comp continuous_fst)
    · exact (WF_cont_cpt (unipotentRadicalSp_closed _) (localUnipotentCharacter_universalChar v) (σ0.sc v _ _ (t.hx v).1 (t.hx v).2)).comp
        ((continuous_apply v).comp continuous_snd)
  · exact integrable_mR I.xi h1 t
  · obtain ⟨a, b, -⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
    have e1 := fun w => WF_left (ν := haarAny _) (realUnipotentCharacter_universalChar (ψ.α w)) (t.u w) (t.u' w) ⟨_, a w⟩ (g.1 w)
    have e2 := fun v => WF_left (ν := haarAny _) (localUnipotentCharacter_universalChar (ψ := ψ) v) (t.x v) (t.x' v) ⟨_, b v⟩ (g.2 v)
    unfold semilocalProductFunction
    simp only [realWhittaker_eq_matrixCoefficientWhittakerIntegral, wS_eq_wf, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply] at e1 e2 ⊢
    simp only [e1, e2, Finset.prod_mul_distrib, GlobalAddCharacter.N, spMap_one, genericCharacterArg_one, AddChar.map_zero_eq_one,
      Circle.coe_one, finprod_one, mul_one, realUnipotentCharacter, localUnipotentCharacter, GlobalAddCharacter.re]
    ring
end SymplecticTransfer
end
end
