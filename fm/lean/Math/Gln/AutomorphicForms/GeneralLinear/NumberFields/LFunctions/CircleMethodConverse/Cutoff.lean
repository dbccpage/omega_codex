import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs.RecursiveChain
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

section
variable {v : Place E}
lemma norm_ord {x : Loc v} (h : x ≠ 0) : ‖x‖ = (pnorm v : ℝ) ^ (-ordAt x) := by
  apply norm_eq_zpow
  simp only [ordAt, neg_neg]
  rw [WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

lemma ord_of_norm {x : Loc v} {m : ℤ} (h : ‖x‖ = (pnorm v : ℝ) ^ (-m)) : ordAt x = m := by
  have h1 := one_lt_pnorm' v
  have hx : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < (pnorm v : ℝ) ^ (-m) := zpow_pos (by linarith) _
    rw [← h] at this; simp at this
  rw [norm_ord hx] at h
  have := zpow_right_injective₀ (by linarith) h1.ne' h
  omega

lemma ord_congr {x y : Loc v} (h : ‖x‖ = ‖y‖) : ordAt x = ordAt y := by
  by_cases hy : y = 0
  · subst hy; rw [norm_zero, norm_eq_zero] at h; rw [h]
  · exact ord_of_norm (h.trans (norm_ord hy))

lemma ord_unit {x : Loc v} (h : ‖x‖ = 1) : ordAt x = 0 := ord_of_norm (by simpa using h)

lemma ord_nonneg {x : Loc v} (h0 : x ≠ 0) (h : ‖x‖ ≤ 1) : 0 ≤ ordAt x := by
  rw [norm_ord h0, zpow_le_one_iff_right₀ (one_lt_pnorm' v)] at h
  omega

lemma mem_max {k : GL (Fin r) (Loc v)} : k ∈ maximalCompact r v ↔ (∀ i j, ‖k.1 i j‖ ≤ 1) ∧ ‖k.1.det‖ = 1 := by
  rw [← Grand.Jacquet.exists_compact_iff]
  exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨k', h, e⟩ => by rwa [← Units.ext e]⟩

lemma int_mul {A B : Matrix (Fin r) (Fin r) (Loc v)} (a : ∀ i j, ‖A i j‖ ≤ 1) (b : ∀ i j, ‖B i j‖ ≤ 1) : ∀ i j, ‖(A * B) i j‖ ≤ 1 :=
  SteinbergForms.Analysis.Standard.mem_whole.1 (Subring.mul_mem _ (SteinbergForms.Analysis.Standard.mem_whole.2 a) (SteinbergForms.Analysis.Standard.mem_whole.2 b))

lemma int_det {A : Matrix (Fin r) (Fin r) (Loc v)} (a : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => a _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using this

lemma int_left {k x : GL (Fin r) (Loc v)} (h : k ∈ maximalCompact r v) : (∀ i j, ‖(k * x).1 i j‖ ≤ 1) ↔ ∀ i j, ‖x.1 i j‖ ≤ 1 :=
  ⟨fun a => by have := int_mul (mem_max.1 (inv_mem h)).1 a; rwa [← Units.val_mul, inv_mul_cancel_left] at this, fun a => int_mul (mem_max.1 h).1 a⟩

lemma int_right {k x : GL (Fin r) (Loc v)} (h : k ∈ maximalCompact r v) : (∀ i j, ‖(x * k).1 i j‖ ≤ 1) ↔ ∀ i j, ‖x.1 i j‖ ≤ 1 :=
  ⟨fun a => by have := int_mul a (mem_max.1 (inv_mem h)).1; rwa [← Units.val_mul, mul_inv_cancel_right] at this, fun a => int_mul a (mem_max.1 h).1⟩

lemma ev_det (x : GA r E) : ev v x.1.det = (comp v x).1.det := by
  rw [RingHom.map_det]; rfl
end

lemma ker_zero (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (x : GA r E) :
    ker c φ R 0 x = if ∀ i j, x.1 i j ∈ integral E then φ (realMat x.1) * chi c x * power R x else 0 := by
  have : Grand.Jacquet.InCell ∅ 1 (0 : Mat r r E) x.1 ↔ ∀ i j, x.1 i j ∈ integral E := by
    simp [Grand.Jacquet.InCell, mem_integral]
  simp only [ker, cellTest, this]
  split_ifs <;> simp

lemma chi_unit (c : Place E → ℂ) {x : GA r E} (h : x ∈ unitsOff r ∅) : chi c x = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  rw [ord_unit (Grand.Jacquet.mem_compact_iff.1 (mem_unitsOff.1 h v (by simp))).2]; simp

lemma ker_unit (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) {x : GA r E} (h : x ∈ unitsOff r ∅) :
    ker c φ R 0 x = φ (realMat x.1) * power R x := by
  rw [ker_zero, if_pos fun i j => (mem_unitsOff_empty.1 h i j).1, chi_unit c h, mul_one]

lemma continuous_realMat : Continuous fun x : GA r E => realMat x.1 :=
  continuous_pi fun p => continuous_arch.comp (Units.continuous_val.matrix_elem p.1 p.2)

variable (D : Data E n)

def kap : GA (n + 1) E → ℂ := ((unitsOff (n + 1) ∅ : Subgroup (GA (n + 1) E)) : Set (GA (n + 1) E)).indicator fun x => D.φ (realMat x.1)

lemma kap_cont : Continuous (kap D) :=
  IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ isOpen_unitsOff, isOpen_unitsOff⟩ (D.bump.1.continuous.comp continuous_realMat)

lemma good (hk : St_ker E) {a : ℕ → Place E → ℂ} (ha : Bdd a) : ∃ C, ∀ i, Good C (ker (a i) D.φ (n + 2) 0) := by
  obtain ⟨C, h⟩ := hk (n + 1) (by omega) 1 le_rfl D.φ (n + 2) D.bump (by push_cast; linarith)
  refine ⟨C, fun i => ?_⟩
  simpa using (h a (fun _ => 0) ha).1 i

lemma kap_compact (hk : St_ker E) : HasCompactSupport (kap D) := by
  obtain ⟨C, h⟩ := good D hk (a := fun _ _ => 0) (fun _ _ => by simp)
  obtain ⟨Ω, c, h⟩ := (h 0).compact (1 / 2)
  refine HasCompactSupport.intro c fun x hx => ?_
  by_contra e
  have m : x ∈ unitsOff (n + 1) ∅ := Set.mem_of_indicator_ne_zero e
  rw [kap, Set.indicator_of_mem m] at e
  exact hx (h x (by rw [ker_unit _ _ _ m]; exact mul_ne_zero e (Grand.Jacquet.power_ne_zero _ _)) (abs_le.1 (D.narrow x m e)).2)

def adelicCutoffFunction (y : Fin (n + 1) → Adele E) : ℂ := if ∀ i, y i ∈ integral E then D.α (fun i => arch (y i)) else 0

lemma continuous_cutoff : Continuous (adelicCutoffFunction D) := by
  have c : IsClopen {y : Fin (n + 1) → Adele E | ∀ i, y i ∈ integral E} := by
    rw [Set.setOf_forall]
    exact isClopen_iInter_of_finite fun i => IsClopen.preimage ⟨isClosed_integral, isOpen_integral⟩ (continuous_apply i)
  have := c.continuous_indicator (f := fun y => D.α fun i => arch (y i))
    (D.α.continuous.comp (continuous_pi fun i => continuous_arch.comp (continuous_apply i)))
  refine this.congr fun y => ?_
  simp [adelicCutoffFunction, Set.indicator]

lemma hasCompactSupport_cutoff₂ : HasCompactSupport (adelicCutoffFunction D) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_cube (K := E) (r := 1)) fun y hy => ?_
  by_contra e
  unfold adelicCutoffFunction at e
  split_ifs at e with h
  · exact hy fun i _ => ⟨(norm_le_pi_norm (fun i => arch (y i)) i).trans (D.ball _ e), h i⟩
  · exact e rfl

lemma integrable_cutoff : Integrable (adelicCutoffFunction D) := (continuous_cutoff D).integrable_of_hasCompactSupport (hasCompactSupport_cutoff₂ D)

lemma cut_eq (b : Fin (n + 1) → Adele E) : D.cut b = ∫ y, adelicCutoffFunction D y * psi (b ⬝ᵥ y) := by
  simp only [Data.cut, adelicCutoffFunction, ite_mul, zero_mul]

lemma cut_cont : Continuous D.cut := by
  rw [funext (cut_eq D)]
  refine continuous_of_dominated (bound := fun y => ‖adelicCutoffFunction D y‖) (fun b => Continuous.aestronglyMeasurable ?_)
    (fun b => .of_forall fun y => by simp) (integrable_cutoff D).norm (.of_forall fun y => ?_)
  · exact (continuous_cutoff D).mul (continuous_coe_psi.comp (continuous_const.dotProduct continuous_id))
  · exact continuous_const.mul (continuous_coe_psi.comp (continuous_id.dotProduct continuous_const))

lemma cut_bdd : ∃ C, ∀ b, ‖D.cut b‖ ≤ C :=
  ⟨∫ y, ‖adelicCutoffFunction D y‖, fun b => by rw [cut_eq]; exact (norm_integral_le_integral_norm _).trans (by simp)⟩

lemma cut_congr {b b' : Fin (n + 1) → Adele E} (h : ∀ i, arch (b i) = arch (b' i)) (h' : ∀ i, b i - b' i ∈ integral E) : D.cut b = D.cut b' := by
  rw [cut_eq, cut_eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [adelicCutoffFunction]
  split_ifs with hy
  · have : b ⬝ᵥ y = b' ⬝ᵥ y + (b - b') ⬝ᵥ y := by rw [sub_dotProduct]; ring
    rw [this, AddChar.map_add_eq_mul, psi_finite (z := (b - b') ⬝ᵥ y), mul_one]
    · simp [dotProduct, h]
    · exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (h' i) (hy i)
  · simp

end GeneralLinearForms.Arcs.RecursiveChain
