import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.RectangularMatrixCoordinates
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem uncurry_mp {α β : Type} [Fintype α] [Fintype β] :
    MeasurePreserving (Function.uncurry : (α → β → 𝕜) → α × β → 𝕜) volume volume := by
  have hm : Measurable (Function.uncurry : (α → β → 𝕜) → α × β → 𝕜) := (MeasurableEquiv.curry α β 𝕜).symm.measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (Function.uncurry : (α → β → 𝕜) → α × β → 𝕜) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun a => Set.pi univ fun b => s (a, b) := by
    ext x; simp [Set.mem_pi, Prod.forall, Function.uncurry]
  rw [e, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_prod_type]
theorem ft_comp_mulVec_transpose {ι : Type} [Fintype ι] [DecidableEq ι] (b : Bool) (f : (ι → 𝕜) → ℂ) {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (z : ι → 𝕜) :
    ft b (fun x => f (A *ᵥ x)) (Aᵀ *ᵥ z) = ((‖A.det‖ ^ dk 𝕜)⁻¹ : ℝ) * ft b f z := by
  unfold ft
  have e : ∀ x, f (A *ᵥ x) * ps b (x ⬝ᵥ Aᵀ *ᵥ z) = (fun y => f y * ps b (y ⬝ᵥ z)) (A *ᵥ x) := fun x => by
    simp only [dotProduct_mulVec, vecMul_transpose]
  simp only [e]
  have k := G4.int_mv hA (fun y => f y * ps b (y ⬝ᵥ z))
  rw [k]; ring
theorem kronecker_mulVec_apply₂ (P : Matrix (Fin n) (Fin n) 𝕜) (Q : Matrix (Fin m) (Fin m) 𝕜) (x : Fin n × Fin m → 𝕜) (i j) :
    ((P ⊗ₖ Q) *ᵥ x) (i, j) = (P * of (Function.curry x) * Qᵀ) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply, of_apply, transpose_apply,
    Function.curry, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
theorem fourier_curry_eq_matrixFourierTransform (b : Bool) (Φ : (Fin n → Fin m → 𝕜) → ℂ) (z : Fin n × Fin m → 𝕜) :
    ft b (fun x => Φ (Function.curry x)) z = matrixFourierTransform b Φ (Function.curry z) := by
  unfold ft matrixFourierTransform
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  congr 1
  have me : MeasurableEmbedding (Function.uncurry : (Fin n → Fin m → 𝕜) → Fin n × Fin m → 𝕜) :=
    (MeasurableEquiv.curry (Fin n) (Fin m) 𝕜).symm.measurableEmbedding
  rw [← (uncurry_mp (𝕜 := 𝕜)).integral_comp me]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Function.curry_uncurry]
  congr 2
  simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry, Function.curry]
theorem int_re {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (H : (α → 𝕜) → ℂ) :
    ∫ y, H y = ∫ Y : β → 𝕜, H (Y ∘ e) := by
  have mp := measurePreserving_piCongrLeft (fun _ : α => (volume : Measure 𝕜)) e.symm
  have k := mp.integral_comp (MeasurableEquiv.measurableEmbedding _) H
  refine Eq.trans k.symm (integral_congr_ae (.of_forall fun Y => ?_))
  show H _ = H _
  congr 1
  funext a
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
abbrev RectangularIndex (n : ℕ) := Fin n × Fin (n + 1)
def pP (q : RectangularIndex n) : Prop := q.1.castSucc < q.2
def e1 : {q : RectangularIndex n // pP q} ≃ NP (n + 1) where
  toFun q := ⟨(q.1.1.castSucc, q.1.2), q.2⟩
  invFun r := ⟨(Fin.castLT r.1.1 (by have := r.2; have := r.1.2.2; simp only [Fin.lt_def] at *; omega), r.1.2), by
    have := r.2; show r.1.1.val < r.1.2.val; exact this⟩
  left_inv q := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  right_inv r := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
theorem rev_ne {q : RectangularIndex n} (h : ¬ pP q) : q.1.rev.castSucc < q.2.rev := by
  have := q.1.2; have := q.2.2
  simp only [pP, Fin.lt_def, Fin.val_castSucc, Fin.val_rev] at *
  omega
def e2 : {q : RectangularIndex n // ¬ pP q} ≃ NP (n + 1) where
  toFun q := ⟨(q.1.1.rev.castSucc, q.1.2.rev), rev_ne q.2⟩
  invFun r := ⟨((Fin.castLT r.1.1 (by have := r.2; have := r.1.2.2; simp only [Fin.lt_def] at *; omega)).rev, r.1.2.rev), by
    have := r.2; have := r.1.2.2
    simp only [pP, Fin.lt_def, Fin.val_castSucc, Fin.val_rev, Fin.val_castLT] at *
    omega⟩
  left_inv q := Subtype.ext (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
  right_inv r := Subtype.ext (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
theorem uN_val_apply {N : ℕ} (Y : NP N → 𝕜) (a c) : (uN Y).val a c = if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0 := by
  rw [unipotentOfCoordinates_eq]
  simp only [unitriangularOf_val, Matrix.add_apply, sU, one_apply]
  by_cases h : a < c
  · simp [h, h.ne]
  · simp [h]
def ind {N : ℕ} (r : NP N) : 𝕜 := if (r.1.2 : ℕ) = r.1.1 + 1 then 1 else 0
theorem superdiagSum_unipotent {N : ℕ} (Y : NP N → 𝕜) : supA (uN Y).val = ∑ r, ind r * Y r := by
  set F : Fin N × Fin N → 𝕜 := fun x => if (x.2 : ℕ) = x.1 + 1 then (uN Y).val x.1 x.2 else 0 with hF
  rw [superdiagonalSum_fin, ← Fintype.sum_prod_type' (f := fun a c => F (a, c)),
    ← Finset.sum_filter_of_ne (s := Finset.univ) (f := F) (p := fun x => x.1 < x.2)]
  · rw [Finset.sum_subtype _ (p := fun x : Fin N × Fin N => x.1 < x.2) (by simp)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := r.2
    simp only [hF, ind, uN_val_apply, this, dif_pos]
    split_ifs <;> simp
  · intro x _ hx
    by_contra h
    simp only [hF] at hx
    split_ifs at hx with h1
    · exact h (by rw [Fin.lt_def]; omega)
    · exact hx rfl
end TotallyRealFunctoriality.RectangularMatrixCoordinates
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.RectangularMatrixCoordinates
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def jn {ι : Type} (p : ι → Prop) (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : ι → 𝕜 := fun i => if h : p i then y ⟨i, h⟩ else z ⟨i, h⟩
def SlT : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (p : ι → Prop) (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ)
  (z : {i // ¬p i} → 𝕜) (c : {i // p i} → 𝕜),
  (dk 𝕜 : ℂ) ^ Fintype.card {i // p i} * ∫ y, Φ (jn p y z) * ps (!b) (c ⬝ᵥ y) =
  (dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * ∫ ζ, ft b Φ (jn p (-c) ζ) * ps (!b) (z ⬝ᵥ ζ)
def UnipotentCoordinates₂ (Y : NP (n + 1) → 𝕜) : RectangularIndex n → 𝕜 := fun q => (uN Y).val q.1.castSucc q.2
def UnipotentCoordinatesRev (Y : NP (n + 1) → 𝕜) : RectangularIndex n → 𝕜 := fun q => (uN Y).val q.1.rev.castSucc q.2.rev
theorem ind_e1 {q : RectangularIndex n} (h : pP q) : (ind (e1 ⟨q, h⟩) : 𝕜) = if (q.2 : ℕ) = q.1 + 1 then 1 else 0 := rfl
theorem ind_e2 {q : RectangularIndex n} (h : ¬ pP q) : (ind (e2 ⟨q, h⟩) : 𝕜) = if (q.1 : ℕ) = q.2 then 1 else 0 := by
  have a := q.1.2
  have a' := q.2.2
  have h' : ¬ (q.1 : ℕ) < q.2 := h
  show (if ((q.2.rev : Fin (n + 1)) : ℕ) = (q.1.rev : Fin n) + 1 then (1 : 𝕜) else 0) = _
  refine if_congr ?_ rfl rfl
  simp only [Fin.val_rev]
  omega
theorem Xi_eq (Y : NP (n + 1) → 𝕜) : jn pP (Y ∘ e1) (fun q => (ind (e2 q) : 𝕜)) = UnipotentCoordinates₂ Y := by
  funext q
  by_cases h : pP q
  · have h' : q.1.castSucc < q.2 := h
    simp only [jn, h, dif_pos, UnipotentCoordinates₂, uN_val_apply, h']
    rfl
  · have h' : ¬ q.1.castSucc < q.2 := h
    simp only [jn, h, dif_neg, not_false_eq_true, UnipotentCoordinates₂, uN_val_apply, h', ind_e2]
    refine if_congr ?_ rfl rfl
    simp [Fin.ext_iff]
theorem jn_neg_neg_eq_neg_Xr (Y : NP (n + 1) → 𝕜) : jn pP (-(fun q => (ind (e1 q) : 𝕜))) (-(Y ∘ e2)) = -UnipotentCoordinatesRev Y := by
  funext q
  have a := q.1.2
  have a' := q.2.2
  by_cases h : pP q
  · have h' : (q.1 : ℕ) < q.2 := h
    have k : ¬ q.1.rev.castSucc < q.2.rev := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev] at *; omega
    simp only [jn, h, dif_pos, UnipotentCoordinatesRev, uN_val_apply, k, dif_neg, not_false_eq_true, Pi.neg_apply, ind_e1]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_rev]
    omega
  · have k := rev_ne h
    simp only [jn, h, dif_neg, not_false_eq_true, UnipotentCoordinatesRev, uN_val_apply, k, dif_pos, Pi.neg_apply, Function.comp]
    rfl
theorem additiveChar_not_neg (b : Bool) (x : 𝕜) : ps (!b) (-x) = ps b x := by
  cases b <;> simp [ps]
theorem th1 (hS : SlT) (b : Bool) (Ψ : SchwartzMap (RectangularIndex n → 𝕜) ℂ) :
    ∫ Y : NP (n + 1) → 𝕜, Ψ (UnipotentCoordinates₂ Y) * ps (!b) (supA (uN Y).val) =
      ∫ Y : NP (n + 1) → 𝕜, ft b Ψ (-UnipotentCoordinatesRev Y) * ps b (supA (uN Y).val) := by
  have S := hS 𝕜 (RectangularIndex n) pP b Ψ (fun q => (ind (e2 q) : 𝕜)) (fun q => (ind (e1 q) : 𝕜))
  have d : ((dk 𝕜 : ℂ) ^ Fintype.card {i // pP (n := n) i}) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne')
  rw [Fintype.card_congr (e2.trans e1.symm : {i // ¬ pP (n := n) i} ≃ _)] at S
  have S' := mul_left_cancel₀ d S
  set H : ({i // ¬ pP (n := n) i} → 𝕜) → ℂ := fun ζ => ft b Ψ (jn pP (-(fun q => (ind (e1 q) : 𝕜))) ζ) * ps (!b) ((fun q => (ind (e2 q) : 𝕜)) ⬝ᵥ ζ) with hH
  have R : ∫ ζ, H ζ = ∫ Y : NP (n + 1) → 𝕜, H (-(Y ∘ e2)) := by
    haveI : (volume : Measure ({i // ¬ pP (n := n) i} → 𝕜)).IsAddHaarMeasure := inferInstance
    have k := Measure.integral_comp_smul (volume : Measure ({i // ¬ pP (n := n) i} → 𝕜)) H (-1 : ℝ)
    simp only [neg_smul, one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one] at k
    rw [← k, int_re e2 (fun ζ => H (-ζ))]
  rw [int_re e1, R] at S'
  refine Eq.trans ?_ (S'.trans ?_)
  · refine integral_congr_ae (.of_forall fun Y => ?_)
    simp only [Xi_eq]
    congr 2
    rw [superdiagSum_unipotent]
    exact (Equiv.sum_comp e1 fun r => ind r * Y r).symm
  · refine integral_congr_ae (.of_forall fun Y => ?_)
    simp only [hH, jn_neg_neg_eq_neg_Xr, dotProduct_neg, additiveChar_not_neg]
    congr 2
    rw [superdiagSum_unipotent]
    exact Equiv.sum_comp e2 fun r => ind r * Y r
end TotallyRealFunctoriality.RectangularMatrixCoordinates
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.RectangularMatrixCoordinates
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def UpperRows (v : G 𝕜 (n + 1)) : Matrix (Fin n) (Fin (n + 1)) 𝕜 := of fun r c => v.val r.castSucc c
theorem hy_zero_mul_eq_mul_Rw_mul (h : G 𝕜 n) (v g : G 𝕜 (n + 1)) : hy h 0 (v * g) = (h.val * UpperRows v * g.val : Matrix (Fin n) (Fin (n + 1)) 𝕜) := by
  have e : (of fun r => (Fin.snoc (h.val r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜)) * v.val = h.val * UpperRows v := by
    ext r d
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, UpperRows]
  unfold hy
  rw [Units.val_mul, ← Matrix.mul_assoc, e]
theorem J_both {m : ℕ} (M : Matrix (Fin n) (Fin m) 𝕜) (i j) : ((Jn n 𝕜).val * M * (Jn m 𝕜).val) i j = M i.rev j.rev := by
  have a : ∀ l, ((Jn n 𝕜).val * M) i l = M i.rev l := fun l => by
    simp [Matrix.mul_apply, Jn_val]
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · rw [a, Jn_val]; simp
  · intro l _ hl
    rw [Jn_val, if_neg, mul_zero]
    intro e
    exact hl (by rw [e, Fin.rev_rev])
  · simp
theorem norm_det_Jn_eq_one (n : ℕ) : ‖(Jn n 𝕜).val.det‖ = 1 := by
  have e : (Jn n 𝕜).val.det * (Jn n 𝕜).val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, Jn_mul_self_eq_one]; simp
  have : ‖(Jn n 𝕜).val.det‖ * ‖(Jn n 𝕜).val.det‖ = 1 := by rw [← norm_mul, e]; simp
  nlinarith [norm_nonneg (Jn n 𝕜).val.det]
theorem ab_nat (x : 𝕜) (k : ℕ) : ab x k = ((‖x‖ ^ (dk 𝕜 * k) : ℝ) : ℂ) := by
  unfold ab
  rw [show (dk 𝕜 : ℂ) * k = ((dk 𝕜 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  push_cast; rfl
theorem key (hS : SlT) (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (t : G 𝕜 n) (g : G 𝕜 (n + 1)) :
    K b Φ t (Jn (n + 1) 𝕜 * tr g) = ab (dt t) ((n : ℂ) + 1) * ab (dt g) n * K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) (Jn n 𝕜 * tr t) g := by
  set Gm : G 𝕜 (n + 1) := Jn (n + 1) 𝕜 * tr g with hG
  set t' : G 𝕜 n := Jn n 𝕜 * tr t with ht
  set P : Matrix (Fin n) (Fin n) 𝕜 := (t⁻¹).val with hP
  set Q : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := Gm.valᵀ with hQ
  set A : Matrix (RectangularIndex n) (RectangularIndex n) 𝕜 := P ⊗ₖ Q with hAd
  have dG : ‖Gm.val.det‖ = ‖dt g‖⁻¹ := by
    rw [hG, Units.val_mul, det_mul, norm_mul, norm_det_Jn_eq_one, one_mul]
    show ‖((g⁻¹).valᵀ).det‖ = _
    rw [det_transpose]
    exact (congrArg Norm.norm (ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_inv g)).trans (norm_inv _)
  have dP : ‖P.det‖ = ‖dt t‖⁻¹ := (congrArg Norm.norm (ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_inv t)).trans (norm_inv _)
  have dA : ‖A.det‖ = (‖dt t‖⁻¹) ^ (n + 1) * (‖dt g‖⁻¹) ^ n := by
    rw [hAd, det_kronecker, norm_mul, norm_pow, norm_pow, hQ, det_transpose, dG, dP]
    simp
  have p1 : 0 < ‖dt t‖ := norm_pos_iff.2 (ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_ne_zero t)
  have p2 : 0 < ‖dt g‖ := norm_pos_iff.2 (ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_ne_zero g)
  have hA : A.det ≠ 0 := by
    rw [← norm_pos_iff, dA]; positivity
  let E : (RectangularIndex n → 𝕜) ≃L[ℝ] (Fin n → Fin (n + 1) → 𝕜) :=
    (((G4.mvL A).equivOfDetNeZero (G4.det_mulVecReal_ne_zero hA)).trans (LinearEquiv.curry ℝ 𝕜 (Fin n) (Fin (n + 1)))).toContinuousLinearEquiv
  let Ψ : SchwartzMap (RectangularIndex n → 𝕜) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ E Φ
  have hΨ : ∀ x, Ψ x = Φ (Function.curry (A *ᵥ x)) := fun _ => rfl
  have l1 : ∀ Y, hy t⁻¹ 0 (uN Y * Gm) = Function.curry (A *ᵥ UnipotentCoordinates₂ Y) := fun Y => by
    funext i j
    rw [hy_zero_mul_eq_mul_Rw_mul]
    show _ = (A *ᵥ UnipotentCoordinates₂ Y) (i, j)
    rw [hAd, kronecker_mulVec_apply₂, hQ, transpose_transpose]
    rfl
  have hPt : Pᵀ * (t'⁻¹).val = (Jn n 𝕜).val := by
    rw [ht, _root_.mul_inv_rev, Jn_inv_eq_self, Units.val_mul, ← Matrix.mul_assoc]
    have : ((tr t)⁻¹).val = t.valᵀ := rfl
    rw [this, ← transpose_mul, hP, Units.mul_inv, transpose_one, Matrix.one_mul]
  have hQt : g.val * Q = (Jn (n + 1) 𝕜).val := by
    rw [hQ, hG, Units.val_mul, transpose_mul, Jn_transpose_eq_self]
    show g.val * (((g⁻¹).valᵀ)ᵀ * _) = _
    rw [transpose_transpose, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have l2 : ∀ Y, ft b Ψ (-UnipotentCoordinatesRev Y) = (((‖A.det‖ ^ dk 𝕜)⁻¹ : ℝ) : ℂ) * matrixFourierTransform b Φ (-hy t'⁻¹ 0 (uN Y * g)) := fun Y => by
    set z : RectangularIndex n → 𝕜 := -Function.uncurry (hy t'⁻¹ 0 (uN Y * g)) with hz
    have e : -UnipotentCoordinatesRev Y = Aᵀ *ᵥ z := by
      funext ⟨i, j⟩
      rw [hAd, ← kroneckerMap_transpose, kronecker_mulVec_apply₂, transpose_transpose]
      have : (of (Function.curry z) : Matrix (Fin n) (Fin (n + 1)) 𝕜) = -((t'⁻¹).val * UpperRows (uN Y) * g.val) := by
        ext r c
        simp only [hz, hy_zero_mul_eq_mul_Rw_mul]
        rfl
      rw [this, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Pi.neg_apply]
      congr 1
      rw [show Pᵀ * ((t'⁻¹).val * UpperRows (uN Y) * g.val) * Q = (Pᵀ * (t'⁻¹).val) * UpperRows (uN Y) * (g.val * Q) by
        simp only [Matrix.mul_assoc], hPt, hQt, J_both]
      rfl
    have k := ft_comp_mulVec_transpose b (fun x => Φ (Function.curry x)) hA z
    have k2 : (⇑Ψ : (RectangularIndex n → 𝕜) → ℂ) = fun x => Φ (Function.curry (A *ᵥ x)) := funext hΨ
    rw [e, k2, k, fourier_curry_eq_matrixFourierTransform]
    congr 2
  have L : K b Φ t Gm = ∫ Y : NP (n + 1) → 𝕜, Ψ (UnipotentCoordinates₂ Y) * ps (!b) (supA (uN Y).val) := by
    unfold K
    simp only [l1, hΨ]
  rw [L, th1 hS b Ψ]
  unfold K
  rw [← integral_const_mul]
  have c : (((‖A.det‖ ^ dk 𝕜)⁻¹ : ℝ) : ℂ) = ab (dt t) ((n : ℂ) + 1) * ab (dt g) n := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, ab_nat, ab_nat, dA, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow,
      mul_inv, inv_inv, inv_inv, mul_comm (n + 1), mul_comm n]
    push_cast; rfl
  refine integral_congr_ae (.of_forall fun Y => ?_)
  simp only [l2, c, Bool.not_not]
  ring
end TotallyRealFunctoriality.RectangularMatrixCoordinates
end
end
