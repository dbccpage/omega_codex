import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BorderedMatrices
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
open ArtinGalois.EllipticWhittakerLocal.QL (Tri)
variable {x : LocalCorrespondence.LF}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩
def U {n : ℕ} (b : Tri n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0
theorem isUpperUnitriangularMatrix_unipotentChart {n : ℕ} (b : Tri n → x.K) : IsUpperUnitriangularMatrix₄ (U b) := fun i j h => by
  rcases eq_or_lt_of_le h with rfl | h
  · simp [U]
  · simp [U, Matrix.one_apply, h.ne', not_lt.2 h.le]
theorem U_cont {n : ℕ} : Continuous (U (x := x) (n := n)) := by
  refine continuous_matrix fun i j => ?_
  simp only [U, of_apply]; split_ifs <;> fun_prop
theorem U_det {n : ℕ} (b : Tri n → x.K) : (U b).det = 1 := by
  rw [det_of_isUpperTriangular fun i j h => (isUpperUnitriangularMatrix_unipotentChart b i j (le_of_lt h)).trans (one_apply_ne (ne_of_gt h))]
  simp [U]
def Ann (χ : AddChar x.K Circle) (s : x.K) : Set x.K := {a | ∀ c, ‖c‖ ≤ ‖s‖ → χ (a * c) = 1}
variable {χ : AddChar x.K Circle}
theorem Ann_small (hne : χ ≠ 1) {S : Set x.K} (hS : S ∈ 𝓝 0) : ∃ R : ℝ, ∀ s : x.K, R ≤ ‖s‖ → Ann χ s ⊆ S := by
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨c1, h1⟩ := AddChar.ne_one_iff.1 hne
  refine ⟨‖c1‖ / ε, fun s hs a ha => hε ?_⟩
  rw [mem_ball_zero_iff]
  by_contra hn; push Not at hn
  have a0 : a ≠ 0 := norm_pos_iff.1 (ε0.trans_le hn)
  have := ha (a⁻¹ * c1) (by rw [norm_mul, norm_inv, inv_mul_eq_div]; exact (div_le_div_of_nonneg_left (norm_nonneg _) ε0 hn).trans hs)
  rw [mul_inv_cancel_left₀ a0] at this; exact h1 this
theorem Ann_anti {s s' : x.K} (h : ‖s‖ ≤ ‖s'‖) : Ann χ s' ⊆ Ann χ s := fun _ ha c hc => ha c (hc.trans h)
theorem Ann_zero {s : x.K} : (0 : x.K) ∈ Ann χ s := fun c _ => by simp
theorem Ann_add {s a b : x.K} (ha : a ∈ Ann χ s) (hb : b ∈ Ann χ s) : a + b ∈ Ann χ s := fun c hc => by
  rw [add_mul, AddChar.map_add_eq_mul, ha c hc, hb c hc, one_mul]
theorem Ann_mul {s a o : x.K} (ha : a ∈ Ann χ s) (ho : ‖o‖ ≤ 1) : o * a ∈ Ann χ s := fun c hc => by
  rw [mul_comm o a, mul_assoc]; exact ha _ (by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ho).trans hc)
theorem ball_int (hc : Continuous χ) (ν : Measure x.K) [ν.IsAddHaarMeasure] (a s : x.K) :
    ∫ c in closedBall (0 : x.K) ‖s‖, (χ (a * c) : ℂ) ∂ν =
      (Ann χ s).indicator (fun _ => (ν.real (closedBall (0 : x.K) ‖s‖) : ℂ)) a := by
  by_cases h : a ∈ Ann χ s
  · rw [Set.indicator_of_mem h, setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (1 : ℂ))
      fun c hc' => by simp [h c (by simpa using hc')]]
    simp
  · rw [Set.indicator_of_notMem h]
    simp only [Ann, Set.mem_setOf_eq] at h; push Not at h
    obtain ⟨c0, h0, h1⟩ := h
    set f := fun c : x.K => (closedBall (0 : x.K) ‖s‖).indicator (fun c => (χ (a * c) : ℂ)) c
    have e : ∀ c, f (c0 + c) = (χ (a * c0) : ℂ) * f c := fun c => by
      have : c0 + c ∈ closedBall (0 : x.K) ‖s‖ ↔ c ∈ closedBall (0 : x.K) ‖s‖ := by
        simp only [mem_closedBall_zero_iff]
        refine ⟨fun h => ?_, fun h => (IsUltrametricDist.norm_add_le_max c0 c).trans (max_le h0 h)⟩
        have h' := (IsUltrametricDist.norm_add_le_max (c0 + c) (-c0)).trans (max_le h ((norm_neg c0).trans_le h0))
        rwa [add_neg_cancel_comm] at h'
      by_cases hm : c ∈ closedBall (0 : x.K) ‖s‖
      · simp only [f, Set.indicator_of_mem hm, Set.indicator_of_mem (this.2 hm), mul_add, AddChar.map_add_eq_mul,
          Circle.coe_mul]
      · simp only [f, Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun k => hm (this.1 k)), mul_zero]
    have := integral_add_left_eq_self f c0 (μ := ν)
    simp only [e, integral_const_mul] at this
    rw [← integral_indicator measurableSet_closedBall]
    show ∫ c, f c ∂ν = 0
    by_contra h2
    exact h1 (Circle.coe_eq_one.1 ((mul_eq_right₀ h2).1 this.symm.symm))

def Box (t : ℕ → x.K) (n : ℕ) : Set (Tri n → x.K) := Set.univ.pi fun p => closedBall 0 ‖t p.1.2‖
theorem Box_cpt (t : ℕ → x.K) (n : ℕ) : IsCompact (Box t n) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
def J (χ : AddChar x.K Circle) (ν : Measure x.K) (t : ℕ → x.K) {n : ℕ}
    (W : Matrix (Fin n) (Fin n) x.K → ℂ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  ∫ b in Box t n, conj (χ (su (U b)) : ℂ) * W (M * U b) ∂Measure.pi fun _ => ν
def vol (ν : Measure x.K) (t : ℕ → x.K) (n : ℕ) : ℂ := ∏ p : Tri n, (ν.real (closedBall (0 : x.K) ‖t p.1.2‖) : ℂ)
def Q0 (χ : AddChar x.K Circle) (t : ℕ → x.K) {n : ℕ} (q : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∀ i j, if i < j then q i j = 0 else q i j - (1 : Matrix (Fin n) (Fin n) x.K) i j ∈ Ann χ (t (i + 1))
def MemUnipotentMulBox (χ : AddChar x.K Circle) (t : ℕ → x.K) {n : ℕ} (h : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∃ u q, IsUpperUnitriangularMatrix₄ u ∧ Q0 χ t q ∧ h = u * q
def strictTriangleSuccEquiv (n : ℕ) : Tri n ⊕ Fin n ≃ Tri (n + 1) where
  toFun := Sum.elim (fun p => ⟨(p.1.1.castSucc, p.1.2.castSucc), by simpa using p.2⟩)
    fun i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩
  invFun p := if h : p.1.2.val < n then
      Sum.inl ⟨(⟨p.1.1, by have := Fin.lt_def.1 p.2; omega⟩, ⟨p.1.2, h⟩), p.2⟩
    else Sum.inr ⟨p.1.1, by have := Fin.lt_def.1 p.2; have := p.1.2.isLt; omega⟩
  left_inv := by rintro (⟨⟨i, j⟩, h⟩ | i) <;> simp
  right_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    by_cases e : j.val < n <;> simp [e] <;> ext <;> simp
    have := j.isLt; omega
theorem U_split {n : ℕ} (b : Tri (n + 1) → x.K) :
    U b = B4 (U fun p => b (strictTriangleSuccEquiv n (.inl p))) (fun i => b (strictTriangleSuccEquiv n (.inr i))) 0 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [U, strictTriangleSuccEquiv, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', not_lt.2 (Fin.le_last _), Fin.castSucc_lt_last]
theorem J_split (ν : Measure x.K) [SigmaFinite ν] (t : ℕ → x.K) {n : ℕ} (f : (Tri n → x.K) → ℂ) (g : Fin n → x.K → ℂ) :
    ∫ b in Box t (n + 1), f (fun p => b (strictTriangleSuccEquiv n (.inl p))) * (∏ i, g i (b (strictTriangleSuccEquiv n (.inr i)))) ∂Measure.pi (fun _ => ν) =
      (∫ b in Box t n, f b ∂Measure.pi fun _ => ν) * ∏ i, ∫ c in closedBall (0 : x.K) ‖t n‖, g i c ∂ν := by
  simp only [Box, Measure.restrict_pi_pi]
  have h1 := (measurePreserving_piCongrLeft (fun p : Tri (n + 1) => ν.restrict (closedBall 0 ‖t p.1.2‖)) (strictTriangleSuccEquiv n))
  have h2 := measurePreserving_sumPiEquivProdPi_symm
    (fun p : Tri n ⊕ Fin n => ν.restrict (closedBall 0 ‖t (strictTriangleSuccEquiv n p).1.2‖))
  rw [← (h1.comp h2).integral_comp ((MeasurableEquiv.piCongrLeft _ _).measurableEmbedding.comp
    (MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding)]
  simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm, MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [Equiv.sumPiEquivProdPi_symm_apply]
  rw [integral_prod_mul f fun c : Fin n → x.K => ∏ i, g i (c i), integral_fintype_prod_eq_prod]
  rfl
end ArtinGaloisProofs.SplitInversionFormula
