import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.SupportAndVolumes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.IntegrandSupport
set_option autoImplicit false
set_option maxHeartbeats 400000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGaloisProofs.EntryBoundsBallVolumes

variable {x : LocalCorrespondence.LF}

theorem norm_sum_le_of_forall_norm_le₄ {ι : Type*} (s : Finset ι) (f : ι → x.K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem norm_add_le_of_norm_le₃ {a b : x.K} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_le_of_norm_le {a b : x.K} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ C := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_norm_le₃ ha (by rwa [norm_neg])

theorem det_bd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι x.K} {R : ℝ} (h : EB A R) (hR : 0 ≤ R) :
    ‖A.det‖ ≤ R ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_forall_norm_le₄ _ _ (pow_nonneg hR _) fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ R ^ Fintype.card ι := by
    rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · simpa using hp
  · rw [Units.neg_smul, norm_neg]; simpa using hp

theorem adj_bd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι x.K} {R : ℝ} (h : EB A R) (hR : 1 ≤ R) :
    EB A.adjugate (R ^ Fintype.card ι) := fun i j => by
  rw [adjugate_apply]
  refine det_bd (fun k l => ?_) (zero_le_one.trans hR)
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp [hR, zero_le_one.trans hR]
  · exact h k l

theorem inv_bd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι x.K} {R D : ℝ} (h : EB A R) (hR : 1 ≤ R)
    (hD : ‖A.det‖⁻¹ ≤ D) : EB A⁻¹ (D * R ^ Fintype.card ι) := fun i j => by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv]
  exact mul_le_mul hD (adj_bd h hR i j) (norm_nonneg _) ((inv_nonneg.2 (norm_nonneg _)).trans hD)

theorem HasEntryNormBound.hasEntryNormBound_mul_pow_add {α β γ : Type*} [Fintype β] {A : Matrix α β x.K} {B : Matrix β γ x.K} {P : ℝ} {a b : ℕ}
    (hA : EB A (P ^ a)) (hB : EB B (P ^ b)) (hP : 0 ≤ P) : EB (A * B) (P ^ (a + b)) := by
  rw [pow_add]; exact hA.mul hB (pow_nonneg hP _) (pow_nonneg hP _)

theorem HasEntryNormBound.up {α β : Type*} {A : Matrix α β x.K} {P : ℝ} {a b : ℕ} (h : EB A (P ^ a)) (hab : a ≤ b) (hP : 1 ≤ P) :
    EB A (P ^ b) := h.mono (pow_le_pow_right₀ hP hab)

theorem norm_det_eq_one_of_mem_maximalCompact₃ {m : ℕ} {g : x.G m} (h : g ∈ RamanujanSelberg.KO x.v m) : ‖g.val.det‖ = 1 := by
  obtain ⟨h1, h2⟩ := EB_one_and_EB_inv_one_of_mem_KO h
  have e1 := det_bd h1 zero_le_one
  have e2 := det_bd h2 zero_le_one
  rw [one_pow] at e1 e2
  have e : (g⁻¹).val.det * g.val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
  have e' := congrArg norm e
  rw [norm_mul, norm_one] at e'
  nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

theorem prod_zpow (q : ℝ) (hq : q ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

def aI (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : Matrix (Fin r) (Fin r) x.K :=
  diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val

theorem entry_bound_aI (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) {P : ℝ}
    (hP : ∀ i, (x.q : ℝ) ^ (-(μ i)) ≤ P) : EB (aI D μ k) P := fun i j => by
  rw [aI, diagonal_mul, norm_mul, norm_uniformizer_zpow₃]
  have := (EB_one_and_EB_inv_one_of_mem_KO k.2).1 i j
  have h0 : (0 : ℝ) ≤ (x.q : ℝ) ^ (-(μ i)) := zpow_nonneg (by positivity) _
  calc _ ≤ (x.q : ℝ) ^ (-(μ i)) * 1 := mul_le_mul_of_nonneg_left this h0
    _ ≤ P := by rw [mul_one]; exact hP i

theorem norm_det_aI (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    ‖(aI D μ k).det‖ = (x.q : ℝ) ^ (-(∑ i, μ i)) := by
  rw [aI, det_mul, det_diagonal, norm_mul, norm_det_eq_one_of_mem_maximalCompact₃ k.2, mul_one, norm_prod]
  simp only [norm_uniformizer_zpow₃]
  rw [prod_zpow _ (by have := one_lt_q x; positivity), Finset.sum_neg_distrib]

end ArtinGaloisProofs.IwasawaCoordinateBounds
