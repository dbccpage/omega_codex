import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Gauge
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff)

open GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms (real_pt maxInv_nonneg)
open GeneralLinearForms.GodementJacquet.HeightSimpleRootBound (torusHeight_le_pow_prod_maxInv one_le_P)

theorem hom_le {R : Type} [NormedRing R] [NormedAlgebra ℝ R] (φ : R →+* ℂ) (hφ : Continuous φ) (x : R) : ‖φ x‖ ≤ ‖x‖ := by
  by_contra h
  have h := not_le.1 h
  have h0 : 0 < ‖φ x‖ := (norm_nonneg _).trans_lt h
  have hy : ‖‖φ x‖⁻¹ • x‖ < 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ h0, mul_one]; exact h
  have h1 : ‖φ (‖φ x‖⁻¹ • x)‖ = 1 := by
    rw [map_real_smul φ hφ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have ht := ((hφ.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)).norm
  simp only [Function.comp_def, map_pow, norm_pow, h1, one_pow, map_zero, norm_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] {n : ℕ} (A : UniformInfinitePlaces k ℂ ι)

def cA (i : ι) : Ad k →+* ℂ := ((Pi.evalRingHom (fun _ : ι => ℂ) i).comp A.E.toRingHom).comp pinf

theorem complexComponent_eq_map₂ (i : ι) (g : G k n) : gA A i g = GeneralLinearGroup.map (cA A i) g := Units.ext rfl

theorem E_le (i : ι) (x : EE k) : ‖A.E x i‖ ≤ ‖x‖ :=
  hom_le ((Pi.evalRingHom (fun _ : ι => ℂ) i).comp A.E.toRingHom) ((continuous_apply i).comp A.cont) x

theorem le_E [IsTotallyComplex k] (x : EE k) : ‖x‖ ≤ ‖A.E x‖ := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_⟩
  · exact ((InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)) w.2).elim
  · have := hom_le (((Pi.evalRingHom (fun _ => ℂ) w).comp (RingHom.snd _ _)).comp A.E.symm.toRingHom)
      ((continuous_apply w).comp (continuous_snd.comp A.conti)) (A.E x)
    simpa using this

theorem one_add_le [IsTotallyComplex k] (x : Ad k) : 1 + ‖pinf x‖ ≤ ∏ i, (1 + ‖cA A i x‖) := by
  have h1 : ∀ i, 1 ≤ 1 + ‖cA A i x‖ := fun i => by linarith [norm_nonneg (cA A i x)]
  have hs : ∀ i, 1 + ‖cA A i x‖ ≤ ∏ j, (1 + ‖cA A j x‖) := fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (by linarith [h1 i]) (Finset.one_le_prod₀ fun j _ => h1 j)
  have hP : 1 ≤ ∏ j, (1 + ‖cA A j x‖) := Finset.one_le_prod₀ fun j _ => h1 j
  have : ‖A.E (pinf x)‖ ≤ ∏ j, (1 + ‖cA A j x‖) - 1 :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
      have : 1 + ‖A.E (pinf x) i‖ ≤ _ := hs i
      linarith
  linarith [le_E A (pinf x)]

theorem nrm_eq (x : Ad k) : mixedEmbedding.norm (pinf x) = ∏ i, ‖cA A i x‖ ^ 2 := by
  rw [A.nrm]
  refine Finset.prod_congr rfl fun i _ => ?_
  show ‖cA A i x‖ ^ dd ℂ = _
  simp [dd]

theorem norm_complexComponent_pos (β : (Ad k)ˣ) (i : ι) : 0 < ‖cA A i β.val‖ := norm_pos_iff.2 (β.isUnit.map (cA A i)).ne_zero

theorem arch_le [IsTotallyComplex k] (β : (Ad k)ˣ) (R N : ℕ) :
    ∏ i, mx ‖cA A i β.val‖ ^ (2 * R) * ((1 + ‖cA A i β.val‖) ^ (N + 2 * (2 * R)))⁻¹ ≤
      (mixedEmbedding.norm (pinf β.val) ^ R)⁻¹ * ((1 + ‖pinf β.val‖) ^ N)⁻¹ := by
  calc _ ≤ ∏ i, (‖cA A i β.val‖ ^ (2 * R))⁻¹ * ((1 + ‖cA A i β.val‖) ^ N)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (maxInv_nonneg (norm_complexComponent_pos A β i)) _) (by positivity))
          fun i _ => real_pt (norm_complexComponent_pos A β i) (2 * R) N
    _ = (mixedEmbedding.norm (pinf β.val) ^ R)⁻¹ * ((∏ i, (1 + ‖cA A i β.val‖)) ^ N)⁻¹ := by
        rw [nrm_eq A, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_pow, Finset.prod_pow, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (one_add_le A _) N))
        (inv_nonneg.2 (pow_nonneg (mixedEmbedding.norm_nonneg _) _))

theorem loc {c : ℂ} {W : GL (Fin n) ℂ → ℂ} (h : IsWhittakerTypeWithGauges c W) : ∃ r : ℕ, ∀ (C : ℝ) (N : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ r' ≥ r,
    ∀ (y : GL (Fin n) ℂ) (t : Fin n → ℂˣ) (o : GL (Fin n) ℂ), Uni y → HasEntriesBoundedBy C o → (∃ j, t j = 1) →
      ‖W (y * dg t * o)‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ ^ r' * ((1 + ‖(rt t i).val‖) ^ N)⁻¹ := by
  obtain ⟨-, -, r, B, M, h⟩ := h
  refine ⟨n * r, fun C N => ⟨|B N * max C 1 ^ M N|, abs_nonneg _, fun r' hr y t o hy ho ⟨j0, h0⟩ => ?_⟩⟩
  have h := h o (max C 1) (le_max_right _ _) (fun a b => ⟨(ho a b).1.trans (le_max_left _ _), (ho a b).2.trans (le_max_left _ _)⟩)
    N y t 1 hy (by unfold IsUnitaryGL; simp)
  rw [mul_one, ← Finset.prod_filter] at h
  beta_reduce at h
  generalize B N * max C 1 ^ M N = B' at h ⊢
  have hD : 0 < ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hD]
  refine h.trans ?_
  have hh : 0 ≤ hgt t := Finset.prod_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _)
  calc B' * hgt t ^ r ≤ |B'| * hgt t ^ r := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |B'| * ((∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖) ^ n) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (torusHeight_le_pow_prod_maxInv t j0 h0) r) (abs_nonneg _)
    _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_P t) hr) (abs_nonneg _)

theorem uni_gA (i : ι) {y : G k n} (hy : Uni y) : Uni (gA A i y) := fun c d hcd => by
  change cA A i (y.val c d) = _
  rw [hy c d hcd]; split_ifs <;> simp

theorem arch [IsTotallyComplex k] {c : ℂ} {w : ι → GL (Fin n) ℂ → ℂ} (hw : ∀ i, IsWhittakerTypeWithGauges c (w i)) :
    ∃ r : ℕ, ∀ R ≥ r, ∀ (C : ℝ) (N : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → o ∈ BoundedEntriesSet₂ C → (∃ j, t j = 1) →
      ‖∏ i, w i (gA A i (y * dg t * o))‖ ≤ B * ∏ a : Fin n with a.val + 1 < n,
        (mixedEmbedding.norm (pinf (rt t a).val) ^ R)⁻¹ * ((1 + ‖pinf (rt t a).val‖) ^ N)⁻¹ := by
  choose r hr using fun i => loc (hw i)
  refine ⟨∑ i, r i, fun R hR C N => ?_⟩
  choose B B0 hB using fun i => hr i C (N + 2 * (2 * R))
  have P0 : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => B0 i
  refine ⟨∏ i, B i, P0, fun y t o hy ho ⟨j0, h0⟩ => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (maxInv_nonneg (norm_complexComponent_pos A _ i)) _) (by positivity)) fun a _ => arch_le A (rt t a) R N) P0)
  rw [norm_prod, Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have e : gA A i (y * dg t * o) = gA A i y * dg (fun j => Units.map (cA A i).toMonoidHom (t j)) * gA A i o := by
    rw [map_mul, map_mul, complexComponent_eq_map₂ A i (dg t), Proofs₂.MirabolicFactorization.map_diagonalUnits₂]
  rw [e]
  have ho' : HasEntriesBoundedBy C (gA A i o) := fun c d =>
    ⟨(E_le A i (pinf (o.val c d))).trans (ho c d).1.1, (E_le A i (pinf (o.inv c d))).trans (ho c d).2.1⟩
  have hri : r i ≤ 2 * R := by
    have := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have := hB i (2 * R) hri _ (fun j => Units.map (cA A i).toMonoidHom (t j)) _ (uni_gA A i hy) ho'
    ⟨j0, by show Units.map (cA A i).toMonoidHom (t j0) = 1; rw [h0, map_one]⟩
  simp only [← Proofs₂.MirabolicFactorization.unitsMap_root] at this
  exact this

end GeneralLinearForms.OneLevel.Gauge
