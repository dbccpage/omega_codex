import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.MirabolicBoxIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.EntrywiseMeasure
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Metric SymplecticTransfer Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_3 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
local instance (priority := high) instMeasurableSpaceForallKernelFinitenessDatum_jT : MeasurableSpace (Fin m → x.K) := MeasurableSpace.pi
local instance (priority := high) : MeasurableSpace (Mx x m) := MeasurableSpace.pi
variable {χ : AddChar x.K Circle}
theorem chi_triv (hc : Continuous χ) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : x.K, ‖a‖ ≤ δ → χ a = 1 := by
  have hV : {a : x.K | 0 < ((χ a : ℂ)).re} ∈ 𝓝 (0 : x.K) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp hc))).mem_nhds (by simp [Function.comp])
  obtain ⟨ε, ε0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  refine ⟨ε, ε0, fun a ha => ?_⟩
  let c : ℕ → ℝ := fun k => ((χ (2 ^ k • a) : ℂ)).re
  have hpos : ∀ k, 0 < c k := fun k => hε (by
    simpa using (IsUltrametricDist.norm_nsmul_le a (2 ^ k)).trans ha)
  have hn : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; linarith
  have hstep : ∀ k, c (k + 1) = 2 * c k ^ 2 - 1 := fun k => by
    simp only [c]; rw [pow_succ, mul_comm (2 ^ k) 2, mul_smul, two_nsmul, AddChar.map_add_eq_mul, Circle.coe_mul, Complex.mul_re]
    have := hn (χ (2 ^ k • a)); linarith
  have hle : ∀ k, c k ≤ 1 := fun k => by
    have := hn (χ (2 ^ k • a)); simp only [c]; nlinarith
  have hgrow : ∀ k, 2 ^ k * (1 - c 0) ≤ 1 - c k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [hstep, pow_succ]; nlinarith [hpos k, hle k]
  have h1 : c 0 = 1 := by
    by_contra h
    have h' : 0 < 1 - c 0 := by have := hle 0; rcases this.lt_or_eq with h2 | h2 <;> [linarith; exact absurd h2 h]
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - c 0)) (one_lt_two : (1 : ℝ) < 2)
    rw [div_lt_iff₀ h'] at hk
    linarith [hgrow k, hpos k]
  have h2 := hn (χ a)
  simp only [c, pow_zero, one_smul] at h1
  refine Circle.ext (Complex.ext (by simpa using h1) ?_)
  simp only [Circle.coe_one, Complex.one_im]; nlinarith
theorem Ann_ball (hc : Continuous χ) (s : x.K) : ∃ δ : ℝ, 0 < δ ∧ closedBall (0 : x.K) δ ⊆ Ann χ s := by
  obtain ⟨δ, δ0, h⟩ := chi_triv hc
  refine ⟨δ / (‖s‖ + 1), by positivity, fun a ha c hc' => h _ ?_⟩
  rw [mem_closedBall_zero_iff] at ha
  rw [norm_mul]
  refine (mul_le_mul ha (hc'.trans (le_add_of_nonneg_right zero_le_one) : ‖c‖ ≤ ‖s‖ + 1) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_cancel₀]; positivity
theorem Ann_closed (hc : Continuous χ) (s : x.K) : IsClosed (Ann χ s) := by
  simp only [Ann, Set.setOf_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_eq (hc.comp (continuous_id.mul continuous_const)) continuous_const

def P0 (χ : AddChar x.K Circle) (t : ℕ → x.K) {m : ℕ} (h : Matrix (Fin m) (Fin m) x.K) : Prop :=
  ∀ i j, ‖h i j‖ ≤ 1 ∧ (j ≤ i → h i j - (1 : Matrix (Fin m) (Fin m) x.K) i j ∈ Ann χ (t (i + 1)))
variable {t : ℕ → x.K}
theorem integral_and_norm_det_eq_one_of_box (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1) {q : Matrix (Fin m) (Fin m) x.K} (hq : Q0 χ t q) :
    IsIntegralMatrix₃ x.v q ∧ ‖q.det‖ = 1 := by
  have hd : ∀ i, ‖q i i‖ = 1 := fun i => by
    have h := hq i i; rw [if_neg (lt_irrefl i), one_apply_eq] at h
    have h' := hs _ _ h
    have h1 : q i i = 1 + (q i i - 1) := by ring
    rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h'.ne'), norm_one, max_eq_left h'.le]
  refine ⟨fun i j => ?_, ?_⟩
  · have h := hq i j
    split_ifs at h with hij
    · simp [h]
    · rcases eq_or_ne i j with rfl | e
      · exact (hd i).le
      · rw [one_apply_ne e, sub_zero] at h; exact (hs _ _ h).le
  · have hL : q.IsLowerTriangular := fun i j hij => by
      have h := hq i j
      rwa [if_pos (by simpa using hij)] at h
    rw [det_of_isLowerTriangular q hL, norm_prod, Finset.prod_eq_one fun i _ => hd i]
theorem norm_det_eq_one_of_UQ (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1) {h : Matrix (Fin m) (Fin m) x.K} (hh : MemUnipotentMulBox χ t h) :
    ‖h.det‖ = 1 := by
  obtain ⟨u, q, hu, hq, rfl⟩ := hh
  rw [det_mul, det_of_isUpperTriangular fun i j hij => (hu i j (le_of_lt hij)).trans (one_apply_ne (ne_of_gt hij)),
    Finset.prod_eq_one fun i _ => (hu i i le_rfl).trans (one_apply_eq i), one_mul]
  exact (integral_and_norm_det_eq_one_of_box hs hq).2
theorem UQ_of_P0_of_monotone_norm (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1) (hmono : Monotone fun j => ‖t j‖) : ∀ {m : ℕ} {h : Matrix (Fin m) (Fin m) x.K},
    P0 χ t h → MemUnipotentMulBox χ t h := by
  intro m; induction m with
  | zero => exact fun {h} _ => ⟨1, 1, IsUpperUnitriangularMatrix₄.one, fun i => i.elim0, Matrix.ext fun i => i.elim0⟩
  | succ m ih =>
    intro h hh
    obtain ⟨A, c, r, d, rfl⟩ := exists_eq_borderedMatrix h
    have hr : ∀ j, r j ∈ Ann χ (t (m + 1)) := fun j => by
      simpa [one_apply_ne (Fin.castSucc_lt_last j).ne'] using (hh (Fin.last m) j.castSucc).2 (Fin.castSucc_lt_last j).le
    have hd : d - 1 ∈ Ann χ (t (m + 1)) := by simpa using (hh (Fin.last m) (Fin.last m)).2 le_rfl
    have hd1 : ‖d‖ = 1 := by
      have h' := hs _ _ hd
      rw [show d = 1 + (d - 1) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h'.ne'),
        norm_one, max_eq_left h'.le]
    have hd0 : d ≠ 0 := norm_pos_iff.1 (by rw [hd1]; exact one_pos)
    have hP : P0 χ t (A - of fun i j => c i * d⁻¹ * r j) := fun i j => by
      have hA := hh i.castSucc j.castSucc
      have hc : ‖c i * d⁻¹‖ ≤ 1 := by
        simpa [norm_mul, norm_inv, hd1] using (hh i.castSucc (Fin.last m)).1
      refine ⟨?_, fun hij => ?_⟩
      · show ‖A i j - c i * d⁻¹ * r j‖ ≤ 1
        refine norm_sub_le_of_le_local (by simpa using hA.1) ?_
        rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hs _ _ (hr j)).le
      · have h1 := hA.2 (by simpa using hij)
        simp only [Fin.val_castSucc, B4, of_apply, Fin.lastCases_castSucc] at h1
        simp only [one_apply, Fin.castSucc_inj] at h1
        have h2 : (c i * d⁻¹) * r j ∈ Ann χ (t (i + 1)) := by
          refine Ann_mul ?_ hc
          intro b hb; refine hr j b ?_
          exact hb.trans (hmono (by omega))
        have h3 : -((c i * d⁻¹) * r j) ∈ Ann χ (t (i + 1)) := by
          have := Ann_mul h2 (o := -1) (by simp); simpa using this
        show A i j - c i * d⁻¹ * r j - _ ∈ _
        simpa [one_apply, sub_right_comm, ← sub_eq_add_neg] using Ann_add h1 h3
    obtain ⟨u, q, hu, hq, e⟩ := ih hP
    refine ((UQ_B4_mul_B4_iff hd0 hr hd _ (d⁻¹ • c)).2 ⟨u, q, hu, hq, e⟩).elim fun u' ⟨q', h1, h2, h3⟩ => ⟨u', q', h1, h2, ?_⟩
    rw [← h3, borderedMatrix_mul]
    congr 1
    · refine Matrix.ext fun i j => ?_; simp; ring
    · funext i; simp [hd0]
    · funext j; simp
    · simp
theorem P0_iff (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1) (hmono : Monotone fun j => ‖t j‖)
    {h : Matrix (Fin m) (Fin m) x.K} (hi : IsIntegralMatrix₃ x.v h) : MemUnipotentMulBox χ t h ↔ P0 χ t h := by
  refine ⟨fun ⟨u, q, hu, hq, e⟩ i j => ⟨hi i j, fun hij => ?_⟩, UQ_of_P0_of_monotone_norm hs hmono⟩
  obtain ⟨qi, qd⟩ := integral_and_norm_det_eq_one_of_box hs hq
  have q0 : q.det ≠ 0 := norm_pos_iff.1 (by rw [qd]; exact one_pos)
  have hu1 : IsIntegralMatrix₃ x.v u := by
    have hk : GeneralLinearGroup.mkOfDetNeZero q q0 ∈ IntegralGLSubgroup x.v (Fin m) := mem_integralGL_iff_norm_det.2 ⟨qi, qd⟩
    have := IsIntegralMatrix₃.mul hi (mem_integralGLSubgroup.1 hk).2
    rwa [e, Matrix.mul_assoc, show q * ((GeneralLinearGroup.mkOfDetNeZero q q0)⁻¹).val = 1 from
      (GeneralLinearGroup.mkOfDetNeZero q q0).mul_inv, Matrix.mul_one] at this
  have key : ∀ l, i < l → u i l * q l j ∈ Ann χ (t (i + 1)) := fun l hl => by
    refine Ann_mul ?_ (hu1 i l)
    have h := hq l j
    rw [if_neg (not_lt.2 (hij.trans hl.le)), one_apply_ne (hij.trans_lt hl).ne', sub_zero] at h
    exact Ann_anti (hmono (by simp [hl.le])) h
  rw [e, Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hu i i le_rfl, one_apply_eq, one_mul,
    add_sub_assoc]
  refine Ann_add (Finset.sum_induction _ (· ∈ Ann χ (t (i + 1))) (fun a b => Ann_add) Ann_zero fun l hl => ?_) ?_
  · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
    · rw [hu i l h.le, one_apply_ne h.ne', zero_mul]; exact Ann_zero
    · exact key l h
  · have := hq i j; rwa [if_neg (not_lt.2 hij)] at this
end ArtinGaloisProofs.SplitInversionFormula
