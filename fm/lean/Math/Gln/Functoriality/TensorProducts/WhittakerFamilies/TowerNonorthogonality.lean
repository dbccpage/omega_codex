import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
open Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.N
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open SymplecticTransfer (rt Jn)
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜}
def TowerNonorthogonalityInRank (C : CF 𝕜) (b : Bool) (n : ℕ) : Prop := ∀ (p : Fin n → PP C) (d : Fin n → ℝ), StrictAnti d → ∀ e > (0 : ℝ),
  ∃ Vc ∈ 𝓝 (1 : G 𝕜 n), ∀ Vb ∈ 𝓝 (1 : G 𝕜 n), ∃ f V, WhittakerPairFamily₂ C b p d f V ∧ Tow C b n (List.ofFn p) (V 0) ∧
    (∀ g, f 0 g ≠ 0 → ∃ b v, IsLowerTriangularGL₃ b ∧ v ∈ Vb ∧ g = b * v) ∧ (∀ g ∈ Vc, IsInPositiveCone e (f 0 g)) ∧ f 0 1 ≠ 0
theorem fr_mem (n : ℕ) : {X : Matrix (Fin n) (Fin (n + 1)) 𝕜 | (1 / 2 : ℝ) ≤ ‖(LeftSquareBlock X).det‖} ∈ 𝓝 (E0 𝕜 n) := by
  have c : Continuous fun X : Matrix (Fin n) (Fin (n + 1)) 𝕜 => ‖(LeftSquareBlock X).det‖ := (continuous_LK.matrix_det).norm
  have h : (1 / 2 : ℝ) < ‖(LeftSquareBlock (E0 𝕜 n)).det‖ := by rw [LK_E0_eq_one]; norm_num
  exact (continuousAt_const.eventually_lt c.continuousAt h).mono fun X hX => hX.le
theorem inductive_statement_all_ranks (L : LF C) (hP : PairFamilyClosureProperties) (b : Bool) : ∀ n, TowerNonorthogonalityInRank C b n
  | 0 => fun p d _ e he => ⟨univ, univ_mem, fun Vb hVb => ⟨_, _, (hP 𝕜 C L b).1 p d, by simpa using Tow.nil 1, fun g _ =>
      ⟨g, 1, fun r => r.elim0, mem_of_mem_nhds hVb, (mul_one g).symm⟩, fun g _ => by simp [IsInPositiveCone, he.le], by simp⟩⟩
  | n + 1 => fun p d hd e he => by
    have he1 : 0 < min e 1 / 9 := by positivity
    have he2 : min e 1 / 9 ≤ 1 / 9 := by have := min_le_right e 1; linarith
    have he3 : 9 * (min e 1 / 9) ≤ e := by have := min_le_left e 1; linarith
    generalize min e 1 / 9 = e1 at he1 he2 he3
    have hq := C.qc (p 0).1 (p 0).2
    have hd' : StrictAnti (Fin.tail d) := fun a c h => hd (Fin.succ_lt_succ_iff.2 h)
    obtain ⟨V1, hV1, H⟩ := inductive_statement_all_ranks L hP b n (Fin.tail p) (Fin.tail d) hd' e1 he1
    obtain ⟨Vc, hVc, W0, hW0, hc⟩ := exists_nhds_isInPositiveCone_char_det hq he1 hV1
    refine ⟨Vc, hVc, fun Vb hVb => ?_⟩
    obtain ⟨V2, hV2, W, hW, hw⟩ := exists_nhds_topRows_eq_mul hVb
    obtain ⟨f, V, pf, tw, h1, h2, h3⟩ := H V2 hV2
    obtain ⟨Cc, hCc, hCn⟩ := exists_compact_mem_nhds (1 : G 𝕜 n)
    obtain ⟨Φ, hp, hsu, h1n⟩ := exB (x0 := E0 𝕜 n) (inter_mem (inter_mem (inter_mem hW hW0) (preimage_LK_mem_nhds_E0 (im_mem hCn))) (fr_mem n))
    have q := ((hP 𝕜 C L b).2 n _ _ f V hd' pf).1 (p 0) (d 0) Φ ⟨1 / 2, by norm_num, fun X hX => (hsu X hX).2⟩
      fun a => hd (Fin.succ_pos a)
    rw [Fin.cons_self_tail, Fin.cons_self_tail] at q
    refine ⟨_, _, q, ?_, ?_, ?_, ?_⟩ <;> simp only [zero_mul, add_zero]
    · have := Tow.cons (p 0) Φ tw
      rwa [List.ofFn_succ, ← Multiset.cons_coe]
    · exact fun g hg => exists_lowerTriangular_mul_of_godementSection_ne_zero hw h1 (fun x hx => (hsu x hx).1.1.1) g hg
    · exact fun g hg => (isInPositiveCone_godementSection he1.le he2 hp (fun x hx => (hsu x hx).1.1.2) h2 (hc g hg).1 (hc g hg).2).mono he3
    · exact godementSection_one_ne_zero hq he1.le (by linarith) hp (fun x hx => (hsu x hx).1.1.2) h2 (hc 1 (mem_of_mem_nhds hVc)).2
        (pf.sec 0).1 h3 h1n hCc (fun x hx => by
          obtain ⟨c, hc', ec⟩ := (hsu x hx).1.2
          exact ⟨c, hc', ec⟩)
theorem ex_K {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {D : Fn 𝕜 n} (h : IsLowerBorelSection χ D) (h0 : D ≠ 0) : ∃ k ∈ MaximalCompactGL 𝕜 n, D k ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨b, k, hk, hb, e⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ (Jn n 𝕜 * g)
  have JJ : Jn n 𝕜 * Jn n 𝕜 = 1 := by
    have := G4.J_conj (1 : G 𝕜 n)
    refine Units.ext (Matrix.ext fun r c => ?_)
    have := this r c
    rw [mul_one] at this
    rw [this]
    simp [Matrix.one_apply]
  have e1 : g = (Jn n 𝕜 * b * Jn n 𝕜) * (Jn n 𝕜 * k) := by
    have : g = Jn n 𝕜 * (b * k) := by rw [← e, ← mul_assoc, JJ, one_mul]
    rw [this, mul_assoc _ (Jn n 𝕜), ← mul_assoc (Jn n 𝕜) (Jn n 𝕜) k, JJ, one_mul, mul_assoc]
  have low : (Jn n 𝕜 * b * Jn n 𝕜).valᵀ.BlockTriangular id := fun i j hij => by
    rw [transpose_apply, G4.J_conj]
    exact hb (Fin.rev_lt_rev.2 hij)
  refine ⟨_, mul_mem G4.J_mem hk, fun z => hg ?_⟩
  rw [e1, h.2 _ _ low, z, mul_zero]; rfl
end FontaineMazurTheory.Z.N
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity N
open SymplecticTransfer (rt)
theorem nzT (hT : TowerClosure₂) (hP : PairFamilyClosureProperties) : TowersNotOrthogonalToDual := by
  intro 𝕜 _ C L b n p d D hd hD D0
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨k₀, hk₀, n0⟩ := ex_K hD D0
  obtain ⟨Vc, hVc, H⟩ := inductive_statement_all_ranks L hP b n p d hd (1 / 4) (by norm_num)
  have cU : ContinuousAt (fun u : G 𝕜 n => (D k₀)⁻¹ * D (u * k₀)) 1 :=
    (continuous_const.mul (hD.1.comp (continuous_id.mul continuous_const))).continuousAt
  have hU : ∀ᶠ u in 𝓝 (1 : G 𝕜 n), IsInPositiveCone (1 / 4) ((D k₀)⁻¹ * D (u * k₀)) :=
    cU.eventually (by simpa only [one_mul, inv_mul_cancel₀ n0] using eventually_isInPositiveCone_nhds_one (e := 1 / 4) (by norm_num))
  obtain ⟨Vb, hVb, hK⟩ := exists_unitary_diagonal_mul_of_lowerTriangular_mul (inter_mem hU hVc)
  obtain ⟨f, V, pf, tw, h1, h2, h3⟩ := H Vb hVb
  refine ⟨_, _, ((hP 𝕜 C L b).2 n p d f V hd pf).2.2.1 k₀⁻¹, (hT 𝕜 C L b n _ _ tw).2.2.1 _, fun z => ?_⟩
  have hF := pf.sec 0
  have cz : Continuous fun k : MaximalCompactGL 𝕜 n => (D k₀)⁻¹ * (D k * f 0 (k * k₀⁻¹)) :=
    continuous_const.mul ((hD.1.comp continuous_subtype_val).mul (hF.1.comp (continuous_subtype_val.mul continuous_const)))
  have hcn : ∀ k : MaximalCompactGL 𝕜 n, IsInPositiveCone (1 / 2) ((D k₀)⁻¹ * (D k * f 0 (k * k₀⁻¹))) := fun k => by
    by_cases h0 : f 0 (k * k₀⁻¹) = 0
    · rw [h0, mul_zero, mul_zero]; exact isInPositiveCone_zero
    · obtain ⟨b', v, hb, hv, e⟩ := h1 _ h0
      obtain ⟨z, -, u, hu, e'⟩ := hK _ (mul_mem k.2 (inv_mem hk₀)) b' v hb hv e
      have ek : k.1 = dK z * (u * k₀) := by rw [← mul_assoc, ← e', inv_mul_cancel_right]
      have hw : (∏ a, inducingCharacterOnLine C p d 0 a (z a).1) ≠ 0 :=
        norm_ne_zero_iff.1 (by rw [w_norm (χ := inducingCharacterOnLine C p d 0) fun a x hx => (C.qc _ _).un x hx]; exact one_ne_zero)
      rw [e', ek, apply_dK_mul_of_lsec hD, apply_dK_mul_of_lsec hF, Finset.prod_inv_distrib]
      have := (IsInPositiveCone.mul hu.1 (h2 u hu.2)).mono (e' := 1 / 2) (by norm_num)
      convert this using 1
      field_simp
  have lo := int_lo le_rfl hcn (cz.integrable_of_hasCompactSupport (μ := hm _) (HasCompactSupport.of_compactSpace _))
  have pos : 0 < ∫ k : MaximalCompactGL 𝕜 n, ‖(D k₀)⁻¹ * (D k * f 0 (k * k₀⁻¹))‖ ∂hm _ :=
    cz.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _)
      (x := ⟨k₀, hk₀⟩) (norm_ne_zero_iff.2 (by
        simp only [mul_inv_cancel]
        exact mul_ne_zero (inv_ne_zero n0) (mul_ne_zero n0 h3)))
  rw [integral_const_mul, show ∫ k : MaximalCompactGL 𝕜 n, D k * f 0 (k * k₀⁻¹) ∂hm _ = 0 from z] at lo
  simp only [mul_zero, norm_zero] at lo
  linarith
end FontaineMazurTheory.Z
