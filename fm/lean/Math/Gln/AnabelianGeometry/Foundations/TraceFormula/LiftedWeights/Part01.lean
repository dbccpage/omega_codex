import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

variable {X : Ce ka K} {x : P ka K}
theorem cong_of_mem_extension_subgroup {t N m I V} (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) (hm : ∀ h : GL (Fin k) K, h ∈ OnePlusExtendedSubalgebra (one ka K) I ↔ Cong x m h) (hV : liesOverPlace₄ X x V) {κ} (h : κ ∈ OnePlusExtendedSubalgebra X I) : Cong V m κ := by
  refine (cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ _).2 ⟨mem_Kx_of_sub_one_mem_constantExtensionSpan H hI.2.1 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI h) hV, ?_⟩
  rw [← map_zpow₀, ← map_zpow₀]
  refine constantExtensionSpan_le_boundedValuationMatrices hV _ (constantExtensionSpan_mono (fun y hy => ?_) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI h))
  obtain ⟨g, e⟩ := exists_unit_eq_one_add_of_nil hI.2.1 hy
  have := ((cong_iff_sub_one_mem_boundedValuationMatrices H.un _ _).1 ((hm g).1 (mem_onePlusExtendedSubalgebra_of_eq_one_add e hy))).2
  rwa [e, add_sub_cancel_left, ← map_zpow₀] at this

theorem liftedWeights_one_of_traceFormula : E0 → ClosureApproximationDescent → WeightLiftsMatch → BaseChangeBasicFacts → LiftedWeightFirstClaim := by
  rintro h hB - - ka K Om _ _ _ _ gen K0 om ψ k F pi T un - X m D l Φ δ g₀ hX hD - hl ⟨W', hW, H⟩ hP hs
  obtain ⟨g, hg⟩ := exists_local_twistedConj_ne_zero_of_support h hB hX (by omega) hD H hl hs hD.1
  obtain ⟨h1, h2⟩ := mem_jj_and_ne_zero_of_bx_ne_zero hg
  rw [show CentralShiftAtPlace D 0 D.z = 1 by simp [CentralShiftAtPlace], inclusion_scalar_one, one_mul] at h1 h2
  have H := localExtensionProperties_of_isUnif h hX hD.2.1
  obtain ⟨c, hc, κ, hκ, γ, γ', e1, e2, -, e3, e4⟩ := lifted_weight_value H hD hD.1 (hW _ hD.1) h1
  obtain ⟨V, hV⟩ := H.ex
  have hI := (hD.2.2.2.2 _ hD.1).1
  have hJ := nl_and_subset_of_mem_support hD hD.1
  rw [e4, ← mul_inv_cancel_left g₀ (γ * γ'), hP.2.2.2.2] at h2
  have h3 : Cong D.z m (g₀⁻¹ * γ) := by
    simpa [mul_assoc] using cong_mul_inv (by_contra fun e => h2 (if_neg e)) ((hP.2.1 γ').1 (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem e3))
  have h4 : Cong V m (io X (g₀⁻¹ * γ)) := (cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ _).2 ⟨mem_level_zero_iff_forall_over.1 (io_mem_kb_zero H h3.1) V hV, by
    rw [io_val_sub_one, baseChange_mem_boundedValuationMatrices_iff H hV]; exact h3.2 _ H.un⟩
  have h5 : ∀ n, Cong V m ((nm (tg X) n c)⁻¹ * nm (tg X) n (c * κ)) := fun n => by
    induction n with
    | zero => simpa [nm] using B2.cong_one₂ V m
    | succ n ih =>
      have := mul_mem (cong_iff_mem_localCongruenceSubgroup.1 (cong_conj_of_mem_kx (mem_level_zero_iff_forall_over.1 (mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ.1 (nm_tg_mem_jj hX (onePlusExtendedSubalgebra_mono hJ.2.2 hc) n).2) V hV) ih))
        (cong_iff_mem_localCongruenceSubgroup.1 (cong_of_mem_extension_subgroup H hI hP.2.1 hV (nm_tg_mem_jj hX hκ n).2))
      simpa only [twistedNorm_succ, iterate_map_mul, _root_.mul_inv_rev, mul_assoc, cong_iff_mem_localCongruenceSubgroup] using this
  refine ⟨V, g, hV, ?_⟩
  have := mul_mem (cong_iff_mem_localCongruenceSubgroup.1 h4) (cong_iff_mem_localCongruenceSubgroup.1 (h5 X.n))
  rw [← norm_twistedConj_of_localExtension H, e1]
  rwa [map_mul, map_inv, ← e2, mul_assoc, TwistedNorm₃, mul_inv_cancel_left] at this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
