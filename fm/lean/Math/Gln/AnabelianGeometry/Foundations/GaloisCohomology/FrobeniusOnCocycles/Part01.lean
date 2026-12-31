import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CongruenceSubgroups
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart01
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem one (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hF : F ∈ H) {z : GK K → Fin d → PadicAlgClosure₃ l} {c : ℝ} (hc : ∀ g, ‖z g‖ ≤ c) (h0 : z g ≠ 0) {b : PadicAlgClosure₃ l}
    (h : ∀ g, b • z g = du f F *ᵥ z (F⁻¹ * g * F)) : ‖b‖ = 1 := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨C, hC⟩ := (H.isClosed_of_isOpen hH).isCompact.exists_bound_of_continuousOn (f := fun g (x : Fin d × Fin d) => du f g x.1 x.2)
    (continuousOn_pi.2 fun x => (continuous_id.matrix_elem _ _).comp_continuousOn (dualRep_continuousOn hR))
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 H.one_mem)
  have m : ∀ a ∈ H, ∀ g, ‖du f a *ᵥ z g‖ ≤ C * c := fun a ha g =>
    (mv C0 (fun i j => (norm_le_pi_norm (fun x : Fin d × Fin d => du f a x.1 x.2) (i, j)).trans (hC a ha)) _).trans (mul_le_mul_of_nonneg_left (hc g) C0)
  have k : ∀ k g, b ^ k • z g = du f (F ^ k) *ᵥ z ((F ^ k)⁻¹ * g * F ^ k) := fun k => by
    induction k with
    | zero => simp [dualRep_map_one hR.1]
    | succ k ih =>
      intro g
      rw [pow_succ', mul_smul, ih, ← mulVec_smul, h, dualRep_mulVec_dualRep_mulVec hR.1 (H.pow_mem hF k) hF, pow_succ]; simp [mul_assoc]
  have z0 := norm_pos_iff.2 h0
  refine le_antisymm (not_lt.1 fun q => ?_) (not_lt.1 fun q => ?_)
  · obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_atTop_of_one_lt q).atTop_mul_const z0).eventually_gt_atTop (C * c)).exists
    have := m _ (H.pow_mem hF j) ((F ^ j)⁻¹ * g * F ^ j)
    rw [← k, norm_smul, norm_pow] at this
    exact hj.not_ge this
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg b) q).mul_const (C * c)
    rw [zero_mul] at this
    obtain ⟨j, hj⟩ := (this.eventually (gt_mem_nhds z0)).exists
    have e := congrArg (du f (F ^ j)⁻¹ *ᵥ ·) (k j (F ^ j * g * (F ^ j)⁻¹))
    simp only [dualRep_mulVec_dualRep_mulVec hR.1 (H.inv_mem (H.pow_mem hF j)) (H.pow_mem hF j), mulVec_smul, mul_assoc, inv_mul_cancel, dualRep_map_one hR.1, one_mulVec, mul_one, inv_mul_cancel_left] at e
    rw [← e, norm_smul, norm_pow] at hj
    exact hj.not_ge (mul_le_mul_of_nonneg_left (m _ (H.inv_mem (H.pow_mem hF j)) _) (by positivity))
theorem n1 (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hF : F ∈ H) : ∀ b ∈ (du f F).charpoly.roots, ‖b‖ = 1 := fun b hb => by
  obtain ⟨v, h0, e⟩ := MatrixCongruenceSubgroups.eig hb
  exact one (g := 1) hH hR hF (z := fun _ => v) (fun _ => le_rfl) h0 fun _ => e.symm
theorem n2 (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hF : F ∈ H) [Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f)] {T} (hT : TT p H Z f F T) : ∀ b ∈ T.charpoly.roots, ‖b‖ = 1 := fun b hb => by
  obtain ⟨z, hz⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T b).2 (Polynomial.isRoot_of_mem_roots hb)).exists_hasEigenvector
  obtain ⟨z1, z2, -⟩ := mem_geometricCocycles.1 z.2
  obtain ⟨c, hc⟩ := (isCompact_iff_compactSpace.2 (cpt (p := p) hH)).exists_bound_of_continuousOn z1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 fun e : z.1 = 0 => hz.2 (Subtype.ext e)
  refine one hH hR hF (c := c) (fun g => ?_) hg fun g => by rw [← hT, hz.apply_eq_smul]; rfl
  by_cases q : g ∈ GeometricGaloisSubgroup₇ p H
  · exact hc g q
  · rw [z2 g q, norm_zero]; exact (norm_nonneg _).trans (hc 1 (one_mem _))
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f1_holds₂ : F1 := by
  intro l p _ ka K _ _ _ hB H Z d f hH hR
  obtain ⟨r, F, h1, h2, h3, h4, h5, -⟩ := cs hB hH
  refine ⟨F, h4, r, h1, by simpa [IsFrobeniusPowerOnConstants] using h5 1, h2, fun s _ => ?_, n1 hH hR h4, fun T => n2 hH hR h4⟩
  rcases {n | ∃ g ∈ H, Fr p g s n}.eq_empty_or_nonempty with e | e
  · rw [dg, e, Nat.sInf_empty]; exact dvd_zero r
  · obtain ⟨g, hg, k⟩ := Nat.sInf_mem e
    exact h3 g hg _ (actsAsFrobeniusPow_of_valuation_sub_lt_one hB k.2.2)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart01
