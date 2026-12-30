import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.JumpSurjective

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pt_main : PT_Cut p := by
  intro F _ _ _ _ _ _ m k D vo vt yo yt t hyo hyt hP hDc hrel hcov hconn hpres
  have hT : ∀ e, Cyc (yt e) ≤ D (vt e) := fun e =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (hyt e)) (hDc _)
  have hO : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e) := by
    intro e
    let K : Subgroup F := (D (vo e)).comap (MulAut.conj (t e)⁻¹).toMonoidHom
    have hKc : IsClosed (K : Set F) := by
      show IsClosed ((fun x => (t e)⁻¹ * x * (t e)⁻¹⁻¹) ⁻¹' (D (vo e) : Set F))
      exact (hDc _).preimage ((continuous_const.mul continuous_id).mul continuous_const)
    have hyK : yt e ∈ K := by
      show (t e)⁻¹ * yt e * (t e)⁻¹⁻¹ ∈ D (vo e)
      rw [eq_inv_of_mul_eq_one_right (hrel e)]
      convert inv_mem (hyo e) using 1
      group
    intro c hc
    have h1 := Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hyK) hKc hc
    have h2 : (t e)⁻¹ * c * (t e)⁻¹⁻¹ ∈ D (vo e) := h1
    simpa using h2
  have i1 : T2Space (pt_V D) := pt_sig_t2 (A := F) D hDc
  have i2 : TotallyDisconnectedSpace (pt_V D) := totallyDisconnectedSpace_sigma_quotient (A := F) D hDc
  have i3 : CompactSpace (pt_V D) := pt_sig_cpt (A := F) D
  have i4 : ContinuousSMul F (pt_V D) := pt_sig_cs (A := F) D
  have hsurj : ∀ a : pt_V D, (∃ z, pt_o D vo yt t hO z = a) ∨ ∃ z, pt_t D vt yt hT z = a := by
    intro a
    obtain ⟨v, y⟩ := a
    induction y using QuotientGroup.induction_on with | _ x => ?_
    obtain ⟨e, rfl | rfl⟩ := hcov v
    · refine Or.inl ⟨⟨e, ((x * (t e)⁻¹ : F) : F ⧸ Cyc (yt e))⟩, ?_⟩
      rw [pt_o_mk, inv_mul_cancel_right]
    · exact Or.inr ⟨⟨e, (x : F ⧸ Cyc (yt e))⟩, pt_t_mk hT e x⟩
  have hpa : ∀ f : locallyConstantModP p (pt_V D), (∀ z, f (pt_t D vt yt hT z) = f (pt_o D vo yt t hO z)) →
      ∃ s, ∀ a, f a = s := by
    intro f hf
    let b : Fin m → F → ZMod p := fun v x => f ⟨v, (x : F ⧸ D v)⟩
    have hb1 : ∀ v, IsLocallyConstant (b v) := fun v =>
      f.isLocallyConstant.comp_continuous (continuous_sigmaMk.comp (QuotientGroup.isQuotientMap_mk (D v)).continuous)
    have hb2 : ∀ (v : Fin m) (x : F), ∀ d ∈ D v, b v (x * d) = b v x := by
      intro v x d hd
      show f ⟨v, ((x * d : F) : F ⧸ D v)⟩ = f ⟨v, (x : F ⧸ D v)⟩
      rw [QuotientGroup.mk_mul_of_mem x hd]
    have hb3 : ∀ (e : Fin k) (x : F), b (vo e) (x * t e) = b (vt e) x := by
      intro e x
      show f ⟨vo e, ((x * t e : F) : F ⧸ D (vo e))⟩ = f ⟨vt e, (x : F ⧸ D (vt e))⟩
      rw [← pt_o_mk hO e x, ← pt_t_mk hT e x]
      exact (hf _).symm
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨v0⟩⟩
    · exact ⟨0, fun a => (hm.false a.1).elim⟩
    refine ⟨f ⟨v0, ((1 : F) : F ⧸ D v0)⟩, fun a => ?_⟩
    obtain ⟨v, y⟩ := a
    induction y using QuotientGroup.induction_on with | _ x => ?_
    exact hconn b hb1 hb2 hb3 v v0 x 1
  refine ⟨pt_V D, inferInstance, i3, i1, i2, inferInstance, i4, pt_o D vo yt t hO, pt_t D vt yt hT,
    fun v => ⟨v, ((1 : F) : F ⧸ D v)⟩,
    ⟨pt_o_cont hO, pt_t_cont hT, pt_o_smul hO, pt_t_smul hT, hsurj, hpa,
      fun h => edge_function_eq_jump_of_presentation p hP hyo hyt hrel hconn hpres hO hT h⟩, fun v => pt_stab v, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨v, y⟩ := a
    induction y using QuotientGroup.induction_on with | _ x => ?_
    exact ⟨v, x, pt_smul_one v x⟩
  · intro v v' f hf
    rw [pt_smul_one] at hf
    exact congrArg Sigma.fst hf
  · intro e
    refine ⟨?_, pt_t_mk hT e 1⟩
    show pt_o D vo yt t hO ⟨e, ((1 : F) : F ⧸ Cyc (yt e))⟩ = _
    rw [pt_o_mk, pt_smul_one, one_mul]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
