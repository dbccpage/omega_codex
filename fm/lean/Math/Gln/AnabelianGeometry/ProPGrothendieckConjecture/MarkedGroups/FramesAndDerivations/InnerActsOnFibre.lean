import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.SmallFramedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.SubFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part16

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X)
theorem exists_continuous_retraction : ∃ g : X.Q →* M.B.Q, Continuous g ∧ ∀ y, g (M.f y) = y := by
  obtain ⟨F, a, b⟩ := exists_continuous_family_lift_of_isFreeProPOn (show IsFreeProPOn₄ p X.z from X.fr) M.B.pro
  have c := a.comp (Continuous.prodMk_right (Sum.elim M.B.z 1 ∘ M.e.symm))
  exact ⟨_, c, continuous_hom_ext_free_generators₂ M.B.pro M.B.fr (a := .comp _ M.f) (b := .id _) (c.comp M.con.2.1) continuous_id fun i =>
    (congrArg _ (congrFun M.gen.1 i)).trans ((b _ _).trans (by simp))⟩
theorem mark_pow_eq_of_conj_mark {B : Fr p} (N : FrameMarks B) {c s t} (o : s * N.x c * s⁻¹ = N.v c t) : N.v c t = N.x c := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p B.odd B.Q _ _ _ _ _ B.pro N.ms
  obtain ⟨m, d⟩ := Subgroup.topologicalClosure_minimal (t := (N.v c).range) _ (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range (N.con c)).isClosed
    (h3 c c s _ (h1 c).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) (o ▸ CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p (N.v c) (N.con c) t)).2
  rw [← o, ← d, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
theorem exists_fibre_element_of_inner_below (a : X.E) {y} (h : M.B.κ (M.φ a) = M.B.κ (M.B.j y)) : ∃ q, X.κ a = X.κ (X.j q) := by
  obtain ⟨g, cg, gf⟩ := exists_continuous_retraction M
  have fi : Function.Injective M.f := Function.LeftInverse.injective gf
  choose τ hτ using fun c => (M.lop a c).2
  obtain ⟨q, rfl⟩ := M.N.fu.2.1 y
  have z : ∀ c, X.κ a (M.ζ c) = M.f (τ c) * M.ζ c := fun c => by rw [hτ, inv_mul_cancel_right]
  obtain ⟨b, b1, b2⟩ := M.sur (M.B.j (M.N.i q)) τ (fi (by rw [hτ, M.gen.2.1]; simp)) fun c => ⟨by
    have k : M.B.κ (M.φ a) (M.N.x c) = τ c * M.N.v c (.ofAdd (X.χ a * 1)) * (τ c)⁻¹ := fi (by
      rw [M.auxiliaryFullCondition.1, ← mul_inv_eq_iff_eq_mul.2 (M.gen.2.2.1 c _), map_mul, map_mul, map_inv, (M.lop a c).1, z, map_mul M.f, map_mul M.f, map_inv M.f, ← mul_inv_eq_iff_eq_mul.2 (M.gen.2.2.1 c _)]
      group)
    rw [character_incl_eq_one, ← h, k, mark_pow_eq_of_conj_mark M.N (s := (τ c)⁻¹ * q)]
    · rfl
    rw [h, (M.N.fu.2.2 1 _).2, MulAut.conj_apply] at k
    calc _ = (τ c)⁻¹ * (q * M.N.x c * q⁻¹) * τ c := by group
      _ = _ := by rw [k]; group, fun l o => by
    have := X.sm a (l.comp g) (o.comp cg) (M.ζ c)
    rwa [div_eq_mul_inv, ← hτ, MonoidHom.comp_apply, gf] at this⟩
  obtain ⟨w, rfl⟩ := M.auxiliaryFullCondition.2.2.2.1.ge (show M.φ b ∈ M.B.j.range from ⟨_, b1.symm⟩)
  have ce : ∀ e, Continuous (X.κ e) := fun e => X.con.2.2.comp (Continuous.prodMk_right e)
  refine ⟨w, MulEquiv.ext (continuous_hom_ext_free_generators₂ X.pro X.fr (a := (X.κ a).toMonoidHom) (b := (X.κ (X.j w)).toMonoidHom) (ce _) (ce _) fun i => show X.κ a _ = X.κ _ _ from ?_)⟩
  obtain ⟨i | c, rfl⟩ := M.e.surjective i
  · rw [← show M.f (M.B.z i) = X.z (M.e (.inl i)) from congrFun M.gen.1 i, ← M.auxiliaryFullCondition.1, ← M.auxiliaryFullCondition.1, h, b1]
  · rw [← show M.ζ c.succ = X.z (M.e (.inr c)) from congrFun M.gen.2.1 c.succ, z, b2]
theorem mul_self_eq_neg_of_isSemisimple_of_charpoly_roots {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ_[p]} (ss : Module.End.IsSemisimple (toLin' A)) (w : ∀ z, A.charpoly.IsRoot z → z = 0 ∨ z = -1) : A * A = -A := by
  refine toLin'.injective (LinearMap.ext fun c => ?_)
  refine (ss.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v h => ?_) : ⊤ ≤ LinearMap.eqLocus _ _) trivial
  rcases eq_or_ne v 0 with rfl | v0
  · exact zero_mem _
  have e : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 h
  have := w μ (by rw [← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]; exact Module.End.hasEigenvalue_of_hasEigenvector ⟨h, v0⟩)
  change (A * A) *ᵥ v = (-A) *ᵥ v
  rw [← mulVec_mulVec, neg_mulVec, e, mulVec_smul, e]
  rcases this with rfl | rfl <;> simp
theorem weightsOnMarkedFrame_of (fb : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.FramedMarkedGroupExists) (nu : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CommutingOperatorKillsHomology₂) (oz : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MarksLargeOrbits) (rz : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.TraceVanishingTensorDerivation) (wc : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CappedWeightsCriterion) : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.WeightsOnMarkedFrame := by
  intro p _ B Γ E _ _ _ _ _ _ _ _ _ r S In pr π rb D N hw
  obtain ⟨X, M, h⟩ := fb p B N
  cases h
  have ⟨P, c1, c2, c3, su, op, d1, d2, d3, d4, d5, d6⟩ := D
  have cφ := M.con.2.2.1
  obtain ⟨g, -, gf⟩ := exists_continuous_retraction M
  let A := (M.φ.comp (.fst X.E E)).eqLocus (pr.comp (.snd X.E E))
  have : CompactSpace A := isCompact_iff_compactSpace.1 (isClosed_eq (cφ.comp continuous_fst) (c1.comp continuous_snd)).isCompact
  let π' : A →* π.range := π.rangeRestrict.comp ((MonoidHom.snd X.E E).comp A.subtype)
  have cπ : Continuous π' := (c2.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have : CompactSpace π.range := isCompact_iff_compactSpace.1 (isCompact_range c2)
  have := M.B.inn.1
  have sπ : Function.Surjective π' := by
    rintro ⟨_, e, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, k⟩ := Subgroup.mem_sup_of_normal_right.1 (M.auxiliaryFullCondition.2.2.2.2.1.ge (Subgroup.mem_top (pr e)))
    obtain ⟨e', a1, a2⟩ := d5 y
    exact ⟨⟨(a, e * e'⁻¹), show M.φ a = pr (e * e'⁻¹) by rw [map_mul, map_inv, a1, ← k, mul_inv_cancel_right]⟩, Subtype.ext (show π (e * e'⁻¹) = π e by simp [a2])⟩
  have DX : IsLowerFrame r S In ((MonoidHom.fst X.E E).comp A.subtype) (π.range.subtype.comp π') (rb.comp M.φ) := ⟨P, continuous_fst.comp continuous_subtype_val, continuous_subtype_val.comp cπ, c3.comp cφ,
    fun a => let ⟨e, k⟩ := su (M.φ a); ⟨⟨(a, e), k.symm⟩, rfl⟩, op.isOpen_range.isOpenMap_subtype_val.comp (π'.isOpenMap_of_sigmaCompact sπ cπ),
    fun e => (congrArg rb e.2).trans (d1 _), fun a => (DFunLike.congr_fun M.auxiliaryFullCondition.2.1 a).symm.trans (d2 _), fun a m => d3 (M.auxiliaryFullCondition.2.2.1.le m),
    fun a k o => M.auxiliaryFullCondition.2.2.2.2.2.le ⟨k, d4 _ (MulEquiv.ext fun y => by rw [← gf (M.B.κ _ y), M.auxiliaryFullCondition.1, k]; exact gf y) o⟩,
    fun q => let ⟨y, k⟩ := M.auxiliaryFullCondition.2.2.2.1.le ⟨q, rfl⟩; let ⟨e, a1, a2⟩ := d5 y; ⟨⟨(X.j q, e), k.symm.trans a1.symm⟩, rfl, a2⟩,
    fun e i => let ⟨_, k⟩ := d6 _ i; exists_fibre_element_of_inner_below M _ ((congrArg M.B.κ e.2).trans k)⟩
  obtain ⟨⟨H, s, oH, cs, hs⟩, p2⟩ := genusZero_PT_holds p X Γ A r S In _ _ _ DX
  obtain ⟨Θ, t1, t2, -⟩ := p2 H s oH cs hs
  have hs' : ∀ t, rb (M.φ.comp s t) = t ∧ ∃ e, pr e = M.φ.comp s t ∧ π e ∈ S := fun t => let ⟨v1, a, v2, v3⟩ := hs t; ⟨v1, a.1.2, a.2.symm.trans (congrArg M.φ v2), v3⟩
  obtain ⟨Θ', t3, t4, t5⟩ := (genusZero_PT_holds p _ Γ E r S In _ _ _ D).2 H (M.φ.comp s) oH (cφ.comp cs) hs'
  refine ZW1_of_DC_HA unipotent_dc_holds unipotent_ha_holds p _ _ M.N.fu E pr _ _ Θ' c1 (fun ι _ _ ρ φ O tf hm => mul_self_eq_neg_of_isSemisimple_of_charpoly_roots ?_ (rz p _ M.N Θ' t3.2.2.2.1 (unipotent_uu_holds p _ H _ Θ' t3 _ _ M.N.fu t4 (oz p _ M.N))
    (fun o => wc p _ Γ E r S In pr π rb D M.N H _ Θ' t3 hs' (hw o)) ι ρ φ O tf hm)) t5
  obtain ⟨ν, n1, n2, n3⟩ := unipotent_jd_holds p X Θ t1.2.2.2.1
  have ss := (n1 ι (ρ.comp M.φ)).2.2
  have c' : Continuous (ρ.comp M.φ) := tf.1.comp cφ
  obtain ⟨T, -, hT⟩ := se_holds₂ p H X.odd oH
  have k := (hT _ ((ρ.comp M.φ).comp s) (c'.comp cs)).1
  rwa [nu p X M ν n2 (n3 t2) ι ρ φ O tf hm, sub_zero, (k _).1 (t1.2.2.2.2 _ _ c'), ← (k _).1 (t3.2.2.2.2 _ _ tf.1)] at ss
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
