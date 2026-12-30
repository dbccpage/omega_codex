import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Main

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.MarkedGraphOfGroups MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem smul_node_base_eq_mk {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
    (i : Fin k) (x : F) : x • baseEdge c i = ⟨i, QuotientGroup.mk x⟩ := by
  show (⟨i, x • (QuotientGroup.mk 1 : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem pre_main : AbsoluteGrothendieck.NodalSurfaceGroup.Pre_Cut p := by
  intro hp F _ _ _ _ _ _ g a b k c hK hk
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, -, R, r, ωs, xs, hRe, gv, nv, α, β, z, hM, hcnt⟩ :=
    Top.actsOnReducedProPTree_holds p hp F g a b k c hK hk
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by have := (ωs (⟨0, hk⟩, true)).pos; omega⟩
  have hinv : ∀ w : F, Cyc w⁻¹ = Cyc w := fun w => by
    unfold Cyc
    rw [Subgroup.zpowers_inv]
  have hfix : ∀ f : Fin k × Bool, (xs f)⁻¹ * c f.1 * xs f ∈ stabilizer F (r (ωs f)) := by
    intro f
    have h1 : c f.1 • baseEdge c f.1 = baseEdge c f.1 := by
      rw [smul_node_base_eq_mk]
      exact congrArg (Sigma.mk f.1) (QuotientGroup.eq.2 (by simpa using self_mem_cyc₃ (c f.1)))
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hRe.2.2, inv_smul_eq_iff, hRe.2.2]
    obtain ⟨e, _ | _⟩ := f
    · exact (hT.2.2.1 _ _).symm.trans (congrArg o h1)
    · exact (hT.2.2.2.1 _ _).symm.trans (congrArg t h1)
  let Y : Fin k × Bool → F := fun f =>
    cond f.2 ((xs f)⁻¹ * c f.1 * xs f) ((xs f)⁻¹ * c f.1 * xs f)⁻¹
  have hy : ∀ b : GraphFlag k 0, Sum.elim Y Fin.elim0 b ∈ stabilizer F (r (Sum.elim ωs Fin.elim0 b)) := by
    rintro (⟨e, _ | _⟩ | j)
    exacts [inv_mem (hfix _), hfix _, j.elim0]
  choose φ hφ using fun v => (hM v).2
  let E : ∀ v : Fin (R + 1), {f : Fin k × Bool // ωs f = v} ≃ {b : GraphFlag k 0 // Sum.elim ωs Fin.elim0 b = v} :=
    fun v => Equiv.subtypeEquiv (Equiv.sumEmpty _ _).symm fun f => Iff.rfl
  refine ⟨⟨R, fun v => stabilizer F (r v), Sum.elim ωs Fin.elim0, Sum.elim Y Fin.elim0, hy,
    fun e => (xs (e, true))⁻¹ * xs (e, false), gv, nv, α, β, z, fun v => (φ v).trans (E v)⟩,
    ⟨fun v => ⟨isClosed_eq (continuous_id.smul continuous_const) continuous_const, (hM v).1, fun j => ?_⟩,
      fun e => ?_, fun j => j.elim0⟩, fun bb q1 q2 q3 => ?_, ?_, fun h hl hc => ?_, fun e => ?_⟩
  · obtain ⟨u, hu, h⟩ := hφ v j
    refine ⟨u, hu, h.trans ?_⟩
    show _ = Cyc (u * Y (φ v j).1 * u⁻¹)
    generalize (φ v j).1 = f
    obtain ⟨e, _ | _⟩ := f
    · rw [← hinv]
      congr 1
      simp only [Y, cond]
      group
    · rfl
  · show (xs (e, true))⁻¹ * xs (e, false) * ((xs (e, false))⁻¹ * c e * xs (e, false))⁻¹ *
      ((xs (e, true))⁻¹ * xs (e, false))⁻¹ * ((xs (e, true))⁻¹ * c e * xs (e, true)) = 1
    group
  · refine EffectiveTreeProperty.tr_conn_main p F k c V o t hT _ r ωs xs hRe F (MonoidHom.id F) continuous_id
      Function.surjective_id bb q1 q2 fun e w => ?_
    have := q3 e (w * xs (e, true))
    change bb (ωs (e, false)) (w * xs (e, true) * ((xs (e, true))⁻¹ * xs (e, false))) = _ at this
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact this
  · show (∑ v, gv v) + k = g + R
    omega
  · let H : procyclicCosetSpace c → ZMod p := fun e => h e.1 (e.2.out * xs (e.1, true))
    have hH : ∀ (i : Fin k) (x : F), H ⟨i, QuotientGroup.mk x⟩ = h i (x * xs (i, true)) := by
      intro i x
      obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul (Cyc (c i)) x
      have h1 := conj_mem_cyc_conj_of_mem₂ (xs (i, true))⁻¹ d.2
      rw [inv_inv] at h1
      rw [← hc i (x * xs (i, true)) _ h1]
      show h i ((QuotientGroup.mk x : F ⧸ Cyc (c i)).out * xs (i, true)) = _
      rw [hd]
      congr 1
      group
    have hHl : IsLocallyConstant H := fun s => isOpen_sigma_iff.2 fun i => by
      rw [← (QuotientGroup.isQuotientMap_mk (Cyc (c i))).isOpen_preimage]
      convert (hl i s).preimage (continuous_mul_const (xs (i, true))) using 1
      ext x
      simp only [Set.mem_preimage, hH]
    obtain ⟨A, hA⟩ := hT.2.2.2.2.2.2 ⟨H, hHl⟩
    refine ⟨fun v f => A (f • r v), fun v => A.isLocallyConstant.comp_continuous
      (continuous_id.smul continuous_const), fun v f d hd => ?_, fun e f => ?_⟩
    · show A ((f * d) • r v) = A (f • r v)
      rw [mul_smul, mem_stabilizer_iff.1 hd]
    · have h1 := hA ((f * (xs (e, true))⁻¹) • baseEdge c e)
      have ht : xs (e, true) • r (ωs (e, true)) = t (baseEdge c e) := hRe.2.2 (e, true)
      have ho : xs (e, false) • r (ωs (e, false)) = o (baseEdge c e) := hRe.2.2 (e, false)
      rw [hT.2.2.2.1, hT.2.2.1, ← ht, ← ho, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_assoc,
        smul_node_base_eq_mk] at h1
      exact h1.trans ((hH e _).trans (by rw [inv_mul_cancel_right]))
  · exact ⟨(xs (e, true))⁻¹, by rw [inv_inv]; rfl⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
