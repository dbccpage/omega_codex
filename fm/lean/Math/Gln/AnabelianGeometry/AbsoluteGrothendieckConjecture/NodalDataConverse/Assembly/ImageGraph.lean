import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  {F : Type} [Group F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v} {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v}
  {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem imageGraph_flagGenerator_eq (v : Fin (S.r + 1)) (b : S.Fa v) : (grd y α β i t).y b.1 = i v (y v b) := by
  obtain ⟨b, rfl⟩ := b
  rfl

variable [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [TopologicalSpace F]

theorem continuous_ofInjective_vertex {v : Fin (S.r + 1)} (hc : Continuous (i v)) (hi : Function.Injective (i v)) :
    Continuous (MonoidHom.ofInjective hi) := hc.subtype_mk _

theorem continuous_ofInjective_vertex_symm {v : Fin (S.r + 1)} [CompactSpace (D v)] [T2Space F] (hc : Continuous (i v))
    (hi : Function.Injective (i v)) : Continuous (MonoidHom.ofInjective hi).symm :=
  (show Continuous (MonoidHom.ofInjective hi).toEquiv from continuous_ofInjective_vertex hc hi).continuous_symm_of_equiv_compact_to_t2

theorem imageGraph_invariant_function_const [IsTopologicalGroup F] [CompactSpace F] (hS : S.IsStableConnectedWithLeg) (hP : ProP p F) (hU : IsProPFundamentalGroup p y i t)
    (b : Fin (S.r + 1) → F → ZMod p) (h1 : ∀ v, IsLocallyConstant (b v))
    (h2 : ∀ v f d, b v (f * i v d) = b v f) (h3 : ∀ e f, b (S.vo e) (f * t e) = b (S.vt e) f)
    (v v' : Fin (S.r + 1)) (f f' : F) : b v f = b v' f' := by
  classical
  have hw0 : ∀ v, ∃ w : F, ∀ f, b v (f * w) = b 0 f := by
    refine hS.2.2 {v | ∃ w : F, ∀ f, b v (f * w) = b 0 f} ⟨1, fun f => by rw [mul_one]⟩ fun e => ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      exact ⟨w * (t e)⁻¹, fun f => by rw [← h3, ← hw f]; congr 1; group⟩
    · rintro ⟨w, hw⟩
      exact ⟨w * t e, fun f => by rw [← mul_assoc, h3, hw]⟩
  obtain ⟨w, hw, hw1⟩ : ∃ w : Fin (S.r + 1) → F, (∀ v f, b v (f * w v) = b 0 f) ∧ w 0 = 1 := by
    choose w hw using hw0
    refine ⟨fun v => if v = 0 then 1 else w v, fun v f => ?_, if_pos rfl⟩
    by_cases h : v = 0
    · simp [h]
    · simp only [h, if_false, hw]
  let H : Subgroup F :=
    { carrier := {h | ∀ f, b 0 (f * h) = b 0 f}
      one_mem' := fun f => by rw [mul_one]
      mul_mem' := fun {a c} ha hc f => by rw [← mul_assoc, hc, ha]
      inv_mem' := fun {a} ha f => by rw [← ha (f * a⁻¹), inv_mul_cancel_right] }
  have hHo : IsOpen (H : Set F) := by
    have hl : IsLocallyConstant fun q : F × F => b 0 (q.2 * q.1) - b 0 q.2 :=
      ((h1 0).comp_continuous (continuous_snd.mul continuous_fst)).sub ((h1 0).comp_continuous continuous_snd)
    have hc : IsClosed {q : F × F | b 0 (q.2 * q.1) - b 0 q.2 = 0}ᶜ := (hl.isOpen_fiber 0).isClosed_compl
    have := (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl
    convert this using 1
    ext h
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and, Prod.forall, sub_eq_zero]
    exact ⟨fun hh a c hn e => hn (e ▸ hh c), fun hh f => by_contra fun hn => hh h f hn rfl⟩
  have := Subgroup.quotient_finite_of_isOpen H hHo
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (H.normalCore : Set F) :=
    H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen hHo))
  obtain ⟨m, hm⟩ := hP _ hNo inferInstance
  have : Finite (F ⧸ H.normalCore) := Subgroup.quotient_finite_of_isOpen _ hNo
  have hpg : IsPGroup p (F ⧸ H.normalCore) := IsPGroup.of_card hm
  have : DiscreteTopology (F ⧸ H.normalCore) := QuotientGroup.discreteTopology hNo
  let r := QuotientGroup.mk' H.normalCore
  have hr : IsLocallyConstant r := (IsLocallyConstant.iff_continuous _).2 continuous_quotient_mk'
  have m1 : ∀ v d, w v * i v d * (w v)⁻¹ ∈ H := fun v d f => by
    rw [← hw v, ← hw v f, ← h2 v (f * w v) d]; congr 1; group
  have m2 : ∀ e, w (S.vt e) * t e * (w (S.vo e))⁻¹ ∈ H := fun e f => by
    rw [← hw (S.vo e), ← hw (S.vt e) f, ← h3]; congr 1; group
  let φ : ∀ v, D v →* F ⧸ H.normalCore := fun v => r.comp ((MulAut.conj (w v)).toMonoidHom.comp (i v))
  have hφ : ∀ v, IsLocallyConstant (φ v) := fun v =>
    hr.comp_continuous ((continuous_const.mul (hU.1 v)).mul continuous_const)
  have hφv : ∀ v d, φ v d = r (w v * i v d * (w v)⁻¹) := fun _ _ => rfl
  let s : Fin k → F ⧸ H.normalCore := fun e => r (w (S.vt e) * t e * (w (S.vo e))⁻¹)
  have hc : Cmp y φ s := fun e => by
    have h5 := hU.2.1 e
    simp only [hφv, s, ← map_inv, ← map_mul]
    rw [← map_one r]
    congr 1
    rw [eq_inv_of_mul_eq_one_right h5]
    group
  let φ' : ∀ v, D v →* H.map r := fun v => (φ v).codRestrict _ fun d => ⟨_, m1 v d, rfl⟩
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, -⟩ := hU.2.2 (H.map r) (hpg.to_subgroup _) φ' (fun e => ⟨s e, _, m2 e, rfl⟩)
    (fun v => (IsLocallyConstant.iff_continuous _).2 ((hφ v).continuous.subtype_mk _)) fun e => Subtype.ext (hc e)
  have key := (hU.2.2 _ hpg φ s hφ hc).unique (y₁ := ((H.map r).subtype.comp a.1, fun v => a.2 v))
    (y₂ := (r, fun v => (r (w v))⁻¹))
    ⟨a1.comp Subtype.val, congrArg Subtype.val a2, fun v d => congrArg Subtype.val (a3 v d), fun e => congrArg Subtype.val (a4 e)⟩
    ⟨hr, by simp [hw1], fun v d => by simp only [hφv, map_mul, map_inv]; group,
      fun e => by simp only [s, map_mul, map_inv]; group⟩
  have hall : ∀ g : F, g ∈ H := fun g => by
    have e1 : (a.1 g : F ⧸ H.normalCore) = r g := DFunLike.congr_fun (congrArg Prod.fst key) g
    obtain ⟨h, hh, e2⟩ := (a.1 g).2
    have := H.normalCore_le (QuotientGroup.eq.1 (e2.trans e1))
    simpa using H.mul_mem hh this
  have h0 : ∀ v f, b v f = b 0 1 := fun v f => by
    rw [← hall (f * (w v)⁻¹) 1, one_mul, ← hw v, inv_mul_cancel_right]
  rw [h0, h0 v']
end

theorem image_graph_property : ImageGraphProperty p := by
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t g x hS hV hP hU hi hx
  have hpres : (grd y α β i t).gr.Pres p := by
    intro P _ _ hp φ s hφ hc
    obtain ⟨a, ⟨a1, a2, a3, a4⟩, hu⟩ := hU.2.2 P hp (fun v => (φ v).comp (i v).rangeRestrict) s
      (fun v => (hφ v).comp_continuous ((hU.1 v).subtype_mk _)) hc
    refine ⟨a, ⟨a1, a2, ?_, a4⟩, fun b hb => hu b ⟨hb.1, hb.2.1, fun v d => hb.2.2.1 v ⟨_, d, rfl⟩, hb.2.2.2⟩⟩
    rintro v ⟨_, d, rfl⟩
    exact a3 v d
  refine ⟨⟨fun v => ⟨?_, ?_, fun j => ⟨1, one_mem _, ?_⟩⟩, hU.2.1, fun j => ?_⟩, ?_, hpres,
    ⟨fun _ => 1, fun v j => ⟨1, one_mem _, ?_⟩⟩, hx⟩
  · exact (isCompact_range (hU.1 v)).isClosed
  · exact marked_system_map_homeomorphic_iso (MonoidHom.ofInjective (hi v)) (continuous_ofInjective_vertex (hU.1 v) (hi v)) (continuous_ofInjective_vertex_symm (hU.1 v) (hi v)) (hV v).2
  · rw [one_mul, inv_one, mul_one]
    exact congrArg Cyc (imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _).symm
  · obtain ⟨c, hc⟩ := isConj_iff.1 (hx j).symm
    exact ⟨c, congrArg Cyc hc.symm⟩
  · exact fun b h1 h2 h3 => imageGraph_invariant_function_const hS hP hU b h1 (fun v f d => h2 v f _ ⟨d, rfl⟩) h3
  · rw [inv_one, one_mul, mul_one]
    obtain ⟨c, hc⟩ := exists_padicPower hP ((grd y α β i t).y (S.ev v j).1) 1
    have := padicPower_one_self hc
    rw [imageGraph_flagGenerator_eq] at this
    rw [show (grd y α β i t).gr.y ((grd y α β i t).gr.ev v j).1 = _ from imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _]
    exact this

end
end AbsoluteGrothendieck.NodalDataConverse
