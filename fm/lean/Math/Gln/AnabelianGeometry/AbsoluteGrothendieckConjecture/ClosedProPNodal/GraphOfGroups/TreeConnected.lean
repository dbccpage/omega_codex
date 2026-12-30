import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.ImageGraph

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {k : ℕ} {S : NodalGraphShape k 0} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  {F : Type} [Group F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [TopologicalSpace F]

theorem eq_of_invariant_on_tree_of_images [IsTopologicalGroup F] [CompactSpace F] (hS : IsStableConnectedLegless S) (hP : ProP p F) (hU : IsProPFundamentalGroup p y i t)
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
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
