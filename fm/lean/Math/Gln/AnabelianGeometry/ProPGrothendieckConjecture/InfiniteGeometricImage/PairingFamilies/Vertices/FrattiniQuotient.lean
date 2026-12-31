import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem eq_top_of_isClosed_of_fills_frattini_quotient (K : Subgroup Y.Q) (c : IsClosed (K : Set Y.Q)) (h : ∀ j, ∃ y ∈ K, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom ⊤ f → f (Sum.elim Y.a Y.b j) = f y) : K = ⊤ := by
  by_contra n
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by_contra fun a => n (eq_top_iff.2 fun y _ => not_not.1 fun b => a ⟨y, b⟩)
  obtain ⟨N, cr, sub⟩ := exists_Cr_subset_of_isOpen Y (W := {z | y * z ∉ K}) (c.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  have nm := normal_of_Cr cr
  have := N.quotient_finite_of_isOpen cr.1
  obtain ⟨e, he⟩ := Y.pro ⟨N, cr.1⟩
  have pn : IsPGroup p (Y.Q ⧸ N) := IsPGroup.of_card (n := e) he
  have ne : K.map (QuotientGroup.mk' N) ≠ ⊤ := fun e => by
    obtain ⟨x, hx, e'⟩ := e.ge (Subgroup.mem_top (QuotientGroup.mk' N y))
    exact sub (QuotientGroup.eq.1 e'.symm : y⁻¹ * x ∈ N) (by simpa using hx)
  obtain ⟨f, sf, kf⟩ := exists_surjective_zmod_le_ker_of_isPGroup pn ne
  have := QuotientGroup.discreteTopology cr.1
  have hφ : IsZeroExtendedHom ⊤ fun z : Y.Q => (f (QuotientGroup.mk' N z)).toAdd := ⟨(continuous_of_discreteTopology (f := fun z : Y.Q ⧸ N => (f z).toAdd)).comp QuotientGroup.continuous_mk, fun x m => (m trivial).elim, fun x _ y _ => by simp⟩
  have all := SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (f.comp (QuotientGroup.mk' N)).ker (by
    convert (isClosed_discrete ({0} : Set (ZMod p))).preimage hφ.1 using 1
    ext z; exact ⟨fun h => congrArg toAdd h, fun h => congrArg ofAdd h⟩) fun j => by
      obtain ⟨x, m, e⟩ := h j
      exact (e _ hφ).trans (kf ⟨x, m, rfl⟩)
  obtain ⟨z, hz⟩ := sf (ofAdd 1)
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N z
  exact one_ne_zero (α := ZMod p) (congrArg toAdd (hz.symm.trans (all z)))
theorem v4g_of (v3 : V3) : V4G := by
  intro p _ Y G cG inf fo nr
  have := finite_forms_zmod (Y := Y)
  obtain ⟨U₀, cr, sub⟩ := exists_Cr_subset_of_isOpen Y (W := ⋂ f : {f : Y.Q → ZMod p // IsZeroExtendedHom ⊤ f}, f.1 ⁻¹' {0}) (isOpen_iInter_of_finite fun f => (isOpen_discrete _).preimage f.2.1)
    (Set.mem_iInter.2 fun f => by simpa using f.2.2.2 1 trivial 1 trivial)
  refine ⟨U₀, cr, fun O le F v => by_contra fun h => ?_⟩
  push Not at h
  have nF := (v3 p Y G cG inf fo nr F F ⊤ v v isOpen_univ).1
  have dc : ∀ r : Y.Q, ∃ x ∈ F, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom ⊤ f → f r = f x := fun r => by
    obtain ⟨q, hq, e⟩ := h _ (vertex_map_mulAut (k := conj r) (Subgroup.le_normalizer (cG.1 ⟨r, rfl⟩)) v)
    have e2 : F.map (conj (q⁻¹ * r)).toMonoidHom = F := by rw [← map_conj_map_conj_eq_map_conj_mul, e, map_conj_map_conj_eq_map_conj_mul, inv_mul_cancel, v4_m1]
    have m : q⁻¹ * r ∈ F := nF.le (Subgroup.mem_normalizer_iff.2 fun x => by
      conv_rhs => rw [← SetLike.mem_coe, ← e2]
      exact (Subgroup.mem_map_iff_mem (conj (q⁻¹ * r)).injective).symm)
    refine ⟨_, m, fun f hf => ?_⟩
    have := hf.2.2 q trivial (q⁻¹ * r) trivial
    rwa [mul_inv_cancel_left, show f q = 0 from Set.mem_iInter.1 (sub (le hq)) ⟨f, hf⟩, zero_add] at this
  obtain ⟨iG, E, _, _, _, _, κ, cκ, eG⟩ := cG
  have cP : ∀ k ∈ G, Continuous k := by rintro _ m; obtain ⟨e, rfl⟩ := eG.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨S, leS, i, fi, -⟩ := v
  choose y hy ey using fun j => dc (Sum.elim Y.a Y.b j)
  have := fun j => ((fi (y j)).1 (hy j)).to_subtype
  have : Finite S := .of_injective (fun s : S => fun j => (⟨s • y j, mem_orbit _ _⟩ : orbit S (y j))) fun s s' e => Subtype.ext (MulEquiv.ext fun z =>
    (eq_top_of_isClosed_of_fills_frattini_quotient (s.1.toMonoidHom.eqLocus s'.1.toMonoidHom) (isClosed_eq (cP _ (leS s.2)) (cP _ (leS s'.2))) fun j => ⟨y j, congrArg Subtype.val (congrFun e j), ey j⟩).ge (Subgroup.mem_top z))
  have nI : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  have r1 : (In Y).relIndex (S ⊔ In Y) ≠ 0 := by rw [Subgroup.relIndex_sup_right]; exact Subgroup.index_ne_zero_of_finite
  exact mul_ne_zero r1 i ((Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le leS iG)).trans inf)
end ProPGrothendieck.SO.U
