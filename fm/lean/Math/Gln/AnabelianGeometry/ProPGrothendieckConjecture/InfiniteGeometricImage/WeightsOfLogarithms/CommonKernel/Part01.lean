import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Main

namespace ProPGrothendieck.SO.F
open ProPGrothendieck.VirtuallySolubleAction Multiplicative
theorem nearIdentityNodeStatement_of_inertiaLogWeight (wa : VirtuallySolubleAction.TruncatedGroupRingExists) (cl : ConjugateOfRationallyConjugate) (tg : TangentOfKeepsLine) (xp : TangentIntegration₂) : NearIdentityNodeStatement := by
  intro p hp Y x
  by_cases x0 : x = 1
  · exact ⟨⊤, fun _ _ _ n => (n.1 x0).elim⟩
  have pp := C.proP_surfaceGroup Y
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x)) (Ne.symm x0)
  obtain ⟨U, eU⟩ : ∃ U, U = Subgroup.zpowers x ⊔ O.toSubgroup := ⟨_, rfl⟩
  have oU : IsOpen (U : Set Y.Q) := Subgroup.isOpen_mono (le_sup_right.trans eU.ge) O.isOpen
  have mx : x ∈ U := eU.ge (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have pU := IR.proP_of_isOpen_subgroup₅ pp oU
  obtain ⟨h, z, χ, -, sU, -⟩ := SO.U.u_as' IR.universalStatement_holds Y U oU
  obtain ⟨w, cw, hw, -⟩ := MarkedLine.padicPowers_holds₄ p U (exists_index_openSubgroup_eq_pow_of_proP hp.out pU)
  obtain ⟨X, cX, x1, -⟩ := (hw ⟨x, mx⟩ 1 _).2 rfl
  obtain ⟨l, hl, u⟩ := fn_l pp O.isOpen (fun m => hO m rfl) eU mx sU
  obtain rfl : (X (ofAdd 1) : Y.Q) = x := congrArg Subtype.val x1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oU.isOpenMap_subtype_val _ (fn_op (V := U) pU sU))
    ⟨1, fun f m => by simpa using m.2.2 1 trivial 1 trivial, rfl⟩
  refine ⟨N.toOpenSubgroup, fun k m c nd => ?_⟩
  choose y y1 y2 using fun q => hN (c q)
  have kU : ∀ q, k q ∈ U ↔ q ∈ U := fun q => by rw [← U.mul_mem_cancel_right (y q).2, y2, mul_inv_cancel_left]
  obtain ⟨κ, e⟩ : ∃ κ : MulAut U, ∀ q, (κ q : Y.Q) = k q := ⟨⟨⟨fun q => ⟨k q, (kU _).2 q.2⟩, fun q => ⟨k.symm q, (kU _).1 (by rw [k.apply_symm_apply]; exact q.2)⟩,
    fun q => Subtype.ext (k.symm_apply_apply q), fun q => Subtype.ext (k.apply_symm_apply q)⟩, fun q r => Subtype.ext (map_mul k q.1 r.1)⟩, fun _ => rfl⟩
  obtain ⟨q, s, o⟩ := fn_core wa cl tg xp Y.odd pU sU ⟨X, cX⟩ (k := κ) (continuous_induced_rng.2 ((m.comp continuous_subtype_val).congr fun q => (e q).symm)) (fun f hf => funext fun q => by
    have := hf.2.2 (κ q) trivial (y q) trivial
    rw [show κ q * y q = q from Subtype.ext (by rw [Subgroup.coe_mul, e, y2, mul_inv_cancel_left]), y1 q f hf, add_zero] at this
    exact this.symm) hl u (fn_kl pp Y.sf (by rintro _ ⟨n | n, rfl⟩; exacts [C.continuous_coe_pow m n, C.continuous_inv_mulAut_of_t2 (C.continuous_coe_pow m (n + 1))]) oU ⟨X, cX⟩ nd (Subgroup.mem_zpowers k) e)
  refine ⟨q, ?_⟩
  rw [← e, show κ (X (ofAdd 1)) = q * X s * q⁻¹ from o]
  exact fn_cl (U.subtype.comp X) (continuous_subtype_val.comp cX) q s
end ProPGrothendieck.SO.F
