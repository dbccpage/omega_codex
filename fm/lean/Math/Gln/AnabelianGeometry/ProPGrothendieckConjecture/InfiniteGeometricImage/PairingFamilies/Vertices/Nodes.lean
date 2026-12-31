import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F : Subgroup Y.Q}
theorem node_of_mem_vertexSubgroup_of_ne_one (cG : IsCompactOverInner G) (v : IsVertexSubgroup G F) {a} (m : a ∈ F) (a1 : a ≠ 1) : HoldsForPowersOnAllLayers p G a := by
  obtain ⟨iG, E, _, _, _, _, κ, cκ, eG⟩ := cG
  have cP : ∀ k ∈ G, Continuous k := by rintro _ m; obtain ⟨e, rfl⟩ := eG.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨S, le, i, f, -⟩ := v
  refine ⟨a1, fun O n cr mo => ?_⟩
  have := O.quotient_finite_of_isOpen cr.1
  have nm := normal_of_Cr cr
  have nI : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  have hG : S ⊔ In Y ≤ G := sup_le le iG
  let A := fun y => {z | ∀ l l' : Y.Q → ℤ_[p], IsZeroExtendedHom O l → IsZeroExtendedHom O l' → l y * l' z = l z * l' y}
  have a1 : ∀ k ∈ G, ∀ y z, z ∈ A y → k z ∈ A (k y) := fun k u y z w l l' a b => w _ _ (isForm_comp_of_isOpenInvariant a (cP k u) (Ke_of_Cr cr (cP k u))) (isForm_comp_of_isOpenInvariant b (cP k u) (Ke_of_Cr cr (cP k u)))
  have a2 : ∀ k : ↥(S ⊔ In Y), k • A (a ^ n) = A (k.1 (a ^ n)) := fun k => Set.ext fun y => Set.mem_smul_set_iff_inv_smul_mem.trans
    ⟨fun w => k.1.apply_symm_apply y ▸ a1 _ (hG k.2) _ _ w, fun w => k.1.symm_apply_apply (a ^ n) ▸ a1 _ (hG k⁻¹.2) _ _ w⟩
  have a3 : ∀ y y', (∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → l y = l y') → A y = A y' := fun y y' h => Set.ext fun z => forall₄_congr fun l l' a b => by rw [h l a, h l' b]
  refine ⟨(stabilizer ↥(S ⊔ In Y) (A (a ^ n))).map (S ⊔ In Y).subtype, (Subgroup.map_subtype_le _).trans hG, ?_, by
    rintro _ ⟨k, w, rfl⟩; exact ⟨(Ke_of_Cr cr (cP _ (hG k.2))).2, (show k • A _ = A _ from w).le ⟨_, fun _ _ _ _ => rfl, rfl⟩⟩⟩
  rw [← Subgroup.relIndex_mul_relIndex _ _ G (Subgroup.map_subtype_le _) hG]
  refine mul_ne_zero ?_ i
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (S ⊔ In Y).subtype_injective, index_stabilizer]
  refine Set.ncard_ne_zero_of_mem (mem_orbit_self _) (((((f a).1 m).prod (Set.finite_univ (α := Y.Q ⧸ O))).image fun w => A (w.2.out * w.1 ^ n * w.2.out⁻¹)).subset ?_)
  rintro _ ⟨k, rfl⟩
  show k • A _ ∈ _
  rw [a2]
  obtain ⟨s, hs, _, ⟨q, rfl⟩, e⟩ := (Subgroup.mul_normal S (In Y)).le k.2
  obtain ⟨o, d⟩ := QuotientGroup.mk_out_eq_mul O (s q)
  refine ⟨(s a, (s q : Y.Q ⧸ O)), ⟨⟨⟨s, hs⟩, rfl⟩, trivial⟩, a3 _ _ fun l hl => ?_⟩
  have z : s q * s a ^ n * (s q)⁻¹ ∈ O := nm.conj_mem _ (by rw [← map_pow]; exact cr.2 _ (cP s (le hs)) _ mo) _
  rw [← e, d, ← congrFun (form_comp_conj hl (nm.conj_mem _ o.2 (s q))) ((s * conj q) (a ^ n))]
  simp [mul_assoc]
theorem v4a_of (pa : IntersectionNumbers) (v1 : V1) (v2 : V2) : V4A := by
  intro p _ Y G cG inf fo nr F v O' cr'
  obtain ⟨a, ha, b, -, nc⟩ := v.choose_spec.2.2.2
  have a1 : a ≠ 1 := fun e => nc (e ▸ Commute.one_left b)
  obtain ⟨b', nb, z⟩ := nr a (node_of_mem_vertexSubgroup_of_ne_one cG v ha a1)
  simp only [Og, not_forall] at z
  obtain ⟨O, cr, g, i, z⟩ := z
  have pw : ∀ {y}, HoldsForPowersOnAllLayers p G y → y ^ i ≠ 1 → HoldsForPowersOnAllLayers p G (y ^ i) := fun {y} a b => ⟨b, fun O j c => pow_mul y i j ▸ a.2 O _ c⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have ai : a ^ i ≠ 1 := fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (e ▸ .one_left _)))
  obtain ⟨g', -, F', v', m1, m2, dn⟩ := v1 p Y G cG inf fo O _ _ cr.1 (pw (node_of_mem_vertexSubgroup_of_ne_one cG v ha a1) ai) (nd_apply_of_continuous (k := conj g) (Subgroup.le_normalizer (cG.1 ⟨g, rfl⟩)) (hasMultiplier_conj_one g).1
    (pw nb fun e => z ((pairing_zero_iff h cr.1).2 (u_cm h cr.1 (by simp [e]))))) z
  obtain rfl := v2 p Y G cG inf fo nr F F' v v' fun e => ai (Subgroup.mem_bot.1 (e ▸ (⟨pow_mem ha i, m1⟩ : a ^ i ∈ F ⊓ F')))
  obtain ⟨O₂, le, n, c2, z2⟩ := dn O' cr'
  exact ⟨O₂, le, c2, _, pow_mem m1 n, _, by rw [← conj_pow]; exact pow_mem m2 n, z2⟩
end ProPGrothendieck.SO.U
