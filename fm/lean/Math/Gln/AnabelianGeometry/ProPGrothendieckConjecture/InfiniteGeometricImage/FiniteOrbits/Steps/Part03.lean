import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.ConjugatingElement

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction in
theorem cc_of (fx : NodeGivesOrthogonalClass) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) : CentralClassStatement := by
  intro p _ Y E _ _ _ α cα iG hm nc x x1 fo
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have nd : ∀ x ≠ 1, FiniteOrbits₃.HasFiniteCyclicOrbit α x → HoldsForPowersOnAllLayers p ((⊤ : Subgroup E).map α) x := fun x x1 fo => ⟨x1, fun O i cr m => by
    have := normal_of_Cr cr
    obtain ⟨W, w⟩ := mk_op cα _ cr.1 (fun e => cr.2 _ (cP e)) fo
    have := Subgroup.finiteIndex_of_finite_quotient (H := W.toSubgroup)
    refine ⟨(W.toSubgroup ⊓ ⊤).map α, Subgroup.map_mono inf_le_right, fun z => ?_, ?_⟩
    · rw [← Subgroup.relIndex_comap] at z
      exact Subgroup.FiniteIndex.index_ne_zero ((Subgroup.inf_relIndex_right _ _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map α _) z))
    rintro _ ⟨e, m', rfl⟩
    obtain ⟨q, a, b⟩ := w e m'.1
    refine ⟨(Ke_of_Cr cr (cP e)).2, fun l l' u v => ?_⟩
    replace b := pow_mem_cyc_pow (mem_cyc_conj_iff₅.1 b) i
    rw [← inv_inv q, inv_inv q⁻¹, conj_pow, ← map_pow] at b
    rw [← congrFun (form_comp_conj u (inv_mem a)) (α e _), ← congrFun (form_comp_conj v (inv_mem a)) (α e _)]
    obtain ⟨f, hf⟩ := exists_monoidHom_eq_form u
    obtain ⟨f', hf'⟩ := exists_monoidHom_eq_form v
    exact closure_minimal (t := {z | l (x ^ i) * l' z = l z * l' (x ^ i)}) (by
      rintro _ ⟨k, rfl⟩
      show l (x ^ i) * l' ((x ^ i) ^ k) = l ((x ^ i) ^ k) * l' (x ^ i)
      rw [show l' ((x ^ i) ^ k) = _ from hf' (⟨_, m⟩ ^ k), show l ((x ^ i) ^ k) = _ from hf (⟨_, m⟩ ^ k), map_zpow f, map_zpow f', toAdd_zpow, toAdd_zpow, ← hf, ← hf', mul_smul_comm, smul_mul_assoc]) (isClosed_eq (continuous_const.mul v.1) (u.1.mul continuous_const)) b⟩
  rw [← MonoidHom.range_eq_map] at nd
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨H, a, b⟩ := k_C cα ⊤
  obtain ⟨l, l', cl, cl', o⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  obtain ⟨y, ny, oy⟩ := fx p Y α.range ⟨iG, E, _, _, inferInstance, inferInstance, α, cα, rfl⟩ (by
    rw [← Subgroup.index_comap, ← show H = (In Y).comap α from SetLike.ext fun e => (b e).trans (exists_congr fun f => ⟨fun t => MulEquiv.ext fun d => (t d trivial).symm, fun t d _ => t ▸ rfl⟩)]
    exact by_contra fun t => nc (a.2 t)) (by
    rintro _ ⟨e, rfl⟩ u w
    obtain ⟨n, t, n0⟩ := (((mapClusterPt_one_atTop_pow e).frequently hm).and_eventually (eventually_gt_atTop 0)).exists
    have := ((hasMultiplier_pow w n).2 l l' cl cl').symm.trans ((map_pow α e n ▸ t).2 l l' cl cl')
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, Units.ext (by simpa [o] using this)⟩) ⟨x, nd x x1 fo⟩
  obtain ⟨N, hN⟩ := fn p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨continuous_mulAut_conj₃ q, fun l m _ _ => by simp [om]⟩) _ iG (by rintro _ ⟨e, rfl⟩; exact cP e) y ny
  refine ⟨y, ny.1, (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (α e q)⁻¹ * q ∈ N) fun q _ =>
    ((cα.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one).mono fun e t => hN _ ⟨e, rfl⟩ fun q => t q trivial, fun z t => ?_⟩
  obtain rfl | d := eq_or_ne z 1
  · intro O cr g n
    have := (h O cr.1).2.1 (y ^ n) 1
    by_cases m : y ^ n ∈ O
    · simpa [pairing_zero_iff h cr.1] using (u_ho h cr.1 m).2.2 1 O.one_mem 1 O.one_mem
    exact (pairing_zero_iff h cr.1).2 (u_off h cr.1 m _)
  exact oy z (nd z d t)
theorem graphOfOrthogonalFamily_holds : FiniteOrbits₃.GraphOfOrthogonalFamily := by
  rintro p _ Y S ⟨a₀, h₀⟩ n1 og
  have hP := proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨k, G, k0, gd, rg, hc⟩ := exists_graphOfGroups_edges_roots (S := {b | ∃ a ∈ S, ∃ f, f * a * f⁻¹ = b}) ⟨_, a₀, h₀, 1, rfl⟩ (fun ⟨a, u, f, e⟩ => n1 ((conj_eq_one_iff.1 e : a = 1) ▸ u))
    (by rintro _ ⟨a, u, f, rfl⟩ _ ⟨b, v, g, rfl⟩; exact orthogonal_conj_left f (k_or g⁻¹ (by simpa [mul_assoc] using og a u b v))) (by rintro t _ ⟨a, u, f, rfl⟩; exact ⟨a, u, t * f, by group⟩)
  refine ⟨k, G, k0, gd, rg, fun x xs => ?_, fun i => let ⟨m, _, ⟨a, u, f, e⟩, w⟩ := (hc _).2 ⟨i, conjCyc_refl₂ _⟩; ⟨m, a, u, f, e ▸ w⟩, fun E _ _ _ α c _ fo => ?_⟩
  · obtain ⟨z, z1, z2⟩ := (malnormal_main p Y.Q Y.g _ _ hP hM).1 x fun e => n1 (e ▸ xs)
    obtain ⟨e, t, ht⟩ := (hc z).1 ⟨z1, x, ⟨x, xs, 1, by simp⟩, z2⟩
    exact ⟨e, t⁻¹, by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht.le z2)⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨l, l', cf, cg, o⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have uq : ∀ {s : MulAut Y.Q} {u v}, HasMultiplier₂ s u → HasMultiplier₂ s v → u = v := fun a b => Units.ext (by simpa [o] using (a.2 l l' cf cg).symm.trans (b.2 l l' cf cg))
  choose u hm using fun e => exists_hasMultiplier_of_continuous h (k := α e) (c.comp (Continuous.prodMk_right e))
  let u' : E →* ℤ_[p]ˣ := .mk' u fun a b => uq (hm _) (map_mul α a b ▸ multiplier_Hm_mul (hm a) (hm b))
  refine (W.eventually_preserves_graph hP c (W.continuous_multiplier (u := u') c hm) Y.odd gd ((eventually_all.2 fun i => eventually_conjCyc_of_finiteOrbit c (gd.2.1.1 i).1 (gd.2.1.1 i).1.1 (self_mem_cyc₆ _) (fo i)).mono fun e f => ?_)).mono fun e t v w => uq (hm e) w ▸ t
  obtain ⟨w, J, nb⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G (α e) hP hM hM gd gd (hm e).1 (fun i => ⟨i, f i⟩) fun i => ⟨i, f i⟩
  have b : ProPGrothendieck.om p (α e ∘ Y.a) (α e ∘ Y.b) l l' = w * ProPGrothendieck.om p Y.a Y.b l l' := nodal_link_theorem p Y.odd _ _ _ _ k G _ w J hP hM gd (hm e).1 nb (fun z => (l z).toAdd) (fun z => (l' z).toAdd) ⟨cf.continuousOn, by simp⟩ ⟨cg.continuousOn, by simp⟩
  rw [(hm e).2 l l' cf cg, o, mul_one, mul_one] at b
  exact ⟨J, (·.elim0), b ▸ nb⟩
end ProPGrothendieck.SO.FiniteOrbits₃
