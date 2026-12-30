import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.FilledCusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.GraphWithLegs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.FundamentalGroupExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GraphFlows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.CupProductNondegenerate

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape IsProPFundamentalGroup ProPVertexGroupsMarked Cmp Over)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fundamentalGroup_closedSurface_holds : Typ_Cut p := by
  intro _ k S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV hP hU
  choose D1 _ _ _ _ _ _ a b z cp hM hc hz hl hun using fun v : Fin (S.r + 1) => filledCusp_existsUnique_locallyConstant_hom (hV v).1 (hV v).2
  let y1 : ∀ v : Fin (S.r + 1), (graphWithLegs S).Fa v → D1 v := fun v f => z v (((graphWithLegs S).ev v).symm f)
  have hV1 : ProPVertexGroupsMarked (S := graphWithLegs S) p y1 a b := fun v => ⟨(hM v).1, by
    simpa only [y1, Equiv.symm_apply_apply] using (hM v).2⟩
  have e1 : ∀ (v : Fin (S.r + 1)) (f : Fin k × Bool) (h : S.vx (Sum.inl f) = v),
      cp v (y1 v ⟨Sum.inl f, h⟩) = y v ⟨Sum.inl f, h⟩ := fun v f h => by
    simp only [y1]
    rw [graphWithLegs_ev_symm_inl, hz, Equiv.apply_symm_apply]
  have e2 : ∀ v : Fin (S.r + 1), y1 v ⟨Sum.inr v, rfl⟩ = z v (Fin.last _) := fun v => by
    simp only [y1]
    rw [graphWithLegs_leg_eq_last]
  obtain ⟨G, _, _, _, _, _, _, j, s, hG, hU1⟩ := NodalDataConverse.graph_fundamentalGroup_exists (p := p) k _ (graphWithLegs S) D1 y1 (graphWithLegs_ok S hS)
  obtain ⟨g, A, B, x, hX, hcnt, hx⟩ := NodalDataConverse.graph_fundamentalGroup_type NodalDataConverse.graph_flows_on_connected_graph NodalDataConverse.cupProduct_nondegenerate_graph k _ (graphWithLegs S) D1 y1 a b G j s
    (graphWithLegs_ok S hS) hV1 hG hU1
  have hx' : ∀ v : Fin (S.r + 1), IsConj (j v (z v (Fin.last _))) (x v) := fun v => e2 v ▸ hx v
  obtain ⟨⟨c, q⟩, ⟨c0, q0, c1, c2⟩, -⟩ := NodalDataConverse.lm_main p k _ (graphWithLegs S) D1 y1 G j s hU1 F hP
    (fun v => (i v).comp (cp v)) t (fun v => (hU.1 v).comp (hc v)) fun e => by
      have h1 := hU.2.1 e
      rw [← e1, ← e1] at h1
      exact h1
  change Continuous c at c0
  change q 0 = 1 at q0
  have c1' : ∀ (v : Fin (S.r + 1)) (d : D1 v), c (j v d) = q v * i v (cp v d) * (q v)⁻¹ := c1
  have c2' : ∀ e : Fin k, c (s e) = q (S.vt e) * t e * (q (S.vo e))⁻¹ := c2
  have kill : ∀ {P : Type} [Group P] (T : G →* P) (v : Fin (S.r + 1)),
      T (x v) = 1 ↔ T (j v (z v (Fin.last _))) = 1 := fun T v => by
    obtain ⟨u, hu⟩ := isConj_iff.1 (hx' v)
    rw [← hu, map_mul, map_mul, map_inv, conj_eq_one_iff]
  have cx : ∀ v, c (x v) = 1 := fun v => by rw [kill, c1', hl, map_one, conj_eq_one_iff]
  have one : ∀ {P : Type} [Group P] (u w : Fin g → P), rel u w (fun _ : Fin (S.r + 1) => (1 : P)) =
      (List.ofFn fun i => u i * w i * (u i)⁻¹ * (w i)⁻¹).prod := fun u w => by simp [rel]
  refine ⟨g, _, _, surfSys_top_of_universal (fun n => c (A n)) (fun n => c (B n)) (two_le_genus_of_stable_legless S hS hcnt) ?_
    fun P _ _ hp u w huw => existsUnique_of_exists_of_unique ?_ ?_, hcnt⟩
  · rw [← one, ← funext cx, ← quo_rel_map, hX.2.2.1, map_one]
  · obtain ⟨T, ⟨T0, T1, T2, T3⟩, -⟩ := hX.2.2.2 P hp u w _ ((one u w).trans huw)
    have Tj : ∀ v, IsLocallyConstant (T.comp (j v)) := fun v => T0.comp_continuous (hU1.1 v)
    choose φ φ0 φ1 using fun v : Fin (S.r + 1) => (hun v P hp).1 (T.comp (j v)) (Tj v) ((kill T v).1 (T3 v))
    have hC1 := NodalDataConverse.lm_cmp y1 T j s hU1.2.1
    obtain ⟨⟨ψ, Q⟩, ⟨ψ0, Q0, ψ1, ψ2⟩, -⟩ := hU.2.2 P hp φ (fun e => T (s e)) φ0 fun e => by
      rw [← e1, ← e1, φ1, φ1]
      exact hC1 e
    dsimp only at ψ0 Q0 ψ1 ψ2
    have key := (hU1.2.2 P hp _ _ Tj hC1).unique (y₁ := (ψ.comp c, fun v => ψ (q v) * Q v)) (y₂ := (T, fun _ => 1))
      ⟨ψ0.comp_continuous c0, by simp only [q0, Q0, map_one, mul_one], fun v d => by
        change ψ (c (j v d)) = ψ (q v) * Q v * T (j v d) * (ψ (q v) * Q v)⁻¹
        rw [c1', map_mul, map_mul, map_inv, ψ1, φ1, MonoidHom.comp_apply]
        group, fun e => by
        change ψ (c (s e)) = ψ (q (S.vt e)) * Q (S.vt e) * T (s e) * (ψ (q (S.vo e)) * Q (S.vo e))⁻¹
        rw [c2', map_mul, map_mul, map_inv, ψ2]
        group⟩
      ⟨T0, rfl, fun v d => by simp, fun e => by simp⟩
    have k1 : ∀ f, ψ (c f) = T f := fun f => DFunLike.congr_fun (congrArg Prod.fst key) f
    exact ⟨ψ, ψ0, fun n => (k1 _).trans (T1 n), fun n => (k1 _).trans (T2 n)⟩
  · rintro ψ ψ' ⟨h0, h1, h2⟩ ⟨h0', h1', h2'⟩
    have k0 := (hX.2.2.2 P hp u w _ ((one u w).trans huw)).unique (y₁ := ψ.comp c) (y₂ := ψ'.comp c)
      ⟨h0.comp_continuous c0, h1, h2, fun v => by rw [MonoidHom.comp_apply, cx, map_one]⟩
      ⟨h0'.comp_continuous c0, h1', h2', fun v => by rw [MonoidHom.comp_apply, cx, map_one]⟩
    have k1 : ∀ f, ψ (c f) = ψ' (c f) := fun f => DFunLike.congr_fun k0 f
    let φ : (F →* P) → ∀ v, D v →* P := fun ω v => ω.comp ((MulAut.conj (q v)).toMonoidHom.comp (i v))
    have φv : ∀ ω v d, φ ω v d = ω (q v * i v d * (q v)⁻¹) := fun _ _ _ => rfl
    have φ0 : ∀ ω : F →* P, IsLocallyConstant ω → ∀ v, IsLocallyConstant (φ ω v) := fun ω h v =>
      h.comp_continuous ((continuous_const.mul (hU.1 v)).mul continuous_const)
    have k2 : φ ψ = φ ψ' := funext fun v => (hun v P hp).2 _ _ (φ0 ψ h0 v) (φ0 ψ' h0' v) fun d => by
      rw [φv, φv, ← c1', k1]
    have hO : ∀ ω : F →* P, Over i t (φ ω) (fun e => ω (c (s e))) ω fun v => (ω (q v))⁻¹ := fun ω =>
      ⟨fun v d => by simp only [φv, map_mul, map_inv]; group, fun e => by simp only [c2', map_mul, map_inv]; group⟩
    have hC : Cmp y (φ ψ) fun e => ψ (c (s e)) := fun e => by
      simp only [φv, c2', ← map_inv, ← map_mul]
      rw [NodalDataConverse.edge_relation_conj _ _ _ _ _ (hU.2.1 e), map_one]
    have k3 := hO ψ'
    rw [← k2, ← funext fun e => k1 (s e)] at k3
    exact congrArg Prod.fst ((hU.2.2 P hp _ _ (φ0 ψ h0) hC).unique (y₁ := (ψ, fun v => (ψ (q v))⁻¹))
      (y₂ := (ψ', fun v => (ψ' (q v))⁻¹)) ⟨h0, by simp [q0], hO ψ⟩ ⟨h0', by simp [q0], k3⟩)

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
