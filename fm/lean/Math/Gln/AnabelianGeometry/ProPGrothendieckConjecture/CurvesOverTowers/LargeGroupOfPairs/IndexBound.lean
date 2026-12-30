import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
theorem g2_P (p : ℕ) [Fact p.Prime] : ∃ P : Subgroup (padicAbsGaloisGroup p), P.Normal ∧ IsClosed (P : Set (padicAbsGaloisGroup p)) ∧ ∀ σ, σ ∈ P ↔ IsWildElement σ := by
  let P := ⨅ y : {y : Qb p // ∃ m, ¬ p ∣ m ∧ y ^ m = p}, MulAction.stabilizer (padicAbsGaloisGroup p) y.1
  have e : ∀ σ, σ ∈ P ↔ IsWildElement σ := fun σ => Subgroup.mem_iInf.trans ⟨fun o m y a b => o ⟨y, m, a, b⟩, fun o y => y.2.elim fun m a => o m y a.1 a.2⟩
  exact ⟨P, ⟨fun x m g => (e _).2 fun l y q r => g.eq_symm_apply.1 ((e _).1 m l (g.symm y) q (by rw [← map_pow, r, map_natCast]))⟩,
    by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun y => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _), e⟩
theorem relIndex_ne_zero_of_subgroupOf_openSubgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H B : Subgroup G} (V : OpenSubgroup G) (h : (H.subgroupOf V.toSubgroup).relIndex (B.subgroupOf V.toSubgroup) ≠ 0) : H.relIndex B ≠ 0 := fun o => by
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  rw [← Subgroup.inf_subgroupOf_left B, Subgroup.relIndex_subgroupOf inf_le_left] at h
  exact mul_ne_zero h (mt Subgroup.index_eq_zero_of_relIndex_eq_zero V.toSubgroup.index_ne_zero_of_finite) ((Subgroup.relIndex_inf_mul_relIndex H V.toSubgroup B).trans (Subgroup.relIndex_eq_zero_of_le_left inf_le_left o))
theorem g2_of (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) (li : LieTypeGroupsAndPowers) (gz : ZeroValuesInfiniteOrbits) (ly : ValuesAtPointsOverPoint₂) : G2 := by
  intro p _ X p2 A e d n B hy z sn b0
  obtain ⟨N, n1, n2, n3, n4, n5, n6⟩ := gz p X p2 A e d hy z
  obtain ⟨P, a1, a2, a3⟩ := g2_P p
  obtain ⟨σ, s1, s2, s3⟩ := (sm p p2).2.1 N n3 n2
  have s := Sn_succ_inf_of_normal_closed sn (N := N ⊓ P) inferInstance (n2.inter a2)
  refine (n6 _ _ (inf_le_right.trans inf_le_left) s (subnormal_inf_normal_ne_bot (N := N ⊓ P) inferInstance (n2.inter a2) (fun o => s3 (o.le ⟨s1, (a3 σ).2 s2⟩)) n B sn b0)).imp fun A₁ a => ⟨a.1, fun D f c U l y ly' => ?_⟩
  have io := a.2 D f c l y ly' _ fun σ => (mem_hzK_iff_Rz p2 y σ).1
  obtain ⟨-, -, α, -, -, q⟩ := ly'
  obtain ⟨k, U₁, π, pc, h⟩ := (bv p X p2 D).2
  obtain ⟨S, f1, f2⟩ := nearOne_inter (nearOne_inter h (levelsRanksParameters_holds p X p2 D).2.2.1) (R' := (· ∈ X.PointwiseFixingSubgroup {c.τ 1, c.b, X.c α})) ⟨_, Set.toFinite _, fun _ => id⟩
  obtain ⟨U₂, u⟩ := exists_openSubgroup_res_lift_stabilizer y.2.2.2.2.1.2.2.2.1.2.1.1.1 f1
  obtain ⟨V, v0, v1, v2⟩ : ∃ V : OpenSubgroup (padicAbsGaloisGroup p), V.toSubgroup ≤ U.toSubgroup ∧ V.toSubgroup ≤ U₁.toSubgroup ∧ V.toSubgroup ≤ U₂.toSubgroup := ⟨U ⊓ (U₁ ⊓ U₂), fun _ m => m.1, fun _ m => m.2.1, fun _ m => m.2.2⟩
  have r : ∀ σ, FixesValueRatiosAtPoint D c σ ↔ ∃ h ∈ D.J, (h, σ) ∈ hzG p2 y := fun σ => (mem_hzK_iff_Rz p2 y σ).symm.trans ⟨by rintro ⟨g, a, rfl⟩; exact ⟨g.1, a.2, a.1⟩, fun ⟨h, a, b⟩ => ⟨(h, σ), ⟨b, a⟩, rfl⟩⟩
  have key : ∀ σ ∈ N, ∀ m : σ ∈ V.toSubgroup, (∀ τ, FixesValueRatiosAtPoint D c τ → FixesValueRatiosAtPoint D c (σ * τ * σ⁻¹)) ∧ (π ⟨σ, v1 m⟩ = 1 → FixesValueRatiosAtPoint D c σ) := fun σ o m => by
    obtain ⟨g, g1, -, rfl⟩ := u σ (v2 m)
    obtain ⟨⟨⟨_, i⟩, nm⟩, fx⟩ := f2 g g1
    have sz : X.res g • c.z = c.z := by
      have := n5 _ o
      rw [← q, padicAbsGalois_smul_def, map_add, galoisExtendCompletion_coe, show X.res g α = α from X.c.injective ((c_res_eq_apply_c g α).trans (mem_Fx_iff_forall_apply_eq.1 fx _ (by simp)))] at this
      exact add_right_cancel this
    obtain ⟨β, b1, b2⟩ := exists_mul_pair_mem_of_fixes_zero p2 ly y (curveWithCusps_le_self D) y ⟨1, one_mem _, 0, by simp, by simp, by simp⟩ (fun _ => normalizes_of_mem_group) nm nm (mem_Fx_iff_forall_apply_eq.1 fx _ (by simp)) (mem_Fx_iff_forall_apply_eq.1 fx _ (by simp)) sz
    refine ⟨fun τ t => ?_, fun t => (r _).2 ⟨β, b1, normalizes_of_mem_group b1, ?_⟩⟩
    · obtain ⟨δ, j, w⟩ := (r τ).1 t
      exact (r _).2 ⟨_, ((normalizes_mul₂ (normalizes_of_mem_group b1) nm).1 δ).2 j, (prod_subgroup_pow_mem_and_conj_mem w).2 b2⟩
    obtain ⟨-, w, w0, x⟩ := b2
    refine ⟨w, w0, fun b a o => ?_⟩
    have := x b a o
    rwa [cj_mul₂, (i.1 t).2 b o.choose_spec.1.2.2.1] at this
  obtain ⟨l1, l2⟩ := (li p p2).2.2 V k (π.comp (Subgroup.inclusion v1)) (pc.comp (continuous_subtype_val.subtype_mk _))
  refine ⟨⟨_, (li p p2).2.1 N _ ⟨n1, n2, n4⟩ l1, fun σ m => ?_⟩, fun t => by_contra fun o => relIndex_ne_zero_of_subgroupOf_openSubgroup V (l2 ((B ⊓ (N ⊓ P)).subgroupOf _) ((hzK p2 y D.J).subgroupOf _) t ((isClosed_of_subnormal s).preimage continuous_subtype_val)
    ((isClosed_subgroup_of_isSimpleZeroOffCusps p2 y).preimage continuous_subtype_val) ?_ fun γ m => (mem_hzK_iff_Rz p2 y _).2 (by_contra fun x => o ⟨γ, ⟨m.1, v0 γ.2⟩, (a3 _).1 m.2.2, fun τ => ⟨fun w => ?_, (key γ m.2.1 γ.2).1 τ⟩, x⟩)) io⟩
  · obtain ⟨τ, w, rfl⟩ := Subgroup.normalCore_le _ m.2
    exact (key τ m.1 τ.2).2 w
  · refine ne_of_eq_of_ne (Subgroup.relIndex_eq_one.2 ?_) one_ne_zero
    exact fun γ m => (mem_hzK_iff_Rz p2 y _).2 ((key γ m.2.2.1 γ.2).2 m.1)
  simpa only [mul_assoc, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one] using (key γ.1⁻¹ (N.inv_mem m.2.1) (V.toSubgroup.inv_mem γ.2)).1 _ w
end ProPGrothendieck.CurvesOverTowers
