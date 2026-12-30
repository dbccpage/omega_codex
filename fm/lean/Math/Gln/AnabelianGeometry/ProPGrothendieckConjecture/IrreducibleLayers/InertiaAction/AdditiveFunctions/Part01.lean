import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.ProPAutomorphisms.Continuity

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments
variable {p : ℕ} [Fact p.Prime] {T : Type} [Group T] [TopologicalSpace T]
theorem freeProP_top_of_isProPSurfaceGroup_zero_three (S : CuspidalExtension.ProPSurfaceGroup p 0 3 T) : IsFreeProP p (⊤ : Subgroup T) := by
  refine ⟨2, fun i => ⟨S.c i.castSucc (ofAdd 1), trivial⟩, fun P _ _ hP α => ?_⟩
  obtain ⟨t, ⟨t1, -, -, t2⟩, ht⟩ := S.univ P hP Fin.elim0 Fin.elim0 ![α 0, α 1, (α 0 * α 1)⁻¹] (by simp [CuspidalExtension.rel])
  refine ⟨t.comp (⊤ : Subgroup T).subtype, ⟨t1.comp_continuous continuous_subtype_val, Fin.forall_fin_two.2 ⟨t2 0, t2 1⟩⟩, fun u ⟨u1, u2⟩ => ?_⟩
  let v := u.comp ((MonoidHom.id T).codRestrict ⊤ fun _ => trivial)
  have o := congrArg v S.one
  simp only [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ, List.prod_cons, mul_one, map_mul, map_one, ← mul_assoc] at o
  rw [← ht v ⟨u1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), fun i => i.elim0, fun i => i.elim0, fun i => by
    fin_cases i
    exacts [u2 0, u2 1, (eq_inv_of_mul_eq_one_right o).trans (congrArg (·⁻¹) (congrArg₂ (· * ·) (u2 0) (u2 1)))]⟩]
  rfl
theorem inv_mul_mul_mem_and_inv_mul_conj_mem {V : Subgroup T} {n : ℕ} {d y : T} (m : d ∈ V) (h : d⁻¹ * y ∈ NN p n V) : (∀ u ∈ NN p n V, d⁻¹ * (u * y) ∈ NN p n V) ∧ ∀ v ∈ V, d⁻¹ * (v * y * v⁻¹) ∈ NN p n V := by
  have i := inv_mem m
  have k := (V.mul_mem_cancel_left i).1 h.1
  refine ⟨fun u a => ⟨mul_mem i (mul_mem a.1 k), fun l b => ?_⟩, fun v a => ⟨mul_mem i (mul_mem (mul_mem a k) (inv_mem a)), fun l b => ?_⟩⟩
  · rw [b.2 _ i _ (mul_mem a.1 k), b.2 _ a.1 _ k, add_left_comm, ← b.2 _ i _ k]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (a.2 l b) (h.2 l b))
  · have := b.2 _ (mul_mem k (inv_mem a)) _ a
    rw [inv_mul_cancel_right] at this
    rw [b.2 _ i _ (mul_mem (mul_mem a k) (inv_mem a)), mul_assoc, b.2 _ a _ (mul_mem k (inv_mem a)), add_comm (l v), ← this, ← b.2 _ i _ k]
    exact h.2 l b
theorem momentDistributionSupport_of_operatorBound (bo : ProPGrothendieck.IR.J2.TripodOperatorBound) (eq : ProPGrothendieck.IR.J2.MomentIntegralInertiaEquivariant) : ProPGrothendieck.IR.J2.MomentDistributionSupport := by
  intro p _ Y δ dz j Q iz mo
  obtain ⟨a, ha⟩ := bo p Y δ dz
  replace eq := fun V ψ => eq p Y δ dz j Q V ψ iz mo
  have pp : ProP p Y.T := fun N o _ => Y.S.pro ⟨N, o⟩
  have fr := freeProP_top_of_isProPSurfaceGroup_zero_three Y.S
  obtain ⟨N, n1, -⟩ := (ha ⊤).choose_spec 1
  have e1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Y.H)) (P := fun e y => y⁻¹ * Y.τ e y ∈ N) fun y _ =>
    ((continuous_snd.inv.mul Y.ct.1).tendsto' _ 1 (by simp)).eventually_mem N.toOpenSubgroup.mem_nhds_one
  have e2 : ∀ᶠ e : Y.H in 𝓝 1, (inertiaCyclotomicChar p e.1 : ℤ_[p]) ∈ Metric.closedBall 1 ((p : ℝ) ^ (-2 : ℤ)) :=
    ((inertiaCyclotomicChar_cont.comp continuous_subtype_val).tendsto' _ 1 (by simp)).eventually_mem (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _))
  filter_upwards [e1, e2] with e h1 h2
  have c : Continuous (Y.τ e) := Y.ct.1.comp (Continuous.prodMk_right e)
  refine momentVanishingWithoutRank_holds p Y.T (Y.τ e) (inertiaCyclotomicChar p e.1) Q (a * j) c pp (mem_closedBall_iff_norm.1 h2) (fun V o => ?_) mo.1
  obtain ⟨k1, k2, k3⟩ := proPresentationAbelianHeisenberg_holds p Y.T (Y.τ e) c (AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms.pro_of_trivial_mod_level_one p pp fr _ c fun x => Subgroup.subset_closure (n1 (h1 x trivial)))
    (fun V o => .inr (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Y.T pp fr V o)) V o
  refine ⟨k1, k2, ?_, fun ψ h => (eq V ψ o h).1.elim fun k e => ⟨k, by simpa using e⟩, fun i n b ψ ψ' k h w b1 b2 r => ?_, k3⟩
  · obtain ⟨c, hc⟩ := ha ⟨V, o⟩
    refine ⟨c * j, fun n d m f h => ?_⟩
    obtain ⟨M, m1, m2⟩ := hc n
    have s : ∀ y z, (d⁻¹ * y ∈ NN p n V ↔ d⁻¹ * z ∈ NN p n V) → f y = f z := fun y z i => by
      by_cases u : d⁻¹ * z ∈ NN p n V
      exacts [((h y).1 (i.2 u)).trans ((h z).1 u).symm, ((h y).2 (mt i.1 u)).trans ((h z).2 u).symm]
    refine (mo.2.2 M ⟨V, o⟩ _ f (by positivity) m2 fun y => ⟨?_, fun u i => s _ _ ⟨fun q => ?_, fun q => (inv_mul_mul_mem_and_inv_mul_conj_mem m q).1 u (m1 i)⟩, fun v i => s _ _ ⟨fun q => ?_, fun q => (inv_mul_mul_mem_and_inv_mul_conj_mem m q).2 v i⟩⟩).trans_eq (by ring)
    · by_cases u : d⁻¹ * y ∈ NN p n V
      exacts [by simp [(h y).1 u], by simp [(h y).2 u]]
    · simpa using (inv_mul_mul_mem_and_inv_mul_conj_mem m q).1 u⁻¹ (m1 (inv_mem i))
    · simpa [mul_assoc] using (inv_mul_mul_mem_and_inv_mul_conj_mem m q).2 v⁻¹ (inv_mem i)
  rw [← map_pow] at k r
  refine ((eq V ψ' o ⟨fun x u => (r x).trans (h.1 _ (mt (k x).1 u)), by rw [r, map_one, h.2.1], fun x u y v => by rw [r, r, r, map_mul, h.2.2 _ ((k x).2 u) _ ((k y).2 v)]⟩).2 (e ^ p ^ i) _ k fun y => ?_).symm
  rw [r, map_inv, MulAut.apply_inv_self]
  change ψ y ^ b = _
  by_cases u : y ∈ V
  · rw [inertiaCyclotomicChar_cyc n _ (w y u)]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at b2
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val, ← b2, ZMod.val_natCast, ← pow_eq_pow_mod _ (w y u)]
  · rw [h.1 y u, zero_pow (by omega)]
    exact (map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (e ^ p ^ i).1.1)).symm
end ProPGrothendieck.IR.J2
